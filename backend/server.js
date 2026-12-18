'use strict';

const http = require('http');
const fs = require('fs');
const fsp = fs.promises;
const path = require('path');
const crypto = require('crypto');
const { URL } = require('url');

const SERVER_DIR = __dirname;
const STATIC_DIR = path.resolve(SERVER_DIR, '..');

const env = process.env;
const PORT = parseInt(env.PORT, 10) > 0 ? parseInt(env.PORT, 10) : 8787;
const HOST = '0.0.0.0';
const TWITCH_CLIENT_ID = (env.TWITCH_CLIENT_ID || '').trim();
const TWITCH_CLIENT_SECRET = (env.TWITCH_CLIENT_SECRET || '').trim();
const TWITCH_CONFIGURED = !!(TWITCH_CLIENT_ID && TWITCH_CLIENT_SECRET);
const PUBLIC_URL = (env.PUBLIC_URL || 'http://localhost:8787').trim().replace(/\/+$/, '');
const PUBLIC_SECURE = /^https:\/\//i.test(PUBLIC_URL);
const SFF_DEV_LOGIN = (env.SFF_DEV_LOGIN || '').trim();
const DATA_FILE = path.resolve(SERVER_DIR, (env.DATA_FILE || './data.json').trim());
const GH_DATA_TOKEN = (env.GH_DATA_TOKEN || '').trim();
const GH_DATA_REPO = (env.GH_DATA_REPO || '').trim();
const GH_DATA_PATH = (env.GH_DATA_PATH || 'data.json').trim().replace(/^\/+/, '');
const GH_DATA_BRANCH = (env.GH_DATA_BRANCH || 'main').trim();
const GH_API_BASE = (env.GH_API_BASE || 'https://api.github.com').trim().replace(/\/+$/, '');
const GH_SYNC = !!(GH_DATA_TOKEN && GH_DATA_REPO);

function parseList(v) {
  return String(v || '')
    .split(',')
    .map((s) => s.trim().replace(/^@+/, '').toLowerCase())
    .filter(Boolean);
}

const OWNERS = new Set([...(parseList(env.SFF_OWNER || 'sonrayftdeath')), ...parseList(env.SFF_OWNER_ALIASES)]);
if (!OWNERS.size) OWNERS.add('sonrayftdeath');
const ALLOW_ORIGINS = new Set(String(env.SFF_ALLOW_ORIGINS || '').split(',').map((s) => s.trim()).filter(Boolean));

const MAX_BODY = 2 * 1024 * 1024;
const MAX_DATA_FILE_BYTES = 256 * 1024 * 1024;
const MAX_SUGGESTS = 2000;
const MAX_COMMENTS_PER_TITLE = 2000;
const MAX_SESSIONS = 5000;
const SESSION_TTL_MS = 2592000 * 1000;
const COOKIE_NAME = 'sff_sid';
const RATE_LIMIT_MAX = 60;
const RATE_WINDOW_MS = 60 * 1000;
const MAX_POSTER_LEN = 2 * 1024 * 1024;
const MAX_LINK_LEN = 500;
const TYPES = new Set(['film', 'anime', 'cartoon', 'series', 'game']);
const SUGGEST_TYPES = new Set(['film', 'game']);

const MIME = {
  '.html': 'text/html; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.png': 'image/png',
  '.jpg': 'image/jpeg',
  '.jpeg': 'image/jpeg',
  '.json': 'application/json; charset=utf-8',
  '.svg': 'image/svg+xml',
  '.ico': 'image/x-icon',
  '.txt': 'text/plain; charset=utf-8',
  '.webmanifest': 'application/manifest+json; charset=utf-8',
};

const oauthStates = new Map();
const rateHits = new Map();

class HttpError extends Error {
  constructor(status, code) {
    super(code);
    this.status = status;
    this.code = code;
  }
}

function emptyDb() {
  return { titles: {}, suggests: [], ratings: {}, comments: {}, votes: {}, sessions: {}, userdata: {} };
}

function isPlainObject(v) {
  return !!v && typeof v === 'object' && !Array.isArray(v);
}

function normalizeDb(raw) {
  const db = emptyDb();
  if (!isPlainObject(raw)) return db;
  if (isPlainObject(raw.titles)) db.titles = raw.titles;
  if (Array.isArray(raw.suggests)) db.suggests = raw.suggests;
  for (const k of ['ratings', 'comments', 'votes', 'sessions', 'userdata']) {
    if (isPlainObject(raw[k])) db[k] = raw[k];
  }
  return db;
}

let db = emptyDb();
let writeChain = Promise.resolve();
let pendingWrite = null;
const own = Object.prototype.hasOwnProperty;

// --- optional GitHub sync for data.json (for free hosts with ephemeral disks, e.g. Render) ---
let ghSha = null;
let ghTimer = null;
let ghPendingText = null;
let ghChain = Promise.resolve();
function ghHeaders() {
  return {
    Authorization: 'Bearer ' + GH_DATA_TOKEN,
    Accept: 'application/vnd.github+json',
    'X-GitHub-Api-Version': '2022-11-28',
    'User-Agent': 'sonrayftfilms-backend',
  };
}
function ghContentsUrl() {
  return GH_API_BASE + '/repos/' + GH_DATA_REPO + '/contents/' + GH_DATA_PATH.split('/').map(encodeURIComponent).join('/');
}
async function ghFetchRemote() {
  const res = await fetch(ghContentsUrl() + '?ref=' + encodeURIComponent(GH_DATA_BRANCH) + '&t=' + Date.now(), { headers: ghHeaders() });
  if (res.status === 404) return null;
  if (!res.ok) {
    let txt = '';
    try { txt = await res.text(); } catch (e) {}
    throw new Error('GitHub GET ' + res.status + ' ' + String(txt || '').slice(0, 200));
  }
  const j = await res.json();
  if (!j || typeof j.content !== 'string') throw new Error('GitHub GET: неожиданный ответ');
  const text = Buffer.from(j.content.replace(/\s+/g, ''), 'base64').toString('utf8');
  return { text: text, sha: j.sha || null };
}
async function ghPutFile(text) {
  const body = {
    message: 'Update data.json (' + new Date().toISOString() + ')',
    content: Buffer.from(text, 'utf8').toString('base64'),
    branch: GH_DATA_BRANCH,
  };
  if (ghSha) body.sha = ghSha;
  const putOnce = () => fetch(ghContentsUrl(), {
    method: 'PUT',
    headers: Object.assign({ 'Content-Type': 'application/json' }, ghHeaders()),
    body: JSON.stringify(body),
  });
  let res = await putOnce();
  if (res.status === 409 || res.status === 422) {
    const cur = await ghFetchRemote().catch(() => null);
    if (cur && cur.sha) { ghSha = cur.sha; body.sha = cur.sha; } else { delete body.sha; }
    res = await putOnce();
  }
  if (!res.ok) {
    let txt = '';
    try { txt = await res.text(); } catch (e) {}
    throw new Error('GitHub PUT ' + res.status + ' ' + String(txt || '').slice(0, 200));
  }
  const j = await res.json().catch(() => null);
  if (j && j.content && j.content.sha) ghSha = j.content.sha;
}
function ghSchedulePush(text) {
  if (!GH_SYNC) return;
  ghPendingText = text;
  if (ghTimer) return;
  ghTimer = setTimeout(ghTimerFired, 1500);
}
function ghTimerFired() {
  ghTimer = null;
  const txt = ghPendingText;
  ghPendingText = null;
  if (txt == null) return;
  ghChain = ghChain.then(() => ghPutFile(txt)).then(
    () => { console.log('[gh-sync] data.json сохранён в GitHub'); },
    (e) => {
      console.error('[gh-sync] ошибка сохранения в GitHub:', e.message);
      if (ghPendingText == null) {
        ghPendingText = txt;
        if (!ghTimer) ghTimer = setTimeout(ghTimerFired, 15000);
      }
    }
  );
}
async function ghFlushOnShutdown() {
  if (!GH_SYNC) return;
  if (ghTimer) { clearTimeout(ghTimer); ghTimer = null; }
  const txt = ghPendingText;
  ghPendingText = null;
  if (txt != null) {
    ghChain = ghChain.then(() => ghPutFile(txt)).then(
      () => console.log('[gh-sync] data.json сохранён в GitHub (перед остановкой)'),
      (e) => console.error('[gh-sync] ошибка сохранения при остановке:', e.message)
    );
  }
  await ghChain.catch(() => {});
}
async function initStorage() {
  if (!GH_SYNC) { loadDb(); return; }
  try {
    const remote = await ghFetchRemote();
    if (remote) {
      if (remote.text.length > MAX_DATA_FILE_BYTES) throw new Error('файл в GitHub слишком большой');
      db = normalizeDb(JSON.parse(remote.text));
      ghSha = remote.sha;
      try {
        await fsp.mkdir(path.dirname(DATA_FILE), { recursive: true });
        await fsp.writeFile(DATA_FILE, remote.text, 'utf8');
      } catch (e) { console.error('[gh-sync] локальная копия не записана:', e.message); }
      console.log('[gh-sync] данные загружены из GitHub: ' + GH_DATA_REPO + '/' + GH_DATA_PATH);
      return;
    }
    console.log('[gh-sync] в GitHub ещё нет ' + GH_DATA_REPO + '/' + GH_DATA_PATH + ' — старт с локальных данных');
    try { loadDb(); } catch (e2) { console.error('[storage] load failed:', e2.message); db = emptyDb(); }
    if (fs.existsSync(DATA_FILE)) {
      try { ghSchedulePush(fs.readFileSync(DATA_FILE, 'utf8')); } catch (e) {}
    }
  } catch (e) {
    console.error('[gh-sync] не удалось загрузить данные из GitHub:', e.message, '— работаем с локальным data.json');
    try { loadDb(); } catch (e2) { console.error('[storage] load failed:', e2.message); db = emptyDb(); }
  }
}

function loadDb() {
  let stat = null;
  try {
    stat = fs.statSync(DATA_FILE);
  } catch (e) {
    stat = null;
  }
  if (!stat) {
    db = emptyDb();
    return;
  }
  if (stat.size > MAX_DATA_FILE_BYTES) {
    throw new Error('data file too large: ' + DATA_FILE);
  }
  const text = fs.readFileSync(DATA_FILE, 'utf8');
  db = normalizeDb(JSON.parse(text));
}

function persist() {
  if (pendingWrite) return pendingWrite;
  const run = () =>
    writeChain.then(async () => {
      pendingWrite = null;
      const payload = JSON.stringify(db);
      const dir = path.dirname(DATA_FILE);
      await fsp.mkdir(dir, { recursive: true });
      const tmp = DATA_FILE + '.' + process.pid + '.' + Date.now() + '.' + crypto.randomBytes(4).toString('hex') + '.tmp';
      await fsp.writeFile(tmp, payload, 'utf8');
      try {
        await fsp.rename(tmp, DATA_FILE);
      } catch (e) {
        try {
          await fsp.copyFile(tmp, DATA_FILE);
        } finally {
          await fsp.unlink(tmp).catch(() => {});
        }
      }
      if (GH_SYNC) ghSchedulePush(payload);
    });
  pendingWrite = run();
  writeChain = pendingWrite.catch((e) => {
    console.error('[storage] write failed:', e.message);
  });
  return pendingWrite;
}

function cleanText(v, maxLen) {
  if (typeof v !== 'string') return '';
  const s = v.replace(/[\u0000-\u001f\u007f]+/g, ' ').replace(/\s+/g, ' ').trim();
  return maxLen ? s.slice(0, maxLen) : s;
}

function cleanMulti(v, maxLen) {
  if (typeof v !== 'string') return '';
  const s = v
    .replace(/\r\n?/g, '\n')
    .replace(/[\u0000-\u0009\u000b-\u001f\u007f]+/g, ' ')
    .replace(/[ \t]+/g, ' ')
    .replace(/\n{3,}/g, '\n\n')
    .trim();
  return maxLen ? s.slice(0, maxLen) : s;
}

function cleanLogin(v) {
  if (typeof v !== 'string') return '';
  return v.replace(/^@+/, '').toLowerCase().replace(/[^a-z0-9_]/g, '').slice(0, 30);
}

function normalizeTitle(t) {
  return String(t || '')
    .toLowerCase()
    .replace(/\u0451/g, '\u0435')
    .replace(/[«»"“”'’]/g, '')
    .replace(/[^a-z\u0430-\u044f0-9]+/g, ' ')
    .trim();
}

function toNumber(v) {
  if (typeof v === 'number' && isFinite(v)) return v;
  if (typeof v === 'string' && v.trim() !== '') {
    const n = Number(v.replace(',', '.').trim());
    if (isFinite(n)) return n;
  }
  return null;
}

function clampNum(v, min, max, def, decimals) {
  const n = toNumber(v);
  if (n === null) return def;
  let x = Math.min(max, Math.max(min, n));
  const p = Math.pow(10, decimals);
  return Math.round(x * p) / p;
}

function clampInt(v, min, max, def) {
  const n = toNumber(v);
  if (n === null) return def;
  return Math.min(max, Math.max(min, Math.round(n)));
}

function safeExternalUrl(v, allowDataImage) {
  if (v === null || v === undefined) return null;
  if (typeof v !== 'string') throw new HttpError(400, 'invalid_url');
  const s = v.trim();
  if (!s) return null;
  if (allowDataImage && /^data:image\/[a-z0-9.+-]+;base64,[a-z0-9+/=\s]+$/i.test(s) && s.length <= MAX_POSTER_LEN) {
    return s;
  }
  let u;
  try {
    u = new URL(s);
  } catch (e) {
    throw new HttpError(400, 'invalid_url');
  }
  if (u.protocol !== 'http:' && u.protocol !== 'https:') throw new HttpError(400, 'invalid_url');
  if (u.hostname === 'localhost' || u.hostname === '127.0.0.1' || u.hostname === '[::1]') throw new HttpError(400, 'invalid_url');
  if (s.length > MAX_LINK_LEN) throw new HttpError(400, 'url_too_long');
  return u.href;
}

function posterValue(v) {
  if (v === null || v === undefined) return null;
  if (typeof v !== 'string') throw new HttpError(400, 'invalid_poster');
  const s = v.trim();
  if (!s) return null;
  if (/^data:/i.test(s)) {
    if (!/^data:image\/[a-z0-9.+-]+;base64,[a-z0-9+/=]+$/i.test(s)) throw new HttpError(400, 'invalid_poster');
    if (s.length > MAX_POSTER_LEN) throw new HttpError(400, 'poster_too_big');
    return s;
  }
  try {
    const u = new URL(s);
    if (u.protocol !== 'http:' && u.protocol !== 'https:') throw new Error('bad');
    if (u.hostname === 'localhost' || u.hostname === '127.0.0.1' || u.hostname === '[::1]') throw new Error('bad');
    if (s.length > MAX_LINK_LEN) throw new HttpError(400, 'poster_too_big');
    return s;
  } catch (e) {
    if (e instanceof HttpError) throw e;
    throw new HttpError(400, 'invalid_poster');
  }
}

function hasTitle(id) {
  return typeof id === 'string' && own.call(db.titles, id);
}
function isTitleId(id) {
  return typeof id === 'string' && /^[A-Za-z0-9_-]{1,64}$/.test(id);
}

function cleanTitleFields(src, base) {
  const t = base ? { ...base } : {
    title: '',
    type: 'film',
    genre: '',
    year: 0,
    rating: 0,
    poster: null,
    desc: '',
    meta: '',
    kp: 0,
    imdb: 0,
    world: 0,
    link: '',
    steam: '',
    subtype: '',
    steamApp: 0,
  };
  const has = (k) => own.call(src, k) && src[k] !== undefined;
  if (has('title')) {
    const v = cleanText(src.title, 200);
    if (!v) throw new HttpError(400, 'title_required');
    t.title = v;
  } else if (!base) {
    throw new HttpError(400, 'title_required');
  }
  if (has('type')) {
    const v = String(src.type || '').trim().toLowerCase();
    if (!TYPES.has(v)) throw new HttpError(400, 'invalid_type');
    t.type = v;
  } else if (!base) {
    t.type = 'film';
  }
  if (has('genre')) t.genre = cleanText(src.genre, 80);
  if (has('year')) t.year = clampInt(src.year, 1800, 2100, 0);
  if (has('rating')) t.rating = clampNum(src.rating, 0, 10, 0, 1);
  if (has('poster')) t.poster = posterValue(src.poster);
  if (has('desc')) t.desc = cleanMulti(src.desc, 4000);
  if (has('meta')) t.meta = cleanText(src.meta, 300);
  if (has('kp')) t.kp = clampNum(src.kp, 0, 10, 0, 2);
  if (has('imdb')) t.imdb = clampNum(src.imdb, 0, 10, 0, 2);
  if (has('world')) t.world = clampNum(src.world, 0, 100, 0, 2);
  if (has('link')) t.link = safeExternalUrl(src.link === '' ? null : src.link, false) || '';
  if (has('steam')) t.steam = safeExternalUrl(src.steam === '' ? null : src.steam, false) || '';
  if (has('subtype')) {
    const st = String(src.subtype || '').trim().toLowerCase();
    t.subtype = st === 'film' || st === 'series' ? st : '';
  }
  if (has('steamApp')) t.steamApp = clampInt(src.steamApp, 0, 9999999999, 0);
  if (!base && t.link === '') t.link = '';
  if (!base && t.steam === '') t.steam = '';
  if (has('links') && isPlainObject(src.links)) {
    const out = {};
    for (const [k, v] of Object.entries(src.links)) {
      if (Object.keys(out).length >= 12) break;
      const key = cleanText(k, 40);
      if (!key) continue;
      try {
        const u = safeExternalUrl(v === '' ? null : v, false);
        if (u) out[key] = u;
      } catch (e) {
        if (e instanceof HttpError) throw e;
      }
    }
    t.links = out;
  }
  return t;
}

function getSession(req) {
  const cookie = req.headers.cookie || '';
  let token = '';
  for (const part of cookie.split(';')) {
    const i = part.indexOf('=');
    if (i < 0) continue;
    if (part.slice(0, i).trim() === COOKIE_NAME) {
      token = decodeURIComponent(part.slice(i + 1).trim());
      break;
    }
  }
  if (!token) return null;
  const s = own.call(db.sessions, token) ? db.sessions[token] : null;
  if (!s || !s.login) return null;
  const created = Number(s.createdAt) || 0;
  if (created && Date.now() - created > SESSION_TTL_MS) {
    delete db.sessions[token];
    persist();
    return null;
  }
  return { token, ...s };
}

function isOwnerLogin(login) {
  return OWNERS.has(String(login || '').toLowerCase());
}

function devLoginEnabled() {
  return !!SFF_DEV_LOGIN;
}

function userPayload(session) {
  if (!session) return null;
  return {
    login: session.login,
    displayName: session.displayName || session.login,
    avatar: session.avatar || null,
    isOwner: isOwnerLogin(session.login),
  };
}

function publicComment(c) {
  let avatar = typeof c.avatar === 'string' ? c.avatar : '';
  const login = c.login ? String(c.login).toLowerCase() : '';
  if (login && isPlainObject(db.userdata[login]) && typeof db.userdata[login].avatar === 'string' && db.userdata[login].avatar.indexOf('data:image/') === 0) {
    avatar = db.userdata[login].avatar;
  }
  return { id: c.id, user: c.user, text: c.text, rate: Number(c.rate) || 0, when: c.when, ts: Number(c.ts) || 0, avatar: avatar };
}

function buildState(session) {
  const ratings = {};
  for (const [tid, row] of Object.entries(db.ratings)) {
    if (!isPlainObject(row)) continue;
    let sum = 0;
    let count = 0;
    for (const v of Object.values(row)) {
      const n = Number(v);
      if (isFinite(n) && n > 0) {
        sum += n;
        count += 1;
      }
    }
    ratings[tid] = { sum: Math.round(sum * 100) / 100, count, avg: count ? Math.round((sum / count) * 100) / 100 : 0 };
  }
  const comments = {};
  for (const [tid, list] of Object.entries(db.comments)) {
    if (!Array.isArray(list)) continue;
    comments[tid] = list.filter(isPlainObject).map(publicComment).sort((a, b) => a.ts - b.ts);
  }
  const votes = {};
  for (const [tid, row] of Object.entries(db.votes)) {
    if (!isPlainObject(row)) continue;
    let likes = 0;
    let dislikes = 0;
    for (const v of Object.values(row)) {
      if (v === 'like') likes += 1;
      else if (v === 'dislike') dislikes += 1;
    }
    votes[tid] = { likes, dislikes };
  }
  const myRating = {};
  const myVotes = {};
  if (session) {
    for (const [tid, row] of Object.entries(db.ratings)) {
      if (isPlainObject(row) && own.call(row, session.login)) myRating[tid] = Number(row[session.login]) || 0;
    }
    for (const [tid, row] of Object.entries(db.votes)) {
      if (isPlainObject(row) && own.call(row, session.login)) myVotes[tid] = row[session.login];
    }
  }
  return {
    twitchConfigured: TWITCH_CONFIGURED,
    titles: Object.values(db.titles).filter(isPlainObject),
    suggests: db.suggests.filter(isPlainObject),
    ratings,
    myRating,
    comments,
    votes,
    myVotes,
  };
}

function commentDate() {
  try {
    const s = new Date().toLocaleString('ru-RU', { day: 'numeric', month: 'short' });
    return s.replace(/\s+/g, ' ').trim();
  } catch (e) {
    return new Date().toISOString().slice(0, 10);
  }
}

function cookieHeader(token, maxAge) {
  const parts = [`${COOKIE_NAME}=${token}`, 'HttpOnly', 'SameSite=Lax', 'Path=/', `Max-Age=${maxAge}`];
  if (PUBLIC_SECURE) parts.push('Secure');
  return parts.join('; ');
}

function clientIp(req) {
  const addr = (req.socket && req.socket.remoteAddress) || 'unknown';
  const real = req.headers['x-real-ip'];
  if (typeof real === 'string' && real.trim() && isPrivateIp(addr)) return real.trim();
  return addr;
}

function isPrivateIp(addr) {
  return /^(127\.|::1|::ffff:127\.|10\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.|::ffff:(10\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.))/.test(addr);
}

function rateLimited(req) {
  const now = Date.now();
  const ip = clientIp(req);
  let rec = rateHits.get(ip);
  if (!rec || now >= rec.resetAt) {
    rec = { count: 0, resetAt: now + RATE_WINDOW_MS };
    rateHits.set(ip, rec);
  }
  if (rec.count >= RATE_LIMIT_MAX) return true;
  rec.count += 1;
  if (rateHits.size > 10000) {
    for (const [k, v] of rateHits) if (now >= v.resetAt) rateHits.delete(k);
  }
  return false;
}

function setCors(req, res) {
  const origin = req.headers.origin;
  if (origin && ALLOW_ORIGINS.size && ALLOW_ORIGINS.has(origin)) {
    res.setHeader('Access-Control-Allow-Origin', origin);
    res.setHeader('Access-Control-Allow-Credentials', 'true');
    res.setHeader('Access-Control-Allow-Headers', 'Content-Type');
    res.setHeader('Access-Control-Allow-Methods', 'GET,POST,PUT,PATCH,DELETE,OPTIONS');
    res.setHeader('Vary', 'Origin');
  }
}

function sendJson(req, res, status, obj) {
  const body = JSON.stringify(obj);
  res.statusCode = status;
  res.setHeader('Content-Type', 'application/json; charset=utf-8');
  res.setHeader('Cache-Control', 'no-store');
  res.setHeader('Content-Length', Buffer.byteLength(body));
  res.end(req.method === 'HEAD' ? undefined : body);
}

function redirect(res, location) {
  res.statusCode = 302;
  res.setHeader('Location', location);
  res.setHeader('Cache-Control', 'no-store');
  res.end();
}

function readJsonBody(req, maxBytes) {
  const limit = maxBytes || MAX_BODY;
  return new Promise((resolve, reject) => {
    const len = parseInt(req.headers['content-length'] || '0', 10);
    if (Number.isFinite(len) && len > limit) {
      reject(new HttpError(413, 'payload_too_large'));
      req.resume();
      return;
    }
    const chunks = [];
    let total = 0;
    let done = false;
    req.on('data', (chunk) => {
      if (done) return;
      total += chunk.length;
      if (total > limit) {
        done = true;
        reject(new HttpError(413, 'payload_too_large'));
        req.resume();
        return;
      }
      chunks.push(chunk);
    });
    req.on('end', () => {
      if (done) return;
      if (!total) {
        resolve({});
        return;
      }
      try {
        const parsed = JSON.parse(Buffer.concat(chunks).toString('utf8'));
        if (!isPlainObject(parsed)) {
          reject(new HttpError(400, 'invalid_json'));
          return;
        }
        resolve(parsed);
      } catch (e) {
        reject(new HttpError(400, 'invalid_json'));
      }
    });
    req.on('error', () => {
      if (!done) reject(new HttpError(400, 'bad_request'));
    });
  });
}

function sanitizeReturn(v) {
  if (typeof v !== 'string') return '/';
  const s = v.trim();
  if (!s.startsWith('/') || s.startsWith('//') || s.includes('\\') || s.includes('\r') || s.includes('\n')) return '/';
  if (!/^\/[A-Za-z0-9\-._~!$&'()*+,;=:@%/?#]*$/.test(s)) return '/';
  return s.slice(0, 500);
}

async function twitchExchange(code) {
  const body = new URLSearchParams({
    client_id: TWITCH_CLIENT_ID,
    client_secret: TWITCH_CLIENT_SECRET,
    code,
    grant_type: 'authorization_code',
    redirect_uri: `${PUBLIC_URL}/api/auth/twitch/callback`,
  });
  const r = await fetch('https://id.twitch.tv/oauth2/token', {
    method: 'POST',
    headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
    body: body.toString(),
    signal: AbortSignal.timeout(15000),
  });
  if (!r.ok) throw new Error('token exchange failed: ' + r.status);
  const j = await r.json();
  if (!j || !j.access_token) throw new Error('no access token');
  return j.access_token;
}

async function twitchUser(accessToken) {
  const r = await fetch('https://api.twitch.tv/helix/users', {
    headers: { Authorization: `Bearer ${accessToken}`, 'Client-Id': TWITCH_CLIENT_ID },
    signal: AbortSignal.timeout(15000),
  });
  if (!r.ok) throw new Error('helix users failed: ' + r.status);
  const j = await r.json();
  const u = j && Array.isArray(j.data) ? j.data[0] : null;
  if (!u || !u.login) throw new Error('empty helix user');
  return { login: String(u.login).toLowerCase(), displayName: u.display_name || u.login, avatar: u.profile_image_url || null };
}

function createSession(res, { login, displayName, avatar }) {
  const token = crypto.randomBytes(24).toString('hex');
  const now = Date.now();
  for (const [k, v] of Object.entries(db.sessions)) {
    if (v && v.createdAt && now - v.createdAt > SESSION_TTL_MS) delete db.sessions[k];
  }
  const keys = Object.keys(db.sessions);
  if (keys.length >= MAX_SESSIONS) {
    keys.sort((a, b) => (db.sessions[a].createdAt || 0) - (db.sessions[b].createdAt || 0));
    for (let i = 0; i < keys.length - MAX_SESSIONS + 1; i++) delete db.sessions[keys[i]];
  }
  db.sessions[token] = { login, displayName, avatar: avatar || null, createdAt: now };
  res.setHeader('Set-Cookie', cookieHeader(token, SESSION_TTL_MS / 1000));
  return token;
}

function authTwitch(req, res, url) {
  if (!TWITCH_CONFIGURED) {
    sendJson(req, res, 503, { error: 'twitch_not_configured' });
    return;
  }
  const now = Date.now();
  for (const [k, v] of oauthStates) if (now - v.ts > 10 * 60 * 1000) oauthStates.delete(k);
  const state = crypto.randomBytes(24).toString('hex');
  oauthStates.set(state, { ts: now, returnTo: sanitizeReturn(url.searchParams.get('return')) });
  const authUrl = new URL('https://id.twitch.tv/oauth2/authorize');
  authUrl.searchParams.set('client_id', TWITCH_CLIENT_ID);
  authUrl.searchParams.set('redirect_uri', `${PUBLIC_URL}/api/auth/twitch/callback`);
  authUrl.searchParams.set('response_type', 'code');
  authUrl.searchParams.set('state', state);
  redirect(res, authUrl.toString());
}

async function authTwitchCallback(req, res, url) {
  if (!TWITCH_CONFIGURED) {
    sendJson(req, res, 503, { error: 'twitch_not_configured' });
    return;
  }
  const code = url.searchParams.get('code') || '';
  const state = url.searchParams.get('state') || '';
  const rec = state ? oauthStates.get(state) : null;
  if (rec) oauthStates.delete(state);
  const failUrl = `${PUBLIC_URL}/?twitch=error`;
  if (!code || !rec || Date.now() - rec.ts > 10 * 60 * 1000) {
    redirect(res, failUrl);
    return;
  }
  try {
    const accessToken = await twitchExchange(code);
    const user = await twitchUser(accessToken);
    if (!user.login) throw new Error('no login');
    createSession(res, user);
    await persist().catch(() => {});
    const back = rec.returnTo && rec.returnTo !== '/' ? `${PUBLIC_URL}${rec.returnTo}${rec.returnTo.includes('?') ? '&' : '?'}twitch=ok` : `${PUBLIC_URL}/?twitch=ok`;
    redirect(res, back);
  } catch (e) {
    console.error('[auth] twitch callback error:', e.message);
    redirect(res, failUrl);
  }
}

async function authDev(req, res) {
  if (!devLoginEnabled()) throw new HttpError(404, 'not_found');
  const expected = cleanLogin(SFF_DEV_LOGIN);
  const body = await readJsonBody(req);
  let login = own.call(body, 'login') && body.login !== undefined && body.login !== null && body.login !== ''
    ? cleanLogin(body.login)
    : expected;
  if (!login) throw new HttpError(400, 'login_required');
  const displayName = login === expected ? SFF_DEV_LOGIN.replace(/^@+/, '').trim() || login : login;
  const token = createSession(res, { login, displayName, avatar: null });
  await persist().catch(() => {});
  sendJson(req, res, 200, { ok: true, user: userPayload({ token, login, displayName, avatar: null }) });
}

function authLogout(req, res, session) {
  if (session) delete db.sessions[session.token];
  res.setHeader('Set-Cookie', cookieHeader('', 0));
  persist().catch(() => {});
  sendJson(req, res, 200, { ok: true });
}

function requireUser(req, res, session) {
  if (!session) {
    sendJson(req, res, 401, { error: 'auth_required' });
    return null;
  }
  return session;
}

function requireOwner(req, res, session) {
  if (!session) {
    sendJson(req, res, 401, { error: 'auth_required' });
    return null;
  }
  if (!isOwnerLogin(session.login)) {
    sendJson(req, res, 403, { error: 'owner_only' });
    return null;
  }
  return session;
}

async function handleTitleCreate(req, res, session) {
  if (!requireOwner(req, res, session)) return;
  const body = await readJsonBody(req);
  const reqId = body.id === undefined || body.id === null || body.id === '' ? null : String(body.id).trim();
  if (reqId && (!/^[A-Za-z0-9_-]{1,64}$/.test(reqId))) throw new HttpError(400, 'invalid_id');
  let id;
  let fields;
  let status;
  if (reqId && hasTitle(reqId)) {
    id = reqId;
    const existing = db.titles[id];
    fields = cleanTitleFields(body, { ...existing });
    status = 200;
  } else if (reqId && /^u[A-Za-z0-9_-]{1,60}$/.test(reqId)) {
    id = reqId;
    fields = cleanTitleFields(body, null);
    status = 201;
  } else {
    id = 'u' + crypto.randomBytes(6).toString('hex');
    fields = cleanTitleFields(body, null);
    status = 201;
  }
  db.titles[id] = { id, ...fields };
  await persist();
  sendJson(req, res, status, { title: db.titles[id] });
}

async function handleTitleUpdate(req, res, session, id) {
  if (!requireOwner(req, res, session)) return;
  if (!hasTitle(id)) throw new HttpError(404, 'title_not_found');
  const body = await readJsonBody(req);
  const fields = cleanTitleFields(body, { ...db.titles[id] });
  db.titles[id] = { ...fields, id };
  await persist();
  sendJson(req, res, 200, { title: db.titles[id] });
}

function handleTitleDelete(req, res, session, id) {
  if (!requireOwner(req, res, session)) return;
  if (!hasTitle(id)) throw new HttpError(404, 'title_not_found');
  delete db.titles[id];
  delete db.ratings[id];
  delete db.comments[id];
  delete db.votes[id];
  for (const s of db.suggests) {
    if (!isPlainObject(s)) continue;
    if (s.siteId === id) s.siteId = '';
    if (s.addedId === id) s.addedId = '';
  }
  persist().catch(() => {});
  sendJson(req, res, 200, { ok: true });
}

async function handleSuggestCreate(req, res, session) {
  const body = await readJsonBody(req);
  const title = cleanText(body.title, 160);
  if (!title) throw new HttpError(400, 'title_required');
  if (!normalizeTitle(title)) throw new HttpError(400, 'title_required');
  const type = String(body.type || '').trim().toLowerCase();
  if (!SUGGEST_TYPES.has(type)) throw new HttpError(400, 'invalid_type');
  const norm = normalizeTitle(title);
  const existing = db.suggests.find((s) => isPlainObject(s) && s.type === type && normalizeTitle(s.title) === norm);
  if (existing) {
    sendJson(req, res, 200, { suggest: existing, duplicate: true });
    return;
  }
  if (db.suggests.length >= MAX_SUGGESTS) throw new HttpError(429, 'too_many_suggests');
  const user = session ? session.login : cleanText(body.user, 40) || 'Аноним';
  const suggest = {
    id: 's' + crypto.randomBytes(6).toString('hex'),
    title,
    type,
    user,
    desc: '',
    genre: '',
    year: 0,
    matchedTitle: '',
    lookupDone: false,
    found: false,
    ts: Date.now(),
  };
  db.suggests.push(suggest);
  await persist();
  sendJson(req, res, 201, { suggest });
}

async function handleSuggestPatch(req, res, id) {
  const s = db.suggests.find((x) => isPlainObject(x) && x.id === id);
  if (!s) throw new HttpError(404, 'suggest_not_found');
  const body = await readJsonBody(req);
  const has = (k) => own.call(body, k) && body[k] !== undefined;
  if (has('matchedTitle')) s.matchedTitle = cleanText(body.matchedTitle, 200);
  if (has('desc')) s.desc = cleanMulti(body.desc, 2000);
  if (has('genre')) s.genre = cleanText(body.genre, 80);
  if (has('year')) s.year = clampInt(body.year, 1800, 2100, 0);
  if (has('poster')) {
    try {
      s.poster = body.poster === null ? null : posterValue(body.poster);
    } catch (e) {
      if (e instanceof HttpError) s.poster = null;
      else throw e;
    }
  }
  if (has('lookupDone')) s.lookupDone = body.lookupDone === true;
  if (has('found')) s.found = body.found === true;
  if (has('source')) s.source = cleanText(body.source, 120);
  if (has('siteId')) s.siteId = cleanText(body.siteId, 64);
  if (has('addedId')) s.addedId = cleanText(body.addedId, 64);
  await persist();
  sendJson(req, res, 200, { suggest: s });
}

function handleSuggestDelete(req, res, session, id) {
  if (!requireOwner(req, res, session)) return;
  const idx = db.suggests.findIndex((x) => isPlainObject(x) && x.id === id);
  if (idx < 0) throw new HttpError(404, 'suggest_not_found');
  db.suggests.splice(idx, 1);
  persist().catch(() => {});
  sendJson(req, res, 200, { ok: true });
}

function ratingSummary(titleId) {
  const row = isPlainObject(db.ratings[titleId]) ? db.ratings[titleId] : {};
  let sum = 0;
  let count = 0;
  for (const v of Object.values(row)) {
    const n = Number(v);
    if (isFinite(n) && n > 0) {
      sum += n;
      count += 1;
    }
  }
  return { avg: count ? Math.round((sum / count) * 100) / 100 : 0, count };
}

function sanitizeUserData(body) {
  const out = { watchlist: [], watched: [], lists: {}, plannedItems: [], history: [], avatar: '' };
  const idList = (arr, max) => {
    const res = [];
    if (!Array.isArray(arr)) return res;
    for (const v of arr) {
      if (res.length >= max) break;
      const id = String(v == null ? '' : v).trim();
      if (isTitleId(id) && !res.includes(id)) res.push(id);
    }
    return res;
  };
  if (!isPlainObject(body)) return out;
  out.watchlist = idList(body.watchlist, 500);
  out.watched = idList(body.watched, 500);
  if (isPlainObject(body.lists)) {
    let n = 0;
    for (const [k, v] of Object.entries(body.lists)) {
      if (n >= 100) break;
      if (!isTitleId(k) || !isPlainObject(v)) continue;
      out.lists[k] = { name: cleanText(v.name, 60) || 'Плейлист', items: idList(v.items, 300) };
      n += 1;
    }
  }
  if (Array.isArray(body.plannedItems)) {
    for (const item of body.plannedItems) {
      if (out.plannedItems.length >= 200) break;
      if (!isPlainObject(item)) continue;
      const id = String(item.id == null ? '' : item.id).trim();
      if (!isTitleId(id)) continue;
      try {
        const fields = cleanTitleFields(item, null);
        out.plannedItems.push({ id, ...fields });
      } catch (e) {
        if (!(e instanceof HttpError)) throw e;
      }
    }
  }
  if (Array.isArray(body.history)) {
    const seen = new Set();
    for (const h of body.history) {
      if (out.history.length >= 200) break;
      if (!isPlainObject(h)) continue;
      const id = String(h.id == null ? '' : h.id).trim();
      if (!isTitleId(id) || seen.has(id)) continue;
      seen.add(id);
      out.history.push({ id, ts: Math.max(0, Math.floor(Number(h.ts) || 0)) });
    }
  }
  if (typeof body.avatar === 'string' && body.avatar.length <= 400000 && /^data:image\/(png|jpe?g|webp|gif);base64,[A-Za-z0-9+/=]+$/.test(body.avatar)) {
    out.avatar = body.avatar;
  }
  return out;
}

function handleUserDataGet(req, res, session) {
  if (!requireUser(req, res, session)) return;
  const d = isPlainObject(db.userdata[session.login]) ? db.userdata[session.login] : null;
  sendJson(req, res, 200, {
    watchlist: d && Array.isArray(d.watchlist) ? d.watchlist : [],
    watched: d && Array.isArray(d.watched) ? d.watched : [],
    lists: d && isPlainObject(d.lists) ? d.lists : {},
    plannedItems: d && Array.isArray(d.plannedItems) ? d.plannedItems : [],
    history: d && Array.isArray(d.history) ? d.history : [],
    avatar: d && typeof d.avatar === 'string' ? d.avatar : '',
  });
}

async function handleUserDataSet(req, res, session) {
  if (!requireUser(req, res, session)) return;
  const body = await readJsonBody(req, MAX_BODY * 4);
  db.userdata[session.login] = sanitizeUserData(body);
  await persist();
  sendJson(req, res, 200, { ok: true });
}

function handleCommentDelete(req, res, session, titleId, commentId) {
  if (!requireOwner(req, res, session)) return;
  const list = Array.isArray(db.comments[titleId]) ? db.comments[titleId] : [];
  const idx = list.findIndex((c) => isPlainObject(c) && c.id === commentId);
  if (idx < 0) throw new HttpError(404, 'comment_not_found');
  list.splice(idx, 1);
  if (!list.length) delete db.comments[titleId];
  persist().catch(() => {});
  sendJson(req, res, 200, { ok: true });
}

async function handleRating(req, res, session) {
  if (!requireUser(req, res, session)) return;
  const body = await readJsonBody(req);
  const titleId = String(body.titleId || '').trim();
  if (!isTitleId(titleId)) throw new HttpError(400, 'invalid_title_id');
  const value = toNumber(body.value);
  if (value === null || value < 0 || value > 10) throw new HttpError(400, 'invalid_value');
  if (!isPlainObject(db.ratings[titleId])) db.ratings[titleId] = {};
  const row = db.ratings[titleId];
  if (value === 0) {
    delete row[session.login];
    if (!Object.keys(row).length) delete db.ratings[titleId];
  } else {
    row[session.login] = Math.round(value * 10) / 10;
  }
  await persist();
  const summary = ratingSummary(titleId);
  sendJson(req, res, 200, {
    avg: summary.avg,
    count: summary.count,
    my: value === 0 ? 0 : row[session.login],
  });
}

async function handleComment(req, res, session) {
  if (!requireUser(req, res, session)) return;
  const body = await readJsonBody(req);
  const titleId = String(body.titleId || '').trim();
  if (!isTitleId(titleId)) throw new HttpError(400, 'invalid_title_id');
  const text = cleanMulti(body.text, 300);
  if (!text) throw new HttpError(400, 'text_required');
  if (!Array.isArray(db.comments[titleId])) db.comments[titleId] = [];
  const list = db.comments[titleId];
  if (list.length >= MAX_COMMENTS_PER_TITLE) throw new HttpError(429, 'too_many_comments');
  let rate = 0;
  if (own.call(body, 'rate') && body.rate !== undefined && body.rate !== null) {
    rate = clampInt(body.rate, 0, 10, 0);
  }
  const comment = {
    id: 'c' + crypto.randomBytes(6).toString('hex'),
    user: session.displayName || session.login,
    login: session.login,
    avatar: /^https?:\/\//i.test(String(session.avatar || '')) ? String(session.avatar) : '',
    text,
    rate,
    when: commentDate(),
    ts: Date.now(),
  };
  list.push(comment);
  await persist();
  sendJson(req, res, 201, { comment: publicComment(comment) });
}

async function handleVote(req, res, session) {
  if (!requireUser(req, res, session)) return;
  const body = await readJsonBody(req);
  const titleId = String(body.titleId || '').trim();
  if (!isTitleId(titleId)) throw new HttpError(400, 'invalid_title_id');
  if (!own.call(body, 'kind')) throw new HttpError(400, 'invalid_kind');
  const kind = body.kind === null ? null : String(body.kind).toLowerCase();
  if (kind !== null && kind !== 'like' && kind !== 'dislike') throw new HttpError(400, 'invalid_kind');
  if (!isPlainObject(db.votes[titleId])) db.votes[titleId] = {};
  const row = db.votes[titleId];
  if (kind === null) delete row[session.login];
  else row[session.login] = kind;
  let likes = 0;
  let dislikes = 0;
  for (const v of Object.values(row)) {
    if (v === 'like') likes += 1;
    else if (v === 'dislike') dislikes += 1;
  }
  if (!Object.keys(row).length) delete db.votes[titleId];
  await persist();
  sendJson(req, res, 200, { likes, dislikes, myVote: kind === null ? null : row[session.login] });
}

function denyStatic(res, status, text) {
  res.statusCode = status;
  res.setHeader('Content-Type', 'text/plain; charset=utf-8');
  res.end(text);
}

function sendStatic(req, res, pathname) {
  if (req.method !== 'GET' && req.method !== 'HEAD') {
    res.statusCode = 405;
    res.setHeader('Allow', 'GET, HEAD');
    res.setHeader('Content-Type', 'application/json; charset=utf-8');
    res.end(JSON.stringify({ error: 'method_not_allowed' }));
    return;
  }
  let rel;
  try {
    rel = decodeURIComponent(pathname);
  } catch (e) {
    denyStatic(res, 400, 'Bad Request');
    return;
  }
  if (rel === '/' || rel === '') rel = '/sonrayftfilms.html';
  if (rel.includes('\0') || rel.includes('\\') || /(^|\/)\.\.(\/|$)/.test(rel)) {
    res.statusCode = 400;
    res.setHeader('Content-Type', 'application/json; charset=utf-8');
    res.end(JSON.stringify({ error: 'bad_path' }));
    return;
  }
  const segments = rel.split('/').filter((s) => s && s !== '.');
  if (!segments.length || segments.some((s) => s.startsWith('.'))) {
    denyStatic(res, 404, 'Not Found');
    return;
  }
  const target = path.resolve(STATIC_DIR, ...segments);
  const relCheck = path.relative(STATIC_DIR, target);
  if (!relCheck || relCheck.startsWith('..') || path.isAbsolute(relCheck)) {
    denyStatic(res, 403, 'Forbidden');
    return;
  }
  if (segments.includes('backend')) {
    denyStatic(res, 403, 'Forbidden');
    return;
  }
  const ext = path.extname(target).toLowerCase();
  if (!MIME[ext] || (ext === '.json' && path.basename(target).toLowerCase() === 'data.json')) {
    denyStatic(res, 404, 'Not Found');
    return;
  }
  fs.realpath(target, (rpErr, real) => {
    if (rpErr) {
      denyStatic(res, 404, 'Not Found');
      return;
    }
    const realRel = path.relative(STATIC_DIR, real);
    if (realRel.startsWith('..') || path.isAbsolute(realRel) || realRel.split(path.sep).includes('backend')) {
      denyStatic(res, 403, 'Forbidden');
      return;
    }
    fs.stat(real, (err, st) => {
      if (err || !st.isFile()) {
        denyStatic(res, 404, 'Not Found');
        return;
      }
      res.statusCode = 200;
      res.setHeader('Content-Type', MIME[ext]);
      res.setHeader('Content-Length', st.size);
      res.setHeader('Cache-Control', ext === '.html' ? 'no-cache' : 'public, max-age=300');
      res.setHeader('X-Content-Type-Options', 'nosniff');
      if (req.method === 'HEAD') {
        res.end();
        return;
      }
      const stream = fs.createReadStream(real);
      stream.on('error', () => {
        if (!res.headersSent) res.statusCode = 500;
        res.end();
      });
      stream.pipe(res);
    });
  });
}

async function handleApi(req, res, url) {
  const method = req.method === 'HEAD' ? 'GET' : req.method;
  const pathname = url.pathname.replace(/\/+$/, '') || '/';

  if (pathname === '/api/state' && method === 'GET') {
    sendJson(req, res, 200, buildState(getSession(req)));
    return;
  }
  if (pathname === '/api/me' && method === 'GET') {
    sendJson(req, res, 200, { user: userPayload(getSession(req)) });
    return;
  }
  if (pathname === '/api/me/data' && method === 'GET') {
    handleUserDataGet(req, res, getSession(req));
    return;
  }
  if (pathname === '/api/me/data' && method === 'PUT') {
    await handleUserDataSet(req, res, getSession(req));
    return;
  }
  if (pathname === '/api/auth/twitch' && method === 'GET') {
    authTwitch(req, res, url);
    return;
  }
  if (pathname === '/api/auth/twitch/callback' && method === 'GET') {
    await authTwitchCallback(req, res, url);
    return;
  }
  if (pathname === '/api/auth/dev' && method === 'POST') {
    await authDev(req, res);
    return;
  }
  if (pathname === '/api/auth/logout' && method === 'POST') {
    authLogout(req, res, getSession(req));
    return;
  }
  if (pathname === '/api/titles' && method === 'POST') {
    await handleTitleCreate(req, res, getSession(req));
    return;
  }
  let m = pathname.match(/^\/api\/titles\/([A-Za-z0-9_-]{1,64})$/);
  if (m) {
    const id = m[1];
    if (method === 'PUT') {
      await handleTitleUpdate(req, res, getSession(req), id);
      return;
    }
    if (method === 'DELETE') {
      handleTitleDelete(req, res, getSession(req), id);
      return;
    }
  }
  if (pathname === '/api/suggests' && method === 'POST') {
    await handleSuggestCreate(req, res, getSession(req));
    return;
  }
  m = pathname.match(/^\/api\/suggests\/([A-Za-z0-9_-]{1,64})$/);
  if (m) {
    const id = m[1];
    if (method === 'PATCH') {
      await handleSuggestPatch(req, res, id);
      return;
    }
    if (method === 'DELETE') {
      handleSuggestDelete(req, res, getSession(req), id);
      return;
    }
  }
  if (pathname === '/api/ratings' && method === 'POST') {
    await handleRating(req, res, getSession(req));
    return;
  }
  if (pathname === '/api/comments' && method === 'POST') {
    await handleComment(req, res, getSession(req));
    return;
  }
  m = pathname.match(/^\/api\/comments\/([A-Za-z0-9_-]{1,64})\/([A-Za-z0-9_-]{1,64})$/);
  if (m) {
    if (method === 'DELETE') {
      handleCommentDelete(req, res, getSession(req), m[1], m[2]);
      return;
    }
  }
  if (pathname === '/api/votes' && method === 'POST') {
    await handleVote(req, res, getSession(req));
    return;
  }
  sendJson(req, res, 404, { error: 'not_found' });
}

const server = http.createServer(async (req, res) => {
  try {
    setCors(req, res);
    if (req.method === 'OPTIONS') {
      res.statusCode = 204;
      res.end();
      return;
    }
    const host = req.headers.host || 'localhost';
    const url = new URL(req.url || '/', 'http://' + host);
    res.setHeader('X-Content-Type-Options', 'nosniff');
    if (url.pathname === '/api' || url.pathname.startsWith('/api/')) {
      if (req.method !== 'GET' && req.method !== 'HEAD' && req.method !== 'OPTIONS') {
        if (rateLimited(req)) {
          sendJson(req, res, 429, { error: 'rate_limited' });
          return;
        }
      }
      await handleApi(req, res, url);
      return;
    }
    sendStatic(req, res, url.pathname);
  } catch (e) {
    if (res.headersSent) {
      try {
        res.end();
      } catch (x) {}
      return;
    }
    if (e instanceof HttpError) {
      if (e.status === 413) {
        res.setHeader('Connection', 'close');
      }
      sendJson(req, res, e.status, { error: e.code });
    } else {
      console.error('[server] unexpected error:', e && e.message);
      sendJson(req, res, 500, { error: 'internal_error' });
    }
  }
});

function shutdown() {
  writeChain
    .catch(() => {})
    .then(() => ghFlushOnShutdown())
    .catch(() => {})
    .then(() => process.exit(0));
  setTimeout(() => process.exit(0), 8000).unref();
}

process.on('SIGINT', shutdown);
process.on('SIGTERM', shutdown);
process.on('unhandledRejection', (e) => {
  console.error('[server] unhandledRejection:', e && e.message);
});

initStorage().catch((e) => {
  console.error('[gh-sync] init error:', e && e.message);
}).finally(() => {
  server.listen(PORT, HOST, () => {
    console.log(`SFF backend on http://${HOST}:${PORT} (public: ${PUBLIC_URL})`);
    console.log(`data: ${DATA_FILE}; twitch: ${TWITCH_CONFIGURED ? 'on' : 'demo/off'}; dev login: ${SFF_DEV_LOGIN ? 'on' : 'off'}; gh-sync: ${GH_SYNC ? ('on ' + GH_DATA_REPO + '/' + GH_DATA_PATH + '@' + GH_DATA_BRANCH) : 'off'}`);
  });
});
