// Where everything is kept.
//
// The tracker saves by itself, on this device, after every change. If a GitHub token is entered under the
// Saved button, the same data is also kept in a secret Gist, so a laptop, phone and tablet show the same thing.
//
// Every topic, event, to-do and finished item carries the time it last changed, and so does each part of it that
// was changed later. When two copies meet, the newer version of each part wins: a rename on the laptop and a review
// on the phone are both kept. Nothing is dropped unless it was deleted on purpose. The data that the earlier version
// of this site saved is only read, never changed.
const Store = (() => {
  const KEY = 'study_tracker', DAILY = 'study_tracker_daily_copy', OLD_COPY = 'study_tracker_before_update', OLD_SEEN = 'study_tracker_old_seen';
  const KINDS = ['topics', 'events', 'todos', 'past'];
  const OLD_KEYS = ['ebbinghaus_units', 'ebbinghaus_calendar_events', 'ebbinghaus_completed_reviews', 'ebbinghaus_daily_checklist'];
  const DAY = 864e5, FORGET_AFTER = 400 * DAY, TOP_STAGE = INTERVALS.length - 1;
  let base = blank(), top = 0, problem = '', lastRaw = null;

  function blank() { return { v: 2, topics: {}, events: {}, todos: {}, past: {}, gone: {} }; }
  const read = k => { try { return localStorage.getItem(k); } catch { return null; } };
  const write = (k, v) => { try { localStorage.setItem(k, v); return true; } catch { return false; } };
  const drop = k => { try { localStorage.removeItem(k); } catch { /* blocked */ } };
  const clock = () => (top = Math.max(Date.now(), top + 1));                 // always later than anything seen so far

  /* ---------- one saved item: its fields, `at` (last change), and the time of each part that changed later ---------- */
  // Saved items are never changed in place, only replaced, so what was worked out about one can be kept
  const TIMES = { at: 1, since: 1, times: 1 };
  const TOGETHER = { topics: { stage: 'work', lastDate: 'work', dueOn: 'work' }, todos: { completed: 'work', doneOn: 'work' } };   // these only make sense as a pair
  const part = (kind, field) => (TOGETHER[kind] && TOGETHER[kind][field]) || field;
  const fields = r => Object.keys(r).filter(f => !TIMES[f] && r[f] !== undefined);
  const clean = r => Object.fromEntries(fields(r).map(f => [f, r[f]]));
  const text = r => JSON.stringify(fields(r).sort().map(f => [f, r[f]]));
  const texts = new WeakMap(), stamps = new WeakMap();
  const savedText = r => { let t = texts.get(r); if (t === undefined) texts.set(r, t = text(r)); return t; };
  const stamp = r => { let t = stamps.get(r); if (t === undefined) stamps.set(r, t = `${r.at}/${r.since ?? ''}/${Object.keys(r.times || {}).sort().map(p => p + r.times[p])}/${savedText(r)}`); return t; };
  const same = (a, b) => (a ? text(a) : '') === (b ? text(b) : '');
  const timeOf = (r, p) => r.times?.[p] ?? r.since ?? r.at;

  // An item as it is now, with a new time on each part that is different from before
  function changed(kind, was, now, time) {
    const times = { ...was.times }, differs = (a, b) => a !== b && JSON.stringify(a) !== JSON.stringify(b);
    new Set([...fields(was), ...fields(now)]).forEach(f => { if (differs(was[f], now[f])) times[part(kind, f)] = time; });
    return { ...clean(now), at: time, since: was.since ?? was.at, times };
  }

  // Two versions of one item. `settle` decides an exact tie: the second one is taken and counts as newer from then on.
  function join(kind, x, y, settle) {
    if (x === y || stamp(x) === stamp(y)) return x;
    const since = Math.max(x.since ?? x.at, y.since ?? y.at), out = {}, times = {}, of = (r, p) => Object.fromEntries(fields(r).filter(f => part(kind, f) === p).map(f => [f, r[f]]));
    let at = since;
    new Set([...fields(x), ...fields(y)].map(f => part(kind, f)).concat(Object.keys(x.times || {}), Object.keys(y.times || {}))).forEach(p => {
      const a = timeOf(x, p), b = timeOf(y, p), X = of(x, p), Y = of(y, p), tie = a === b && text(X) !== text(Y);
      const time = Math.max(a, b) + (tie && settle ? 1 : 0);
      Object.assign(out, a > b || (tie && !settle && text(X) > text(Y)) ? X : Y);
      if (time !== since) times[p] = time; if (time > at) at = time;
    });
    return { ...out, at, since, ...(Object.keys(times).length ? { times } : {}) };
  }

  /* ---------- whole copies ---------- */
  function see(s) { KINDS.forEach(k => Object.values(s[k]).forEach(r => { if (r.at > top) top = r.at; })); Object.values(s.gone).forEach(t => { if (t > top) top = t; }); return s; }
  const mark = s => KINDS.map(k => Object.keys(s[k]).sort().map(id => id + ':' + stamp(s[k][id])).join()).join('|') + '|' + Object.keys(s.gone).sort().map(id => id + ':' + s.gone[id]).join();
  function equal(a, b) {
    if (a === b) return true;
    const ids = Object.keys(a.gone); if (ids.length !== Object.keys(b.gone).length || ids.some(id => a.gone[id] !== b.gone[id])) return false;
    return KINDS.every(k => { const list = Object.keys(a[k]); return list.length === Object.keys(b[k]).length && list.every(id => b[k][id] && (a[k][id] === b[k][id] || stamp(a[k][id]) === stamp(b[k][id]))); });
  }

  // Reads a saved copy. Anything that isn't one gives null.
  function open(raw) {
    if (!raw) return null;
    try {
      const s = JSON.parse(raw), out = blank();
      if (!s || s.v !== 2) return null;
      KINDS.forEach(k => Object.entries(s[k] || {}).forEach(([id, r]) => { if (r && typeof r === 'object') out[k][id] = r.at > 0 ? r : { ...r, at: 1 }; }));
      Object.entries(s.gone || {}).forEach(([id, t]) => { if (t > 0) out.gone[id] = t; });
      return see(out);
    } catch { return null; }
  }

  // Puts two copies together. A deletion counts as a version too, and a topic that outlives its deletion keeps its history.
  function merge(a, b, settle) {
    const out = blank(), back = new Set();
    [a, b].forEach(s => Object.entries(s.gone).forEach(([id, t]) => { if (!(out.gone[id] >= t)) out.gone[id] = t; }));
    KINDS.forEach(k => new Set([...Object.keys(a[k]), ...Object.keys(b[k])]).forEach(id => {
      const x = a[k][id], y = b[k][id], r = !x ? y : !y ? x : join(k, x, y, settle), key = k + ':' + id, g = out.gone[key];
      if (g >= r.at && !(k === 'past' && r.kind !== 'todo' && back.has(String(r.id)))) return;
      if (g) { delete out.gone[key]; if (k === 'topics') back.add(String(id)); }
      out[k][id] = r;
    }));
    return out;
  }

  // What is on the page right now, with a new time on whatever changed since the last save
  function current() {
    const now = clock(), page = Page.collect(), out = blank();
    out.gone = { ...base.gone };
    KINDS.forEach(k => {
      Object.entries(page[k]).forEach(([id, r]) => {
        const was = base[k][id];
        if (was && savedText(was) === text(r)) { out[k][id] = was; return; }
        out[k][id] = was ? changed(k, was, r, now) : { ...clean(r), at: now }; delete out.gone[k + ':' + id];
      });
      Object.keys(base[k]).forEach(id => { if (!page[k][id]) out.gone[k + ':' + id] = now; });
    });
    Object.entries(out.gone).forEach(([id, t]) => { if (t < now - FORGET_AFTER) delete out.gone[id]; });
    return out;
  }

  // Writes to this device. If there is no room, the spare copies make way first.
  function put(s) {
    const json = JSON.stringify(s), ok = write(KEY, json) || (drop(DAILY), write(KEY, json)) || (drop(OLD_COPY), write(KEY, json));
    if (ok) lastRaw = json; problem = ok ? '' : 'full'; return ok;
  }

  // Saves the page, together with anything another tab or device has added in the meantime
  function save(other, settle) {
    const mine = current(), raw = read(KEY), disk = raw && raw === lastRaw ? base : open(raw);
    let out = disk && disk !== base ? merge(disk, mine) : mine;
    if (other) out = merge(out, see(other), settle);
    const news = !equal(out, mine), unsaved = problem || !disk || !equal(disk, out);
    base = out;
    if (unsaved) put(out);
    if (news) Page.show(out);
    return out;
  }

  function dailyCopy(raw) {
    const today = formatDate(new Date()), list = (() => { try { return JSON.parse(read(DAILY)) || []; } catch { return []; } })();
    if (list[0]?.day === today) return;
    write(DAILY, JSON.stringify([{ day: today, raw }, ...list].slice(0, 2)));
  }

  function load() {
    const raw = read(KEY);
    let s = open(raw);
    if (s) lastRaw = raw;
    else if (raw) {                                                          // unreadable: keep it aside and use the last good copy
      write(KEY + '_unreadable', raw);
      try { s = (JSON.parse(read(DAILY)) || []).map(c => open(c.raw)).find(Boolean) || null; } catch { s = null; }
    }
    if (s) { base = s; if (!lastRaw) put(s); dailyCopy(lastRaw || JSON.stringify(s)); catchUp(); Page.show(base); return; }
    const old = oldNow();
    if (Object.values(old).some(Boolean)) write(OLD_COPY, JSON.stringify({ savedOn: new Date().toISOString(), ...old }));
    base = see(fromOld(old)); if (put(base)) write(OLD_SEEN, JSON.stringify(old)); Page.show(base);
  }

  /* ---------- the earlier version's data ---------- */
  const oldNow = () => Object.fromEntries(OLD_KEYS.map(k => [k, read(k)]));
  // If the earlier page was used again after the first carry-over, bring in what was done there since: new topics, to-dos
  // and events, finished reviews, and to-dos that were checked off or reworded. That page also reloads an older list by itself
  // each time it opens, so anything missing or further back there is left alone here.
  function catchUp() {
    const old = oldNow(), raw = JSON.stringify(old), seenRaw = read(OLD_SEEN);
    if (raw === seenRaw) return;
    let was; try { was = fromOld(JSON.parse(seenRaw) || {}); } catch { was = blank(); }
    const is = fromOld(old), now = clock(), today = formatDate(new Date()), out = blank(); KINDS.concat('gone').forEach(k => { out[k] = { ...base[k] }; });
    const set = (k, id, r) => { const mine = out[k][id]; out[k][id] = mine ? changed(k, mine, r, now) : { ...clean(r), at: now }; delete out.gone[k + ':' + id]; };
    const isNew = (k, id) => !was[k][id] && !out[k][id] && !out.gone[k + ':' + id];
    Object.entries(is.topics).forEach(([id, r]) => {
      const before = was.topics[id], mine = out.topics[id];
      if (isNew('topics', id)) { set('topics', id, r); Object.entries(is.past).forEach(([key, p]) => { if (p.kind !== 'todo' && String(p.id) === String(id)) set('past', key, p); }); return; }
      if (!mine || !(r.lastDate > mine.lastDate) || (before && same(before, r))) return;
      const n = before ? (r.stage === TOP_STAGE && before.stage === TOP_STAGE ? 1 : Math.max(0, r.stage - before.stage)) : Math.max(0, r.stage - mine.stage);
      const span = Math.round((new Date(r.lastDate + 'T12:00:00') - new Date(mine.lastDate + 'T12:00:00')) / DAY), dayOf = i => i === n ? r.lastDate : shiftDateByDays(mine.lastDate, Math.round(span * i / n));
      for (let i = 1; i <= n; i++) {
        const stage = mine.stage + i, key = i === n ? `r:${id}:${r.lastDate}` : `r:${id}:n${stage}`;
        if (!out.past[key]) set('past', key, { id: mine.id, title: mine.title, system: mine.system, kind: 'review', day: dayOf(i), stage, ...(i < n ? { about: true } : r.lastDate === today ? { from: Math.min(TOP_STAGE, stage - 1), fromDate: dayOf(i - 1) } : {}) });
      }
      set('topics', id, { ...clean(mine), stage: Math.min(TOP_STAGE, mine.stage + n), lastDate: r.lastDate });
    });
    Object.entries(is.events).forEach(([id, r]) => { if (isNew('events', id)) set('events', id, r); });
    Object.entries(is.todos).forEach(([id, r]) => {
      const before = was.todos[id], mine = out.todos[id], next = isNew('todos', id) ? clean(r) : before && mine ? clean(mine) : null;
      if (!next) return;
      if (before && r.title !== before.title) next.title = r.title;
      if (!mine || r.completed !== before.completed) {
        if (!r.completed) { next.completed = false; delete next.doneOn; if (out.past['t:' + id]) { delete out.past['t:' + id]; out.gone['past:t:' + id] = now; } }
        else if (!mine?.completed) { next.completed = true; next.doneOn = today; set('past', 't:' + id, { id: r.id, title: next.title, kind: 'todo', day: today, about: true }); }
      }
      if (!mine || !same(mine, next)) set('todos', id, next);
    });
    base = out; if (put(out)) write(OLD_SEEN, raw);
  }
  const SAMPLES = { 1: ['USMLE Path: Cardiovascular Pathology', 0], 2: ['USMLE Pharm: Autonomic Nervous System', 1], 3: ['USMLE Physio: Renal Acid-Base Balance', 2] };
  const isSample = u => SAMPLES[u.id] && SAMPLES[u.id][0] === u.title && u.stage <= SAMPLES[u.id][1];
  // An example topic that was renamed has the same number on every device, so it gets one of its own, worked out from its name
  const ownId = u => SAMPLES[u.id] && SAMPLES[u.id][0] !== u.title ? 1000 + [...String(u.title)].reduce((h, c) => (h * 31 + c.codePointAt(0)) % 1e9, 7) : u.id;

  // The earlier version kept, for each topic, when it was added, how many reviews were done and the date of the last one.
  // Those are carried over as they are. The days of the reviews in between were never saved, so they are spread
  // over the time they must have happened in, and marked as estimates.
  function fromOld(old) {
    const out = blank(), parse = (k, d) => { try { return JSON.parse(old[k]) || d; } catch { return d; } };
    const units = parse('ebbinghaus_units', []), done = parse('ebbinghaus_completed_reviews', {}), list = parse('ebbinghaus_daily_checklist', {});
    const today = formatDate(new Date()), noon = d => new Date(d + 'T12:00:00').getTime(), dayOf = t => formatDate(new Date(t));
    const isDay = d => /^\d{4}-\d\d-\d\d$/.test(d || '');
    const dayOfId = id => { const t = Math.floor(Number(id)); return t > 1.5e12 && t < Date.now() + DAY ? dayOf(t) : null; };
    const made = id => dayOfId(id) ? Math.floor(Number(id)) : 1;
    const now = done.date === today && Array.isArray(done.reviews) ? new Map(done.reviews.filter(Boolean).map(r => [String(r.id), r])) : new Map();
    (Array.isArray(units) ? units : []).forEach(u => {
      if (!u || !u.title || isSample(u)) return;
      const last = isDay(u.lastDate) ? u.lastDate : today, n = Math.max(0, Math.min(Math.floor(u.stage) || 0, TOP_STAGE)), id = ownId(u), at = noon(last) - DAY / 2 + 60000;
      out.topics[id] = { id, title: String(u.title), system: String(u.system || 'Other'), stage: n, lastDate: last, ...(isDay(u.pausedAt) ? { pausedAt: u.pausedAt } : {}), at };
      const upTo = k => INTERVALS.slice(0, k).reduce((a, b) => a + b, 0), add = (key, r) => { out.past[key] = { id, title: String(u.title), system: String(u.system || 'Other'), ...r, at }; };
      let first = n ? dayOfId(id) : last, guess = false;
      if (n && (!first || first >= last)) { first = shiftDateByDays(last, -upTo(n)); guess = true; }
      add('f:' + id, { kind: 'first', day: first, ...(guess ? { about: true } : {}) });
      const span = Math.round((noon(last) - noon(first)) / DAY);
      for (let k = 1; k <= n; k++) {
        const r = k === n && now.get(String(u.id));
        if (r) add(`r:${id}:${last}`, { kind: 'review', day: last, stage: k, from: r.previousStage ?? k - 1, fromDate: r.previousLastDate || null });
        else add(`r:${id}:n${k}`, { kind: 'review', day: k === n ? last : shiftDateByDays(first, Math.min(span - 1, Math.max(Math.min(k, span - 1), Math.round(upTo(k) / upTo(n) * span)))), stage: k, ...(k < n ? { about: true } : {}) });
      }
    });
    const events = parse('ebbinghaus_calendar_events', []);
    (Array.isArray(events) ? events : []).forEach(e => { if (e && e.title && isDay(e.date)) out.events[e.id] = { id: e.id, title: String(e.title), date: e.date, time: e.time || '', repeat: e.repeat || 'never', at: made(e.id) }; });
    // Checked-off to-dos had no date at all, only the day they were written down, so that day is used as the estimate
    (Array.isArray(list.items) ? list.items : []).forEach((i, order) => {
      if (!i || !i.title) return;
      const day = dayOfId(i.id) || today, at = made(i.id);
      out.todos[i.id] = { id: i.id, title: String(i.title), completed: !!i.completed, ...(i.completed ? { doneOn: day } : {}), order, at };
      if (i.completed) out.past['t:' + i.id] = { id: i.id, title: String(i.title), kind: 'todo', day, about: true, at };
    });
    return out;
  }
  // The same, from a Gist that the earlier version wrote. How old it is isn't known, so anything else counts as newer.
  function fromOldGist(raw) {
    try { const s = fromOld({ ebbinghaus_units: JSON.stringify(JSON.parse(raw).units) }); KINDS.forEach(k => Object.values(s[k]).forEach(r => { r.at = 1; })); return s; } catch { return null; }
  }

  // Puts a downloaded copy back: what is missing here returns, and of what is still here the newer version stays
  function restore(raw) {
    let s = open(raw);
    if (!s) { try { const o = JSON.parse(raw); if (o && OLD_KEYS.some(k => o[k])) s = fromOld(Object.fromEntries(OLD_KEYS.map(k => [k, typeof o[k] === 'string' ? o[k] : o[k] ? JSON.stringify(o[k]) : null]))); } catch { /* not a copy */ } }
    if (!s) return false;
    const now = clock(), add = blank();
    KINDS.forEach(k => Object.entries(s[k]).forEach(([id, r]) => {
      if (base[k][id]) { add[k][id] = r; return; }
      const topic = k === 'past' && r.kind !== 'todo' && base.topics[r.id], todo = k === 'past' && r.kind === 'todo' && base.todos[r.id];
      if (topic && !(r.stage > topic.stage && s.topics[r.id] && join('topics', topic, s.topics[r.id]).stage >= r.stage)) return;   // its history is already here
      if (todo && !(s.todos[r.id] && join('todos', todo, s.todos[r.id]).completed)) return;   // open again since then
      add[k][id] = { ...clean(r), at: now };
    }));
    save(add); return true;
  }

  // Another tab or the small Quest Log window saved something
  addEventListener('storage', e => { if (e.key === KEY && e.newValue) { save(); Page.changed(); } });

  return { load, save, same, fields, open, merge, equal, mark, fromOld, fromOldGist, restore, get state() { return base; }, get problem() { return problem; }, get empty() { return KINDS.every(k => !Object.keys(base[k]).length) && !Object.keys(base.gone).length; } };
})();

/* ---------- the same data on other devices, through a secret GitHub Gist ---------- */
const Cloud = (() => {
  const API = 'https://api.github.com/gists', FILE = 'study-tracker.json', OLD_FILE = 'usmle-ebbinghaus-sync.json';
  const get = k => { try { return localStorage.getItem(k); } catch { return null; } }, put = (k, v) => { try { localStorage.setItem(k, v); } catch { /* not kept */ } };
  let state = 'off', last = 0, busy = false, again = false, looked = false, had = false, spare = [], oldest = '', timer;
  // A token entered in the earlier version is used until another one is entered here. What that version saved stays as it is.
  const token = () => { const own = get('study_tracker_token'); return own === 'off' ? '' : (own || get('usmle_github_token') || '').trim(); };
  const gist = () => (get('study_tracker_gist') || '').trim();
  const set = s => { state = s; Page.changed(); };

  async function call(url, method = 'GET', body) {
    const r = await fetch(url, { method, cache: 'no-store', signal: AbortSignal.timeout?.(45000), headers: { Authorization: 'token ' + token(), Accept: 'application/vnd.github+json', ...(body ? { 'Content-Type': 'application/json' } : {}) }, body: body && JSON.stringify(body) });
    if (!r.ok) throw Object.assign(new Error('GitHub said ' + r.status), { code: r.status });
    return r.json();
  }
  async function content(file) { if (!file) return ''; if (!file.truncated) return file.content || ''; const r = await fetch(file.raw_url, { cache: 'no-store' }); if (!r.ok) throw new Error('file ' + r.status); return r.text(); }
  // Each time the page opens: which Gist is it? Every device settles on the same one, also when two were made by accident.
  async function find() {
    const all = []; for (let n = 1; n <= 5; n++) { const page = await call(`${API}?per_page=100&page=${n}`); all.push(...page); if (page.length < 100) break; }
    const having = f => all.filter(g => g.files?.[f]).sort((a, b) => a.id < b.id ? -1 : 1), ours = having(FILE), before = having(OLD_FILE);
    looked = true; spare = ours.slice(1).map(g => g.id); oldest = [...before].sort((a, b) => a.updated_at < b.updated_at ? 1 : -1)[0]?.id || '';
    const id = (ours[0] || before[0])?.id || gist(); had = !!ours[0]; if (id) put('study_tracker_gist', id); return id;
  }
  const filesOf = async id => (await call(`${API}/${id}`)).files || {};

  async function run() {
    clearTimeout(timer);
    if (!token()) return set('off');
    if (busy) { again = true; return; }
    if (navigator.onLine === false) return set('offline');
    busy = true; again = false; set('working');
    try {
      let id = looked && gist() ? gist() : await find(), files = null;
      const look = async () => { try { files = id ? await filesOf(id) : null; } catch (e) { if (e.code !== 404) throw e; files = null; } };
      await look();
      if ((id && !files) || (had && files && !files[FILE])) { if (!files) put('study_tracker_gist', ''); id = await find(); await look(); if (!files) id = ''; }   // it was removed or replaced
      const others = [...spare]; for (const s of others) { const copy = Store.open(await content((await filesOf(s))[FILE])); if (copy) Store.save(copy, true); }
      const raw = files ? await content(files[FILE]) : '';
      let theirs = Store.open(raw);
      if (!theirs && Store.empty && oldest) Store.save(Store.fromOldGist(await content((await filesOf(oldest))[OLD_FILE])));
      const mine = Store.save(theirs, true);
      if (!theirs || !Store.equal(theirs, mine)) {
        const body = { description: 'USMLE Ebbinghaus Sync Data', files: { [FILE]: { content: JSON.stringify(mine) } } };
        if (id) await call(`${API}/${id}`, 'PATCH', body); else { put('study_tracker_gist', (await call(API, 'POST', { ...body, public: false })).id); looked = false; }
      }
      had = true;
      for (const s of others) { try { await call(`${API}/${s}`, 'PATCH', { files: { [FILE]: { filename: `study-tracker-joined-${Date.now()}.json` } } }); } catch { /* another device did it first */ } spare = spare.filter(x => x !== s); }   // everything in it is in the shared one now
      last = Date.now(); set('on');
    } catch (e) { set(e.code === 401 ? 'token' : e.code === 403 || e.code === 404 ? 'refused' : 'offline'); if (state === 'offline') timer = setTimeout(run, 60000); }
    finally { busy = false; }
    if (again) soon(1500);
  }
  function soon(ms = 4000) { if (!token()) return; clearTimeout(timer); timer = setTimeout(run, ms); }
  addEventListener('online', () => soon(500));
  addEventListener('offline', () => { if (token()) set('offline'); });
  document.addEventListener('visibilitychange', () => { if (!token()) return; if (document.hidden) { if (timer && state !== 'token') run(); } else if (Date.now() - last > 20000) run(); });
  setInterval(() => { if (!document.hidden && token() && state !== 'token' && Date.now() - last > 120000) run(); }, 30000);

  return { run, soon, connect(t) { t = t.trim(); if (t !== token()) put('study_tracker_gist', ''); put('study_tracker_token', t); looked = had = false; return run(); }, stop() { clearTimeout(timer); put('study_tracker_token', 'off'); set('off'); }, get state() { return state; }, get last() { return last; } };
})();
