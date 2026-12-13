// Panzerchess computer opponent. Runs as a Web Worker in the browser (no load on the server) or under Node for testing.
// Rules mirror server.js exactly. Search: alpha-beta with iterative deepening inside a time limit, so with fewer tanks left it searches deeper.
(function(){
'use strict';
const W=10,H=12,N=W*H,DX=[0,1,1,1,0,-1,-1,-1],DY=[1,1,0,-1,-1,-1,0,1];
const TYPES=['A','LT','MT','HT','TD'],TI={A:0,LT:1,MT:2,HT:3,TD:4};
const RANK=[1,2,3,4,5],SPD=[1,3,2,2,2],TAR=[2,3,3,2,1],TUR=[0,3,2,1,0],GN=[[6,5],[2,1],[3,2],[4,3],[3,2]];
const VAL=[430,260,320,400,450]; // material value (A is strong: long range, fires over blockers, kills anything not hit in the direct front)
const sq=(x,y)=>x*H+y;
const FORT=new Uint8Array(N),TEETH=new Uint8Array(N);
for(const k of['1,3','1,6','1,8','3,4','3,7','6,4','6,7','8,3','8,5','8,8']){const[x,y]=k.split(',').map(Number);FORT[sq(x,y)]=1}
for(const k of['4,0','6,0','4,1','6,1','3,10','5,10','3,11','5,11']){const[x,y]=k.split(',').map(Number);TEETH[sq(x,y)]=1}
const BASE=[sq(4,11),sq(5,0)]; // BASE[side] = square that side must reach
const WIN=1000000;
function kills(a,t,fort,rel){ // a,t = attacker/target type index; rel: 0 direct front,1/7 front,2/6 side,3/5 rear,4 direct rear
  if(a===0)return rel!==0;
  const d=RANK[a]-(RANK[t]+(fort?2:0));
  if(a===4&&t===4&&!fort)return rel!==1&&rel!==7;
  return d>0||(d===0&&rel>=2&&rel<=6)||(d===-1&&rel>=3&&rel<=5)||rel===4;
}
// direction index (0..7) from a vector, for any dx,dy in -11..11 (rounded to nearest 45 degrees)
const DIR=new Int8Array(23*23);
for(let dx=-11;dx<=11;dx++)for(let dy=-11;dy<=11;dy++){let a=Math.atan2(dx,dy);DIR[(dx+11)*23+dy+11]=((Math.round(a/(Math.PI/4))%8)+8)%8}
// zobrist keys (two 32-bit halves)
let seed=0x9e3779b9;const rnd32=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed|0};
const ZA=new Int32Array(12*N*64),ZB=new Int32Array(12*N*64);for(let i=0;i<ZA.length;i++){ZA[i]=rnd32();ZB[i]=rnd32()}
const zi=(u,s,h,o)=>(u*N+s)*64+h*8+o;

// ---------- position ----------
function makePos(units){
  const n=units.length,P={n,ids:units.map(u=>u.id),ut:new Int8Array(n),us:new Int8Array(n),ux:new Int8Array(n),uy:new Int8Array(n),uh:new Int8Array(n),uo:new Int8Array(n),
    alive:new Uint8Array(n),board:new Int8Array(N).fill(-1),cnt:[0,0],ha:0,hb:0};
  units.forEach((u,i)=>{P.ut[i]=TI[u.t];P.us[i]=u.s;P.ux[i]=u.x;P.uy[i]=u.y;P.uh[i]=u.h;P.uo[i]=u.o;P.alive[i]=1;P.board[sq(u.x,u.y)]=i;P.cnt[u.s]++;
    const z=zi(i,sq(u.x,u.y),u.h,u.o);P.ha^=ZA[z];P.hb^=ZB[z]});
  return P;
}
// move packing: u(4) x(4) y(4) h(3) o(3) kill+1(4) win(1)
const pk=(u,x,y,h,o,k,w)=>u|x<<4|y<<8|h<<12|o<<15|(k+1)<<18|w<<22;
const mU=m=>m&15,mX=m=>m>>4&15,mY=m=>m>>8&15,mH=m=>m>>12&7,mO=m=>m>>15&7,mK=m=>(m>>18&15)-1,mW=m=>m>>22&1;
function make(P,m,undo,ui){ // undo: Int32Array, store 6 values at ui
  const u=mU(m),k=mK(m);undo[ui]=P.ux[u];undo[ui+1]=P.uy[u];undo[ui+2]=P.uh[u];undo[ui+3]=P.uo[u];
  let z=zi(u,sq(P.ux[u],P.uy[u]),P.uh[u],P.uo[u]);P.ha^=ZA[z];P.hb^=ZB[z];P.board[sq(P.ux[u],P.uy[u])]=-1;
  if(k>=0){P.alive[k]=0;P.board[sq(P.ux[k],P.uy[k])]=-1;P.cnt[P.us[k]]--;z=zi(k,sq(P.ux[k],P.uy[k]),P.uh[k],P.uo[k]);P.ha^=ZA[z];P.hb^=ZB[z]}
  P.ux[u]=mX(m);P.uy[u]=mY(m);P.uh[u]=mH(m);P.uo[u]=mO(m);P.board[sq(P.ux[u],P.uy[u])]=u;
  z=zi(u,sq(P.ux[u],P.uy[u]),P.uh[u],P.uo[u]);P.ha^=ZA[z];P.hb^=ZB[z];
}
function unmake(P,m,undo,ui){
  const u=mU(m),k=mK(m);
  let z=zi(u,sq(P.ux[u],P.uy[u]),P.uh[u],P.uo[u]);P.ha^=ZA[z];P.hb^=ZB[z];P.board[sq(P.ux[u],P.uy[u])]=-1;
  P.ux[u]=undo[ui];P.uy[u]=undo[ui+1];P.uh[u]=undo[ui+2];P.uo[u]=undo[ui+3];P.board[sq(P.ux[u],P.uy[u])]=u;
  z=zi(u,sq(P.ux[u],P.uy[u]),P.uh[u],P.uo[u]);P.ha^=ZA[z];P.hb^=ZB[z];
  if(k>=0){P.alive[k]=1;P.board[sq(P.ux[k],P.uy[k])]=k;P.cnt[P.us[k]]++;z=zi(k,sq(P.ux[k],P.uy[k]),P.uh[k],P.uo[k]);P.ha^=ZA[z];P.hb^=ZB[z]}
}

// ---------- move generation: every distinct end result of playing one tank this turn ----------
// A turn's result = which tank, where it ends, hull/turret facing, and which enemy (if any) it destroyed.
// Shots that cannot destroy are skipped (they change nothing). Visited states are keyed on everything the server tracks.
const seen=new Set(),outStamp=new Int32Array(N*64*13);let stamp=0;
let G_P,G_u,G_t,G_s,G_from,G_out,G_n;
function dfs(x,y,h,o,sp,ta,tu,m,ex,mv,kill){
  const key=((((((((sq(x,y)*8+h)*8+o)*4+sp)*4+ta)*4+tu)*3+m)*2+ex)*2+mv)*13+kill+1;
  if(seen.has(key))return;seen.add(key);
  const P=G_P,s=G_s,t=G_t,here=sq(x,y);
  if(mv){const ok=(here*64+h*8+o)*13+kill+1;
    if(outStamp[ok]!==stamp){outStamp[ok]=stamp;const w=here===BASE[s]||(kill>=0&&P.cnt[s^1]===1)?1:0;G_out[G_n++]=pk(G_u,x,y,h,o,kill,w);if(w)return}
    else if(here===BASE[s])return;}
  // forward / reverse
  if(!ex){
    if(m!==2&&sp<SPD[t]){const nx=x+DX[h],ny=y+DY[h];
      if(nx>=0&&ny>=0&&nx<W&&ny<H){const k=sq(nx,ny),v=P.board[k];if((v<0||v===kill)&&k!==G_from)dfs(nx,ny,h,o,sp+1,ta,tu,1,FORT[k]|TEETH[k],1,kill)}}
    if(m!==1&&sp<1){const d=(h+4)&7,nx=x+DX[d],ny=y+DY[d];
      if(nx>=0&&ny>=0&&nx<W&&ny<H){const k=sq(nx,ny),v=P.board[k];if((v<0||v===kill)&&k!==G_from)dfs(nx,ny,h,o,sp+1,ta,tu,2,1,1,kill)}}
  }
  if(ta<TAR[t]){dfs(x,y,(h+1)&7,o,sp,ta+1,tu,m,ex,mv,kill);dfs(x,y,(h+7)&7,o,sp,ta+1,tu,m,ex,mv,kill)}
  if(tu<TUR[t]){dfs(x,y,h,(o+1)&7,sp,ta,tu+1,m,ex,mv,kill);dfs(x,y,h,(o+7)&7,sp,ta,tu+1,m,ex,mv,kill)}
  if(kill<0){const dir=(h+o)&7,rng=GN[t][dir&1];
    for(let i=1;i<=rng;i++){const tx=x+DX[dir]*i,ty=y+DY[dir]*i;if(tx<0||ty<0||tx>=W||ty>=H)break;const k=sq(tx,ty),v=P.board[k];
      if(v>=0&&P.us[v]!==s&&kills(t,P.ut[v],FORT[k],((dir+4)-P.uh[v]+8)&7))dfs(x,y,h,o,sp,ta,tu,m,ex,mv,v);
      if(t===0)continue;if(v>=0||FORT[k])break}}
}
function gen(P,s,out){
  G_P=P;G_s=s;G_out=out;G_n=0;
  for(let u=0;u<P.n;u++){if(!P.alive[u]||P.us[u]!==s)continue;
    const h0=sq(P.ux[u],P.uy[u]);G_u=u;G_t=P.ut[u];G_from=FORT[h0]?h0:-1;stamp++;seen.clear();
    P.board[h0]=-1;dfs(P.ux[u],P.uy[u],P.uh[u],P.uo[u],0,0,0,0,0,0,-1);P.board[h0]=u;}
  return G_n;
}

// ---------- evaluation (from side 0's point of view) ----------
function chebBase(x,y,b){return Math.max(Math.abs(x-(b/H|0)),Math.abs(y-b%H))}
function evaluate(P,toMove){
  let e=0;const n=P.n;
  for(let u=0;u<n;u++){if(!P.alive[u])continue;const s=P.us[u],t=P.ut[u],sg=s?-1:1,x=P.ux[u],y=P.uy[u],k=sq(x,y);
    let v=VAL[t];
    // advance towards the enemy base; much more as it gets close
    const d=chebBase(x,y,BASE[s]);v+=(11-d)*(t===0?2:6)+(d<=3?(4-d)*45:0);
    if(FORT[k])v+=18;
    // armour facing and direct lines of fire with every enemy tank
    let worst=0,threat=0;
    for(let w=0;w<n;w++){if(!P.alive[w]||P.us[w]===s)continue;
      const dx=P.ux[w]-x,dy=P.uy[w]-y,dist=Math.max(Math.abs(dx),Math.abs(dy)),dir=DIR[(dx+11)*23+dy+11],rel=(dir-P.uh[u]+8)&7;
      const exposed=kills(P.ut[w],t,FORT[k],rel); // could w destroy u from where it stands?
      if(dist<=4&&exposed)v-=(rel===4?28:rel>=3&&rel<=5?18:8)*(5-dist)/2;
      if(dx===0||dy===0||Math.abs(dx)===Math.abs(dy)){
        // w is on a line with u: real shooting chances right now (one turn of rotation is assumed available)
        const diag=dx!==0&&dy!==0?1:0;
        if(exposed&&dist<=GN[P.ut[w]][diag]&&clear(P,P.ux[w],P.uy[w],x,y,P.ut[w]))worst=Math.max(worst,VAL[t]);
        const wr=((dir+4)-P.uh[w]+8)&7,wk=sq(P.ux[w],P.uy[w]); // u shooting at w
        if(kills(t,P.ut[w],FORT[wk],wr)&&dist<=GN[t][diag]&&clear(P,x,y,P.ux[w],P.uy[w],t))threat=Math.max(threat,VAL[P.ut[w]]);
      }}
    // a tank under fire matters a lot if the enemy moves next, less if we move next (we may dodge or shoot first)
    if(worst)v-=s===toMove?worst*0.12:worst*0.55;
    if(threat)v+=s===toMove?threat*0.35:threat*0.06;
    e+=sg*v;}
  return e;
}
function clear(P,x0,y0,x1,y1,t){ // nothing between shooter and target (artillery ignores blockers)
  if(t===0)return true;const dx=Math.sign(x1-x0),dy=Math.sign(y1-y0);let x=x0+dx,y=y0+dy;
  while(x!==x1||y!==y1){const k=sq(x,y);if(P.board[k]>=0||FORT[k])return false;x+=dx;y+=dy}return true;
}

// ---------- search ----------
const MAXPLY=40,BUF=[],SC=[],UNDO=new Int32Array(MAXPLY*4+8);
for(let i=0;i<MAXPLY;i++){BUF.push(new Int32Array(6000));SC.push(new Float64Array(6000))}
const TT=new Map();const TTMAX=600000;
let deadline=0,nodes=0;const ABORT={};
function order(P,s,ply,n,depth,ttm){
  const b=BUF[ply],sc=SC[ply],sign=s?-1:1;
  for(let i=0;i<n;i++){const m=b[i];let v=0;
    if(m===ttm)v=1e9;else if(mW(m))v=1e8;else{const k=mK(m);if(k>=0)v=1e6+VAL[P.ut[k]]*10-VAL[P.ut[mU(m)]];
      if(depth>=2){make(P,m,UNDO,ply*4);v+=sign*evaluate(P,s^1);unmake(P,m,UNDO,ply*4)}}
    sc[i]=v;}
  // insertion-free sort of indices by score (descending)
  const idx=Array.from({length:n},(_,i)=>i).sort((a,c)=>sc[c]-sc[a]);
  const tmp=idx.map(i=>b[i]);for(let i=0;i<n;i++)b[i]=tmp[i];
}
function search(P,s,depth,alpha,beta,ply){
  if((++nodes&511)===0&&Date.now()>deadline)throw ABORT;
  if(depth<=0){const e=evaluate(P,s);return s?-e:e}
  const key=(P.ha&0x1fffff)*4294967296+((P.hb^(s?0x5bd1e995:0))>>>0);
  const te=TT.get(key);let ttm=-1;
  if(te){ttm=te.m;if(te.d>=depth){if(te.f===0)return te.v;if(te.f===1&&te.v>=beta)return te.v;if(te.f===2&&te.v<=alpha)return te.v}}
  const b=BUF[ply],n=gen(P,s,b);
  if(n===0)return -WIN+ply; // cannot move: loses
  for(let i=0;i<n;i++)if(mW(b[i]))return WIN-ply-1;
  order(P,s,ply,n,depth,ttm);
  const a0=alpha;let best=-Infinity,bm=b[0];
  for(let i=0;i<n;i++){const m=b[i];make(P,m,UNDO,ply*4);let v;
    try{v=-search(P,s^1,depth-1,-beta,-alpha,ply+1)}finally{unmake(P,m,UNDO,ply*4)}
    if(v>best){best=v;bm=m}if(v>alpha)alpha=v;if(alpha>=beta)break;}
  if(TT.size>TTMAX)TT.clear();
  TT.set(key,{d:depth,v:best,m:bm,f:best<=a0?2:best>=beta?1:0});
  return best;
}
const LEVELS={easy:{ms:400,max:1,noise:180},normal:{ms:2000,max:2,noise:0},hard:{ms:7000,max:MAXPLY-2,noise:0}};
function think(units,side,level,msOverride){
  const L=LEVELS[level]||LEVELS.hard,t0=Date.now(),P=makePos(units);
  deadline=t0+(msOverride||L.ms);nodes=0;TT.clear();
  const root=new Int32Array(6000),n=gen(P,side,root);if(!n)return null;
  let moves=Array.from(root.subarray(0,n)),best=moves[0],bestV=0,reached=0;
  const win=moves.find(mW);
  if(win!==undefined){best=win;bestV=WIN;reached=1}
  else{
    let scores=new Map();
    for(let depth=1;depth<=L.max;depth++){
      // order root moves: previous iteration's scores, else cheap static order
      if(depth===1){BUF[0].set(moves);order(P,side,0,n,2,-1);moves=Array.from(BUF[0].subarray(0,n))}
      else moves.sort((a,c)=>(scores.get(c)??-Infinity)-(scores.get(a)??-Infinity));
      const ns=new Map();let alpha=-Infinity,cb=moves[0],cv=-Infinity,done=true;
      try{for(const m of moves){make(P,m,UNDO,0);let v;
          try{v=-search(P,side^1,depth-1,-Infinity,-alpha,1)}finally{unmake(P,m,UNDO,0)}
          if(L.noise)v+=Math.random()*L.noise;
          ns.set(m,v);if(v>cv){cv=v;cb=m}if(v>alpha)alpha=v;}
      }catch(e){if(e!==ABORT)throw e;done=false}
      // an unfinished iteration still counts if its best is the first (previous best) move or improved on it
      if(done||(ns.size&&cb!==undefined&&ns.has(moves[0])&&cv>=(ns.get(moves[0])))){best=cb;bestV=cv}
      if(!done)break;
      reached=depth;scores=ns;
      if(Math.abs(cv)>WIN/2)break; // forced win or loss found
      if(Date.now()-t0>(msOverride||L.ms)*0.55&&depth>=2)break; // next depth would not finish in time
    }
  }
  return{uid:P.ids[mU(best)],ops:path(units,side,best),depth:reached,score:Math.round(bestV),nodes,ms:Date.now()-t0};
}
// ---------- turn the chosen result into the button presses the server expects (shortest sequence) ----------
function path(units,side,m){
  const P=makePos(units),u=mU(m),t=P.ut[u],h0=sq(P.ux[u],P.uy[u]),from=FORT[h0]?h0:-1;P.board[h0]=-1;
  const goal=[mX(m),mY(m),mH(m),mO(m),mK(m)];
  const start={x:P.ux[u],y:P.uy[u],h:P.uh[u],o:P.uo[u],sp:0,ta:0,tu:0,m:0,ex:0,mv:0,k:-1,ops:[]};
  const keyOf=a=>[a.x,a.y,a.h,a.o,a.sp,a.ta,a.tu,a.m,a.ex,a.mv,a.k].join();
  const q=[start],seenP=new Set([keyOf(start)]);
  while(q.length){const a=q.shift();
    if(a.mv&&a.x===goal[0]&&a.y===goal[1]&&a.h===goal[2]&&a.o===goal[3]&&a.k===goal[4])return[...a.ops,{op:'end'}];
    if(a.mv&&sq(a.x,a.y)===BASE[side])continue;
    const nx=[];
    if(!a.ex){
      if(a.m!==2&&a.sp<SPD[t]){const x=a.x+DX[a.h],y=a.y+DY[a.h];if(x>=0&&y>=0&&x<W&&y<H){const k=sq(x,y),v=P.board[k];if((v<0||v===a.k)&&k!==from)nx.push({...a,x,y,sp:a.sp+1,m:1,ex:FORT[k]|TEETH[k],mv:1,ops:[...a.ops,{op:'f'}]})}}
      if(a.m!==1&&a.sp<1){const d=(a.h+4)&7,x=a.x+DX[d],y=a.y+DY[d];if(x>=0&&y>=0&&x<W&&y<H){const k=sq(x,y),v=P.board[k];if((v<0||v===a.k)&&k!==from)nx.push({...a,x,y,sp:a.sp+1,m:2,ex:1,mv:1,ops:[...a.ops,{op:'b'}]})}}}
    if(a.ta<TAR[t]){nx.push({...a,h:(a.h+1)&7,ta:a.ta+1,ops:[...a.ops,{op:'r'}]});nx.push({...a,h:(a.h+7)&7,ta:a.ta+1,ops:[...a.ops,{op:'l'}]})}
    if(a.tu<TUR[t]){nx.push({...a,o:(a.o+1)&7,tu:a.tu+1,ops:[...a.ops,{op:'tr'}]});nx.push({...a,o:(a.o+7)&7,tu:a.tu+1,ops:[...a.ops,{op:'tl'}]})}
    if(a.k<0&&goal[4]>=0){const dir=(a.h+a.o)&7,rng=GN[t][dir&1];
      for(let i=1;i<=rng;i++){const x=a.x+DX[dir]*i,y=a.y+DY[dir]*i;if(x<0||y<0||x>=W||y>=H)break;const k=sq(x,y),v=P.board[k];
        if(v===goal[4]&&kills(t,P.ut[v],FORT[k],((dir+4)-P.uh[v]+8)&7))nx.push({...a,k:v,ops:[...a.ops,{op:'fire',tid:P.ids[v]}]});
        if(t===0)continue;if(v>=0||FORT[k])break}}
    for(const b of nx){const kk=keyOf(b);if(!seenP.has(kk)){seenP.add(kk);q.push(b)}}}
  return null;
}
const api={think,gen:(units,side)=>{const P=makePos(units),b=new Int32Array(6000),n=gen(P,side,b);return n},LEVELS};
if(typeof module!=='undefined'&&module.exports)module.exports=api;
else if(typeof self!=='undefined'&&typeof importScripts==='function')self.onmessage=e=>{const{units,side,level}=e.data;let r=null;try{r=think(units,side,level)}catch(err){r={error:String(err)}}self.postMessage(r)};
})();
