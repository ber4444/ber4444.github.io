(()=>{'use strict'; // own scope, so nothing here can replace the page's functions
// The 3D round house, drawn with Filament (the renderer behind Gabor Berenyi's chess board).
// 1 unit = 1 foot. The front door is at angle 0 (+z), angles run toward +x (right, seen from outside), the floor is y = 0.
{
const $=id=>document.getElementById(id),canvas=$('house'),view3=$('view');
const PI=Math.PI,TAU=PI*2,PITCH=7/12,OVER=.75,RING=2.1,THICK=.37,GROUND=-1.9;
const RAFTERS={16:20,20:24,24:28,32:36},ACROSS={16:'15 ft 3 in',20:'19 ft 3 in',24:'23 ft 3 in',32:'31 ft 3 in'},AREA={16:183,20:291,24:425,32:767};
const sunAt=([t,e])=>[Math.sin(t)*Math.cos(e),Math.sin(e),Math.cos(t)*Math.cos(e)];
// The hill, same formula as the pictures around it (bl/terrain.py).
const rim=t=>62+13*Math.sin(2*t+1)+8*Math.sin(3*t+.4);
const hill=(r,t)=>{const q=Math.max(0,r-rim(t)),f=(Math.sqrt(q*q+4900)-70)*(.5+.1*Math.sin(3*t+2)+.06*Math.sin(7*t));return GROUND-1400*(1-Math.exp(-f/1400));};
const BOULDERS=[[-31,-26,4.2,1],[-35,-20,2.6,2],[-27,-33,2.0,3],[34,-30,3.4,4],[39,-24,2.2,5],[27,27,1.9,6],[-41,17,3.0,7],[-36,23,1.6,8],[10,-46,2.8,9],[17,-49,1.7,10],[-12,-52,3.6,11],[52,6,2.6,12],[47,12,1.5,13],[-55,-8,2.7,14]];
const lin=s=>[1,3,5].map(i=>{const v=parseInt(s.slice(i,i+2),16)/255;return v<=.04045?v/12.92:((v+.055)/1.055)**2.4;});
const TEX=['maple','birch','floor','cedar','sapele','panel','deck','steel','ground','rug','rock'],HOME_TEX=['pine','rug2','granite','velvet'],MATS=['room','out','glass','view','hill','shade','glow','blob'];
// Scenery: name, span up and down in degrees, and where each picture stands (feet from the house).
const LAYERS={sky:[90,0],far:[11,-28],r3:[5,-28,345],r2:[16,-24,220],r1:[28,-20,136]},DEG=PI/180;
const calm=matchMedia('(prefers-reduced-motion: reduce)');

/* ---------- small vector helpers and geometry batches ---------- */
const sub=(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]],dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const norm=a=>{const l=Math.sqrt(a[0]*a[0]+a[1]*a[1]+a[2]*a[2])||1;return[a[0]/l,a[1]/l,a[2]/l];};
const pol=(t,r,y)=>[Math.sin(t)*r,y,Math.cos(t)*r];
function quat(n,t,b){                                             // tangent frame packed the way Filament wants it
  t=norm(sub(t,n.map(x=>x*dot(n,t))));const c=cross(n,t),flip=dot(c,b)<0,m=[t,c,n];
  const [a,d,e]=m,tr=a[0]+d[1]+e[2];let q;
  if(tr>0){const s=Math.sqrt(tr+1)*2;q=[(d[2]-e[1])/s,(e[0]-a[2])/s,(a[1]-d[0])/s,s/4];}
  else if(a[0]>d[1]&&a[0]>e[2]){const s=Math.sqrt(1+a[0]-d[1]-e[2])*2;q=[s/4,(d[0]+a[1])/s,(e[0]+a[2])/s,(d[2]-e[1])/s];}
  else if(d[1]>e[2]){const s=Math.sqrt(1+d[1]-a[0]-e[2])*2;q=[(d[0]+a[1])/s,s/4,(e[1]+d[2])/s,(e[0]-a[2])/s];}
  else{const s=Math.sqrt(1+e[2]-a[0]-d[1])*2;q=[(e[0]+a[2])/s,(e[1]+d[2])/s,s/4,(a[1]-d[0])/s];}
  if(q[3]<0)q=q.map(x=>-x);if(q[3]<1e-4){q[3]=1e-4;}
  return flip?q.map(x=>-x):q;
}
class Batch{
  constructor(){this.by=new Map();}
  tri(m,P,N,U,C){
    let b=this.by.get(m);if(!b)this.by.set(m,b={p:[],q:[],u:[],c:[]});
    // The shader turns normals toward the camera by which way a triangle winds, so the winding has to agree with the normal.
    if(!Array.isArray(C[0]))C=[C,C,C];
    if(dot(cross(sub(P[1],P[0]),sub(P[2],P[0])),N[0].map((x,i)=>x+N[1][i]+N[2][i]))<0){P=[P[0],P[2],P[1]];N=[N[0],N[2],N[1]];U=[U[0],U[2],U[1]];C=[C[0],C[2],C[1]];}
    const e1=sub(P[1],P[0]),e2=sub(P[2],P[0]),a=U[1][0]-U[0][0],c=U[1][1]-U[0][1],d=U[2][0]-U[0][0],f=U[2][1]-U[0][1],k=a*f-d*c;
    const s=Math.sign(k)||1;let T=e1.map((x,i)=>(x*f-e2[i]*c)*s),B=e2.map((x,i)=>(x*a-e1[i]*d)*s);
    if(dot(T,T)<1e-18)T=[1,.01,0];
    for(let i=0;i<3;i++){b.p.push(...P[i]);b.q.push(...quat(norm(N[i]),T,B));b.u.push(...U[i]);b.c.push(...C[i]);}
  }
  quad(m,P,N,U,C){if(!Array.isArray(N[0]))N=[N,N,N,N];if(!Array.isArray(C[0]))C=[C,C,C,C];
    this.tri(m,[P[0],P[1],P[2]],[N[0],N[1],N[2]],[U[0],U[1],U[2]],[C[0],C[1],C[2]]);this.tri(m,[P[0],P[2],P[3]],[N[0],N[2],N[3]],[U[0],U[2],U[3]],[C[0],C[2],C[3]]);}
  // Curved sheet on radius r, facing out (1) or in (-1), grain up.
  sheet(m,r,t0,t1,y0,y1,face,C,uv=(t,y)=>[t*r,y],step=.5){
    const n=Math.max(1,Math.ceil((t1-t0)*r/step));
    for(let i=0;i<n;i++){const a=t0+(t1-t0)*i/n,b=t0+(t1-t0)*(i+1)/n,q=[[a,y0],[b,y0],[b,y1],[a,y1]];
      this.quad(m,q.map(e=>pol(e[0],r,e[1])),q.map(e=>[Math.sin(e[0])*face,0,Math.cos(e[0])*face]),q.map(e=>uv(...e)),typeof C==='function'?q.map(e=>C(...e)):C);}
  }
  annulus(m,r0,r1,t0,t1,y,up,C,step=.6){
    const n=Math.max(1,Math.ceil((t1-t0)*r1/step));
    for(let i=0;i<n;i++){const a=t0+(t1-t0)*i/n,b=t0+(t1-t0)*(i+1)/n,q=[[r1,a],[r1,b],[r0,b],[r0,a]];
      this.quad(m,q.map(e=>pol(e[1],e[0],y)),[0,up,0],q.map(e=>[e[0],e[1]*r1]),C);}
  }
  // Bar bent around the house. Long bars get their grain along the bend.
  bend(m,r0,r1,t0,t1,y0,y1,C,step=.35){
    const long=(t1-t0)*r1>y1-y0,off=((t0*7.3+y0*3.1)%1+1)%1*2,uv=(t,y)=>long?[y+off,t*r1]:[t*r1+off,y];
    this.sheet(m,r1,t0,t1,y0,y1,1,C,uv,step);this.sheet(m,r0,t0,t1,y0,y1,-1,C,uv,step);
    this.annulus(m,r0,r1,t0,t1,y1,1,C,step);this.annulus(m,r0,r1,t0,t1,y0,-1,C,step);
    if(t1-t0<TAU-.001)for(const [t,s] of [[t0,-1],[t1,1]]){const P=[pol(t,r0,y0),pol(t,r1,y0),pol(t,r1,y1),pol(t,r0,y1)];
      this.quad(m,P,[Math.cos(t)*s,0,-Math.sin(t)*s],[[off,y0],[r1-r0+off,y0],[r1-r0+off,y1],[off,y1]],C);}
  }
  // Box from a centre and three half axes; grain follows its longest side.
  box(m,c,X,Y,Z,C){
    const A=[X,Y,Z],L=A.map(a=>Math.hypot(...a)),long=L.indexOf(Math.max(...L)),off=((c[0]*5.1+c[1]*2.3+c[2]*3.7)%1+1)%1*2;
    for(let i=0;i<3;i++)for(const s of [1,-1]){const n=norm(A[i].map(x=>x*s)),j=(i+1)%3,k=(i+2)%3,[g,w]=j===long?[j,k]:[k,j];
      const P=[[-1,-1],[1,-1],[1,1],[-1,1]].map(([a,b])=>c.map((x,q)=>x+A[i][q]*s+A[w][q]*a+A[g][q]*b));
      this.quad(m,P,n,[[-1,-1],[1,-1],[1,1],[-1,1]].map(([a,b])=>[a*L[w]+off,b*L[g]+off]),C);}
  }
  // Box with soft edges: cushions, mattresses, table tops. X,Y,Z are unit axes, s half sizes, r edge radius.
  soft(m,c,X,Y,Z,s,r,C,n=4,uvk=1){
    const pt=(f,a,b)=>{const v=[0,0,0],i=f>>1,j=(i+1)%3,k=(i+2)%3;v[i]=f&1?1:-1;v[j]=a;v[k]=b;return v;};
    const line=d=>{const e=Math.min(.999,r/d),L=[];for(let i=0;i<=n;i++)L.push(-1+e*(1-Math.cos(i/n*PI/2)));return L.concat(L.slice().reverse().map(x=>-x));};
    const place=v=>{const p=v.map((x,i)=>x*s[i]),q=p.map((x,i)=>Math.max(-(s[i]-r),Math.min(s[i]-r,x))),d=norm(p.map((x,i)=>x-q[i]+1e-9*x));const w=q.map((x,i)=>x+d[i]*r);
      return[c.map((o,i)=>o+X[i]*w[0]+Y[i]*w[1]+Z[i]*w[2]),[0,1,2].map(i=>X[i]*d[0]+Y[i]*d[1]+Z[i]*d[2]),w];};
    for(let f=0;f<6;f++){const i=f>>1,j=(i+1)%3,k=(i+2)%3,A=line(s[j]),B=line(s[k]);
      for(let a=0;a<A.length-1;a++)for(let b=0;b<B.length-1;b++){if(A[a+1]-A[a]<1e-6||B[b+1]-B[b]<1e-6)continue;
        const Q=[[A[a],B[b]],[A[a+1],B[b]],[A[a+1],B[b+1]],[A[a],B[b+1]]].map(e=>place(pt(f,...e)));if(!(f&1))Q.reverse();
        this.quad(m,Q.map(e=>e[0]),Q.map(e=>e[1]),Q.map(e=>[e[2][j]*uvk,e[2][k]*uvk]),C);}}
  }
  // Lathe: rings of [radius, height] turned around an upright axis.
  lathe(m,c,ring,C,seg=24){for(let j=0;j<ring.length-1;j++){const [r0,y0]=ring[j],[r1,y1]=ring[j+1],nn=norm([y1-y0,-(r1-r0),0]);
    for(let i=0;i<seg;i++){const a=i/seg*TAU,b=(i+1)/seg*TAU,q=[[a,r0,y0],[b,r0,y0],[b,r1,y1],[a,r1,y1]];
      this.quad(m,q.map(([t,r,y])=>[c[0]+Math.sin(t)*r,c[1]+y,c[2]+Math.cos(t)*r]),q.map(([t])=>[Math.sin(t)*nn[0],nn[1],Math.cos(t)*nn[0]]),q.map(([t,,y])=>[t,y]),C);}}}
  tube(m,c,r0,r1,y0,y1,C,seg=20){const o=c;for(let i=0;i<seg;i++){const a=i/seg*TAU,b=(i+1)/seg*TAU,P=(t,r,y)=>[o[0]+Math.sin(t)*r,y,o[2]+Math.cos(t)*r];
    this.quad(m,[P(a,r0,y0),P(b,r0,y0),P(b,r1,y1),P(a,r1,y1)],[a,b,b,a].map(t=>[Math.sin(t),0,Math.cos(t)]),[[a,y0],[b,y0],[b,y1],[a,y1]],C);
    this.tri(m,[P(a,r0,y0),P(b,r0,y0),[o[0],y0,o[2]]],[[0,-1,0],[0,-1,0],[0,-1,0]],[[0,0],[1,0],[0,1]],C);this.tri(m,[P(a,r1,y1),P(b,r1,y1),[o[0],y1,o[2]]],[[0,1,0],[0,1,0],[0,1,0]],[[0,0],[1,0],[0,1]],C);}}
}
// Vertex colour: shade, which part of the room lights it, tone, 0 = ceiling board between rafters.
const FLOOR=.125,SIDE=.375,CEIL=.625,CROWN=.875;
const col=(k,ao=1,tone=.5,flag=1)=>[ao,k,tone,flag];

/* ---------- the house ---------- */
const KIND={w:{w:2.85,y0:2.35,y1:7.2,glass:.72},d:{w:3,y0:0,y1:6.85,glass:.8,door:true},f:{w:4.75,y0:0,y1:6.85,glass:.8,door:true}};
function openings(s){                                             // section i of n sits at angle i/n of a full turn
  const o=String(s.open||'f'),n=o.length,R=s.size/2,out=[];
  for(let i=0;i<n;i++)if(KIND[o[i]])out.push({...KIND[o[i]],kind:o[i],t:i/n*TAU});
  for(const q of out)q.h=Math.asin(q.w/2/R);
  return out;
}
function buildHouse(s,mode){
  const b=new Batch(),R=s.size/2,IN=R-THICK,N=RAFTERS[s.size],open=openings(s),metal=s.roof==='metal',inside=mode==='in',above=mode==='above';
  const H=s.height===10?10:8,HF=Math.min(H,7.92);                  // wall height, top of the window and door frames
  const wallM=s.wall==='cedar'?'cedar':'vinyl',sash=s.finish==='Black'?'black':'white';
  const wallC=(t,y)=>col(SIDE,.62+.38*Math.min(1,Math.min(y/.9,(H-y)/1.5))**.6);
  // Panels are 4 ft wide on the inside, so a faint seam shows every 4 ft or so.
  const sheets=Math.round(TAU*IN/4),sw=TAU/sheets;
  const inner=(t0,t1,y0,y1)=>{let a=t0;while(a<t1-1e-6){const i=Math.floor(a/sw+1e-6),e=Math.min(t1,(i+1)*sw),k=((i*37)%11)/11;
    const tone=.42+k*.16,wc=(t,y)=>{const c=wallC(t,y);c[2]=tone;c[0]*=1-.22*Math.exp(-Math.min(t-t0,t1-t)*IN/.45);return c;};
    const ys=[y0,...[.18,.5,1,H-1.5,H-.9,H-.45].filter(y=>y>y0+.02&&y<y1-.02),y1];
    for(let j=0;j<ys.length-1;j++)b.sheet('wallIn',IN,a,e,ys[j],ys[j+1],-1,wc,(t,y)=>[(t-i*sw)*IN*.98+i*4+.04,y*.99+((i*5)%3)*2.7],.5);
    if(e<t1-1e-6)b.sheet('seam',IN-.003,e-.006/IN*1.2,e+.006/IN*1.2,y0,y1,-1,col(SIDE,.55),undefined,1);
    a=e;}};
  const wallOut=(t,y)=>[.62+.38*Math.min(1,(H-y)/1.1),SIDE,.5,1];
  open.forEach((o,i)=>{const nx=open[(i+1)%open.length],f=.3/R,a=o.t+o.h+f,e=(i===open.length-1?TAU:0)+nx.t-nx.h-f;if(e-a<.02/R)return;
    for(const [y0,y1] of [[0,H-1.1],[H-1.1,H]])b.sheet(wallM,R,a,e,y0,y1,1,wallOut);inner(a,e,0,H);
    b.bend('base',IN-.05,IN,a,e,0,.42,col(SIDE,.9));});
  if(H>HF+.2)for(const o of open){const e=.34/R;for(const [y0,y1] of [[HF,H-1.1],[H-1.1,H]])b.sheet(wallM,R,o.t-o.h-e,o.t+o.h+e,y0,y1,1,wallOut);inner(o.t-o.h-e,o.t+o.h+e,HF,H);}
  b.bend('hoop',IN-.13,IN+.05,0,TAU,H-.3,H+.1,col(SIDE,.85));
  if(above)b.bend('cap',IN+.05,R+.02,0,TAU,H-.05,H+.1,col(SIDE,1));
  b.bend('trimOut',R-.02,R+.07,0,TAU,-.35,.05,[.9,0,.5,1]);

  for(const o of open){
    const e=.36/R,mid=R-.18,T=norm(pol(o.t+PI/2,1,0)),D=pol(o.t,1,0),Y=[0,1,0],z=R*Math.cos(o.h)-.1;
    const at=(x,y,d=0)=>[D[0]*(z+d)+T[0]*x,y,D[2]*(z+d)+T[2]*x],S=(v,k)=>v.map(x=>x*k);
    const two=(r0,r1,t0,t1,y0,y1,ao=1)=>{b.bend('trimIn',r0,mid,t0,t1,y0,y1,col(SIDE,ao));b.bend('trimOut',mid,r1,t0,t1,y0,y1,[ao,0,.5,1]);};
    two(IN-.16,R+.13,o.t-o.h-e,o.t-o.h+.03/R,0,HF);two(IN-.16,R+.13,o.t+o.h-.03/R,o.t+o.h+e,0,HF);                   // posts, floor to eave
    two(IN-.14,R+.11,o.t-o.h,o.t+o.h,o.y1,HF,.92);                                                                    // head
    if(!o.door){
      two(IN-.22,R+.18,o.t-o.h,o.t+o.h,o.y0-.17,o.y0,1);                                                              // sill
      const u=(t,y)=>[(t-o.t)*R+1,y];
      b.sheet('panelIn',IN+.04,o.t-o.h,o.t+o.h,.3,o.y0-.17,-1,(t,y)=>col(SIDE,y>o.y0-.5?.55:.9),u);b.sheet('panelOut',R-.02,o.t-o.h,o.t+o.h,0,o.y0-.17,1,(t,y)=>[y>o.y0-.5?.6:.9,0,.5,1],u);
      two(IN-.12,R+.09,o.t-o.h,o.t+o.h,0,.34,.95);
      const w=o.w/2,leaf=(y0,y1,d,st)=>{const h=(y1-y0)/2,c=(y0+y1)/2;
        for(const [m,dd,k] of [[sash+'In',d-.045,col(SIDE)],[sash,d+.045,[1,0,.5,1]]]){
          for(const q of [-1,1])b.box(m,at(q*(w-st/2),c,dd),S(T,st/2),S(Y,h),S(D,.045),k);
          for(const q of [-1,1])b.box(m,at(0,c+q*(h-st/2),dd),S(T,w-st),S(Y,st/2),S(D,.045),k);}
        b.quad('pane',[[-1,-1],[1,-1],[1,1],[-1,1]].map(([a,q])=>at(a*(w-st),c+q*(h-st),d)),D,[[0,0],[1,0],[1,1],[0,1]],[1,0,.5,1]);};
      const m=(o.y0+o.y1)/2;leaf(m-.07,o.y1,.04,.15);leaf(o.y0,m+.07,-.06,.15);
    }else{
      two(IN-.16,R+.35,o.t-o.h,o.t+o.h,-.06,.07);
      const leaf=(hx,w,dir,turn)=>{                                                                                    // hinge at hx, opening into the room
        const A=o.t+PI/2,ax=S(pol(A-dir*turn,1,0),-dir),nz=norm(cross(ax,Y)),H0=at(hx,0,-.02);
        const p=(x,y,d=0)=>[H0[0]+ax[0]*x+nz[0]*d,y,H0[2]+ax[2]*x+nz[2]*d],y0=.09,y1=o.y1-.04,st=.34,bt=.8,h=(y1-y0)/2,c=(y0+y1)/2;
        for(const f of [-1,1]){const out=!turn&&dot(nz,D)*f>0,m=out?'trimOut':'trimIn',k=out?[1,0,.55,1]:col(SIDE,1,.55),d=f*.04;
          for(const x of [st/2,w-st/2])b.box(m,p(x,c,d),S(ax,st/2),S(Y,h),S(nz,.04),k);
          b.box(m,p(w/2,y1-st/2,d),S(ax,w/2-st),S(Y,st/2),S(nz,.04),k);b.box(m,p(w/2,y0+bt/2,d),S(ax,w/2-st),S(Y,bt/2),S(nz,.04),k);
          const hw=out?'black':'blackIn',kx=w-.17;
          b.box(hw,p(kx,3.35,f*.09),S(ax,.055),S(Y,.42),S(nz,.012),col(SIDE));b.box(hw,p(kx-.16,3.2,f*.2),S(ax,.21),S(Y,.035),S(nz,.03),col(SIDE));b.box(hw,p(kx,3.2,f*.15),S(ax,.035),S(Y,.035),S(nz,.06),col(SIDE));b.box(hw,p(kx,3.85,f*.11),S(ax,.06),S(Y,.06),S(nz,.02),col(SIDE));}
        for(const y of [.9,3.4,6])b.box('blackIn',p(-.02,y,-.0),S(ax,.035),S(Y,.17),S(nz,.05),col(SIDE));
        b.quad('pane',[[st,y0+bt],[w-st,y0+bt],[w-st,y1-st],[st,y1-st]].map(([x,y])=>p(x,y)),nz,[[0,0],[1,0],[1,1],[0,1]],[1,0,.5,1]);};
      const w=o.w/2-.02,go=inside&&o.t===0;                                                                            // only the front door stands open
      if(o.kind==='f'){leaf(-w,w-.005,-1,go?1.85:0);leaf(w,w-.005,1,go?1.38:0);}else leaf(w,w*2,1,go?1.4:0);
    }
  }

  // Ceiling boards, rafters, hoops and the skylight ring.
  const eave=IN,y=r=>H+(IN-r)*PITCH,ny=1/Math.hypot(1,PITCH),white=s.style==='white',liner=s.ceiling==='liner'||white,top=y(RING),rh=s.rafter?.5:.38;
  if(!above){
    for(let i=0;i<N;i++){
      const a=i/N*TAU,e=(i+1)/N*TAU,m=(a+e)/2,n=[-Math.sin(m)*PITCH*ny,-ny,-Math.cos(m)*PITCH*ny],k=((i*29)%13)/13,seg=10;
      for(let j=0;j<seg;j++){const r0=eave-(eave-RING)*j/seg,r1=eave-(eave-RING)*(j+1)/seg;
        const q=[[a,r0],[e,r0],[e,r1],[a,r1]],sh=r=>.66+.34*Math.min(1,Math.min(eave-r,(r-RING)+.3)/1.3);
        b.quad('ceil',q.map(([t,r])=>pol(t,r,y(r))),n,q.map(([t,r])=>[(t-m)*r+i*1.37,r/Math.cos(Math.atan(PITCH))+k*6]),q.map(([t,r])=>col(CEIL,sh(r),liner?.5:.40+k*.2,0)));}
    }
    const spoke=(mat,t,r0,r1,w,h,lift,c)=>{const p0=pol(t,r0,y(r0)+lift),p1=pol(t,r1,y(r1)+lift),ax=sub(p1,p0).map(x=>x/2),side=pol(t+PI/2,w/2,0),up=norm(cross(side,ax)).map(x=>x*h/2*(cross(side,ax)[1]<0?-1:1));
      b.box(mat,p0.map((x,i)=>(x+p1[i])/2),side,up,ax,c);};
    for(let i=0;i<N;i++)spoke('rafter',i/N*TAU,eave-.02,RING-.02,s.rafter?.22:.17,rh,-rh/2/ny,col(CEIL,.86,.35+((i*17)%7)/7*.3));
    const hoop=(r,w,h,m='hoopC')=>b.bend(m,r-w/2,r+w/2,0,TAU,y(r)-rh/ny-h*.45,y(r)-rh/ny+h*.55,col(CEIL,.95));
    hoop(RING+.75,.16,.2);if(s.size>=32)hoop((IN+RING)/2+.4,.16,.2);
    const lo=top-rh-.38;
    b.bend('hoopC',RING-.16,RING+.02,0,TAU,lo,top+.12,col(CEIL,1,.5));                                                 // compression ring with its vents
    for(let i=0;i<24;i++){const t=(i+.5)/24*TAU,h=.06/RING;b.sheet('blackIn',RING-.166,t-h,t+h,lo+.34,lo+.69,-1,col(CEIL,.5),undefined,1);b.sheet('hoop',RING-.172,t-h-.012,t-h,lo+.33,lo+.70,-1,col(CEIL,1),undefined,1);}
    b.sheet('crown',RING-.05,0,TAU,top+.1,top+.95,-1,(t,yy)=>col(CROWN,.5+.35*(yy-top)));
    if(s.disk){b.annulus('disk',0,RING-.15,0,TAU,lo+.1,-1,[1,0,.5,1],.7);b.bend('hoopC',RING-.26,RING-.15,0,TAU,lo+.04,lo+.16,col(CEIL,1));}
    if(s.screen)b.annulus('mesh',0,RING-.15,0,TAU,lo+.2,-1,[1,0,.5,1],.7);
    if(s.crank){b.tube('blackIn',[RING-.4,0,0],.035,.035,lo-.5,top,col(CEIL));b.box('blackIn',[RING-.4,lo-.5,0],[.14,0,0],[0,.03,0],[0,0,.03],col(CEIL));}
    // Ceiling fan on a bar across the skylight. In the evening its lamp is the light of the room.
    const fy=top-1.45;
    if(s.fan){
      b.box('hoopC',[0,lo+.12,0],[RING-.12,0,0],[0,.1,0],[0,0,.13],col(CEIL,1));b.tube('blackIn',[0,0,0],.05,.05,fy+.3,lo+.1,col(CEIL));
      b.lathe('fan',[0,fy,0],[[0,-.26],[.24,-.24],[.36,-.1],[.40,.1],[.34,.3],[.14,.38],[0,.4]],col(CEIL,1,.6),28);b.tube('blackIn',[0,0,0],.41,.41,fy-.02,fy+.03,col(CEIL));
      for(let i=0;i<5;i++){const t=i/5*TAU+.3,D=pol(t,1,0),X=norm(pol(t+PI/2,1,0)),tilt=norm([X[0],.2,X[2]]);
        b.box('blade',[D[0]*1.52,fy,D[2]*1.52],tilt.map(x=>x*.27),[0,.02,0],D.map(x=>x*1.0),col(CEIL,.9));b.box('blackIn',[D[0]*.5,fy,D[2]*.5],tilt.map(x=>x*.09),[0,.028,0],D.map(x=>x*.2),col(CEIL,.9));}}
    if(white){ // small round lights in every third bay, or every second in the smaller rooms
      const st=N>24?3:2;for(let i=0;i<N;i+=st)for(const f of N>24?[.74,.44]:[.66]){const t=(i+.5)/N*TAU,rr=IN*f,c=pol(t,rr,y(rr)-.03),D=pol(t,1,0),X=norm([D[0],-PITCH,D[2]]),Z=pol(t+PI/2,1,0),n=norm([-D[0]*PITCH,-1,-D[2]*PITCH]);
        for(const [m,rad,d] of [['whiteIn',.27,0],['can',.19,.012]]){const P=a=>[0,1,2].map(q=>c[q]+X[q]*Math.cos(a)*rad+Z[q]*Math.sin(a)*rad+n[q]*d);for(let k=0;k<20;k++)b.tri(m,[c.map((v,q)=>v+n[q]*d),P(k/20*TAU),P((k+1)/20*TAU)],[n,n,n],[[0,0],[1,0],[0,1]],col(CEIL,1));}}}
    if(s.disco){const by=fy-(s.fan?1.5:.9);b.tube('blackIn',[0,0,0],.025,.025,by+.55,s.fan?fy-.3:lo+.1,col(CEIL));mirrorBall(b,[0,by,0],.62);}
    if(s.lamps&&!white){const ly=s.fan?fy-.42:s.disk?lo-.28:fy-.1;if(!s.fan&&!s.disk){b.box('hoopC',[0,lo+.12,0],[RING-.12,0,0],[0,.1,0],[0,0,.1],col(CEIL,1));b.tube('blackIn',[0,0,0],.02,.02,ly+.25,lo+.1,col(CEIL));}
      b.lathe('lamp',[0,ly,0],[[0,-.3],[.2,-.24],[.3,-.06],[.27,.12],[.14,.24],[0,.26]],[1,0,.5,1],20);}
  }
  for(const k of [.32,.68]){const i=Math.min(1,open.length-1),nx=open[(i+1)%open.length],g=open.length>2?(open[i].t+nx.t)/2+(k-.5)*.9:1.6+k;      // wall sockets
    if(open.some(o=>Math.abs(((g-o.t)%TAU+TAU*1.5)%TAU-PI)<o.h+.5/R))continue;
    const D=pol(g,1,0),T=norm(pol(g+PI/2,1,0));b.box('blackIn',[D[0]*(IN-.02),1.25,D[2]*(IN-.02)],T.map(x=>x*.115),[0,.19,0],D.map(x=>x*.03),col(SIDE));}
  // Floor.
  {const n=72,rr=[0,.25,.5,.75,.88,.95,1].map(x=>x*(IN+.02));for(let j=0;j<6;j++)for(let i=0;i<n;i++){const a=i/n*TAU,e=(i+1)/n*TAU,q=[[a,rr[j+1]],[e,rr[j+1]],[e,rr[j]],[a,rr[j]]],P=q.map(([t,r])=>pol(t,r,0));
    b.quad('floor',P,[0,1,0],P.map(p=>[p[0],p[2]]),q.map(([t,r])=>col(FLOOR,.62+.38*Math.min(1,(IN-r)/1.3)**.7)));}}

  let queen=false,loft=false;if(s.style==='simple')queen=furnish(b,open,R,IN);else if(s.style==='white')loft=whiteHome(b,{open,R,IN,H,N,size:s.size,y,PITCH,above});

  if(s.snow)snowOn(b,s,{R,H,furnished:s.style!=='empty',above});
  // Roof, outside: one smooth cone.
  if(!above){
    const RO=R+OVER,yo=r=>H+(R-r)*PITCH+.55,skin=metal?'steel':'membrane',NS=72,cone=(t,k=1)=>norm([Math.sin(t)*PITCH*k,k,Math.cos(t)*PITCH*k]);
    const rs=[RO,RO*.75+RING*.25,RO*.5+RING*.5,RO*.25+RING*.75,RING];
    for(let j=0;j<4;j++)for(let i=0;i<NS;i++){const a=i/NS*TAU,e=(i+1)/NS*TAU,q=[[a,rs[j]],[e,rs[j]],[e,rs[j+1]],[a,rs[j+1]]];
      b.quad(skin,q.map(([t,r])=>pol(t,r,yo(r))),q.map(([t])=>cone(t)),q.map(([t,r])=>[t*R*.8,r*1.12]),[1,0,.5,1]);}
    for(let i=0;i<NS;i++){const a=i/NS*TAU,e=(i+1)/NS*TAU,q=[[a,RO-.05],[e,RO-.05],[e,R],[a,R]];
      b.quad('soffit',q.map(([t,r])=>pol(t,r,s.soffit?yo(RO)-.52:yo(r)-.3)),s.soffit?[0,-1,0]:q.map(([t])=>cone(t,-1)),q.map(([t,r])=>[t*R,r]),[.6,0,.5,1]);}
    for(let i=0;i<N;i++){const a=(i+.5)/N*TAU;
      if(metal){const p0=pol(a,RO,yo(RO)+.05),p1=pol(a,RING,yo(RING)+.05),ax=sub(p1,p0).map(x=>x/2);b.box('zinc',p0.map((x,j)=>(x+p1[j])/2),pol(a+PI/2,.045,0),[0,.075,0],ax,[1,0,.6,1]);
        b.box('dark',pol(a,RO+.02,yo(RO)-.02),pol(a+PI/2,.05,0),[0,.05,0],pol(a,.02,0),[1,0,.5,1]);}
      else{const w=.045,P=[[RO,-w],[RO,w],[RING,w],[RING,-w]].map(([r,x])=>{const p=pol(a,r,yo(r)+.012),q=pol(a+PI/2,x,0);return[p[0]+q[0],p[1],p[2]+q[2]];});b.quad(skin,P,cone(a),[[0,0],[1,0],[1,1],[0,1]],[1,0,.36,1]);}}
    if(metal)b.bend('zinc',RO-.04,RO+.02,0,TAU,yo(RO)-.34,yo(RO)-.005,[1,0,.45,1]);
    else b.bend('membrane',RO-.05,RO+.005,0,TAU,yo(RO)-.5,yo(RO)+.002,[.95,0,.3,1]);
    if(s.soffit)b.bend(metal?'zinc':'trimOut',RO-.07,RO-.02,0,TAU,yo(RO)-(metal?.5:.66),yo(RO)-.3,[.9,0,.5,1]);
    const yt=yo(RING),rim=metal?.24:.1;
    b.bend('dark',RING-.06,RING+.10,0,TAU,yt-.1,yt+rim,[1,0,.5,1]);if(metal)b.bend('zinc',RING-.06,RING+.17,0,TAU,yt+rim,yt+rim+.07,[1,0,.5,1]);
    const n=48,k=12,rr=RING+.08,hh=.7,y0=yt+rim+(metal?.07:0),lift=s.crank?.3:0,P=(a,f)=>{const p=[Math.sin(a)*Math.sin(f)*rr,Math.cos(f)*hh,Math.cos(a)*Math.sin(f)*rr];if(lift){const c=Math.cos(lift),q=Math.sin(lift),z=p[2]+rr;return[p[0],y0+p[1]*c+z*q,z*c-p[1]*q-rr];}return[p[0],y0+p[1],p[2]];};
    for(let i=0;i<n;i++)for(let j=0;j<k;j++){const a=i/n*TAU,e=(i+1)/n*TAU,f=j/k*PI/2,g=(j+1)/k*PI/2,q=[[a,g],[e,g],[e,f],[a,f]];
      b.quad('dome',q.map(x=>P(...x)),q.map(([t,h])=>norm([Math.sin(t)*Math.sin(h)/rr,Math.cos(h)/hh,Math.cos(t)*Math.sin(h)/rr])),q,[1,0,.5,1]);}
    for(let i=0;i<n;i++){const a=i/n*TAU,e=(i+1)/n*TAU,q=[P(a,PI/2),P(e,PI/2),P(e,1.47),P(a,1.47)].map((p,j)=>j<2?p:[p[0]*1.004,p[1],p[2]*1.004]);b.quad('dark',q,[Math.sin(a),0,Math.cos(a)],[[0,0],[1,0],[1,1],[0,1]],[1,0,.5,1]);}
  }

  // Round platform on posts. Deck and steps come with the furniture switch, since the kit has none of them.
  b.bend('deck',R-.3,R-.04,0,TAU,-1,-.3,[.7,0,.35,1]);
  {const n=Math.round(R*1.1);for(let i=0;i<n;i++)b.box('deck',pol((i+.5)/n*TAU,R-.35,-1.4),[.18,0,0],[0,.55,0],[0,0,.18],[.7,0,.3,1]);}
  const deck=s.style!=='empty',D=deck?R+3:R;
  if(deck){
    for(let x=-D;x<D;x+=.5){const z=Math.sqrt(Math.max(0,(D-.25)**2-(x+.25)**2)),q=Math.sqrt(Math.max(0,(R-.2)**2-(x+.25)**2)),k=(Math.abs(Math.round(x*2))*13%7)/7;
      const run=(z0,z1)=>{if(z1-z0>.05)b.box('deck',[x+.25,-.42,(z0+z1)/2],[.235,0,0],[0,.06,0],[0,0,(z1-z0)/2],(k=>[1,0,.35+k*.3,1])(k));};
      if(q>.1){run(q,z);run(-z,-q);}else run(-z,z);}
    b.bend('deck',D-.52,D+.04,0,TAU,-.98,-.34,[.9,0,.4,1]);
    for(let i=0;i<16;i++){const t=(i+.5)/16*TAU;b.box('deck',pol(t,D-.5,-1.4),[.18,0,0],[0,.6,0],[0,0,.18],[.7,0,.3,1]);}
    for(let i=0;i<2;i++)b.box('deck',[0,-.86-i*.48,D+.45+i*.95],[3,0,0],[0,.07,0],[0,0,.5],[1,0,.5,1]);
    for(const q of [-2.8,2.8])b.box('deck',[q,-1.35,D+.9],[.08,0,0],[0,.45,0],[0,0,1],[.8,0,.4,1]);
  }
  if(deck||!inside)for(const o of open){                             // light from each opening on the boards outside
    const w=o.w/2-.2,T=pol(o.t+PI/2,1,0),A=pol(o.t,1,0),q=(x,d)=>[A[0]*d+T[0]*x,-.33,A[2]*d+T[2]*x],L=deck?2.95:0;if(L)b.quad('glow',[q(-w*1.05,R+.1),q(w*1.05,R+.1),q(w*1.5,R+L),q(-w*1.5,R+L)],[0,1,0],[[-1,0],[1,0],[1,.62],[-1,.62]],[1,0,.5,1]);}
  if(!above)outside(b,D,deck,s.snow);
  return{batch:b,open,R,IN,N,top,H,queen,loft,D};
}
const seeded=k=>{let v=k;return()=>(v=(v*16807)%2147483647)/2147483647;};
const lawn={},SMALL=Math.min(screen.width,screen.height)<700||(navigator.deviceMemory||8)<4;
function outside(b,D,steps,snow){                                  // stones, and real blades of grass close to the house
  const up=[0,1,0],rs=seeded(4242);
  for(const [x,z,q,sd] of BOULDERS){const r=seeded(sd*977+13),a=[...Array(9)].map(()=>[r()*2-1,r()*2-1,r()*2-1,r()*6.28,2+r()*4]),X=22,Y=13;
    const P=(i,j)=>{const t=i/X*TAU,f=j/Y*PI,d=[Math.sin(f)*Math.sin(t),Math.cos(f),Math.sin(f)*Math.cos(t)];let k=1;a.forEach(([u,v,w,h,n],m)=>{const c=d[0]*u+d[1]*v+d[2]*w;if(m<5)k-=Math.max(0,c-.42)*.75;else k+=.045*Math.sin(c*n*2.2+h);});return[x+d[0]*q*k,GROUND+q*.10+d[1]*q*.64*k,z+d[2]*q*.84*k];};
    for(let i=0;i<X;i++)for(let j=0;j<Y;j++){const g=[P(i,j),P(i+1,j),P(i+1,j+1),P(i,j+1)],e=cross(sub(g[2],g[0]),sub(g[3],g[1]));if(dot(e,e)<1e-9)continue;let n=norm(e);const c=[x,GROUND,z];if(dot(n,sub(g[0],c))<0)n=n.map(v=>-v);
      const lowY=(g[0][1]+g[2][1])/2-GROUND,ao=.45+.55*Math.min(1,Math.max(0,lowY)/(q*.4));b.quad('rock',g,n,g.map(p=>[p[0]+p[1]*.7,p[2]-p[1]*.6]),[ao,0,.3+((i*7+j*3)%5)*.09,1]);
      if(snow&&n[1]>.42)b.quad('snow',g.map(p=>[p[0],p[1]+.10+q*.03*n[1],p[2]]),norm([n[0],n[1]*2.2,n[2]]),[[0,0],[1,0],[1,1],[0,1]],[1,0,.5,1]);}}
  const key=D+(snow?'s':''),N=snow?90:SMALL?4200:8200;if(lawn.key===key){for(const [m,g] of lawn.by)b.by.set(m,g);return;}      // the same blades again, unless the deck or the season changed
  for(let i=0;i<N;i++){const t=rs()*TAU,r=D+.6+(snow?46:78)*rs()**.95,x=Math.sin(t)*r,z=Math.cos(t)*r,pz=(z-14)/60,pc=2+26*Math.max(0,pz)**2;if(z>D-2&&Math.abs(x-pc)<4.4)continue;
    const g=(.55+rs()*.6)*(rs()<.16?1.7:1),tone=.2+rs()*.6,m=rs()<.30&&!snow?'blade2':'blade1',y=hill(r,t);
    for(let j=0;j<7;j++){const a=rs()*TAU,d=rs()*.55,h=(.3+rs()*.6)*g*(snow?1.4:1),p=[x+Math.sin(a)*d,y-.03,z+Math.cos(a)*d],q=[Math.sin(a*3+j)*.03,0,Math.cos(a*3+j)*.03],lean=[(rs()-.5)*.6*h,h,(rs()-.5)*.6*h];
      b.tri(m,[[p[0]-q[0],p[1],p[2]-q[2]],[p[0]+q[0],p[1],p[2]+q[2]],[p[0]+lean[0],p[1]+h,p[2]+lean[2]]],[up,up,up],[[0,0],[1,0],[.5,1]],[[.5,0,tone,1],[.5,0,tone,1],[1,0,tone+.15,1]]);}}
  lawn.key=key;lawn.by=['blade1','blade2'].filter(m=>b.by.has(m)).map(m=>[m,b.by.get(m)]);
}
// Snow: a soft quilt on the roof that stops short of the edge and the dome, so the roof colour still shows, and a rim along the deck.
function snowOn(b,s,{R,H,furnished,above}){
  const RO=R+OVER,yo=r=>H+(R-r)*PITCH+.55,rs=seeded(99),wv=[...Array(6)].map((_,i)=>[2+i*2+Math.floor(rs()*2),rs()*6.28,.42/(i+1)]),wob=t=>wv.reduce((a,[n,h,k])=>a+k*Math.sin(n*t+h),0),c=[1,0,.5,1],n=120;
  if(!above){
    const e0=t=>RO-1.15-.75*wob(t),e1=t=>RING+.95+.30*wob(t+2),K=9,P=(t,j)=>{const f=j/K,r=e0(t)+(e1(t)-e0(t))*f,h=.42*Math.min(1,Math.sin(Math.min(1,Math.max(.0,f*6))*PI/2))*Math.min(1,Math.sin(Math.min(1,(1-f)*9)*PI/2))*(1+.18*Math.sin(5*t+f*9));return pol(t,r,yo(r)+.02+h);};
    const Nm=(t,j)=>{const a=P(t-.02,j),q=P(t+.02,j),d=P(t,Math.max(0,j-.12)),u=P(t,Math.min(K,j+.12));let v=norm(cross(sub(q,a),sub(u,d)));return v[1]<0?v.map(x=>-x):v;};
    for(let i=0;i<n;i++)for(let j=0;j<K*2;j++){const a=i/n*TAU,e=(i+1)/n*TAU,q=[[a,j/2],[e,j/2],[e,j/2+.5],[a,j/2+.5]];b.quad('snow',q.map(x=>P(...x)),q.map(x=>Nm(...x)),q,c);}
  }
  if(furnished){const D=R+3,P=(t,j)=>{const w=.75+.5*wob(t*1.0+1),f=j/6,r=D+.05-w*f;return pol(t,r,-.36+.27*Math.sin(f*PI)**.6);};
    for(let i=0;i<n;i++){const a=i/n*TAU,e=(i+1)/n*TAU,m=((a+PI)%TAU)-PI;if(Math.abs(m)*D<3.4)continue;for(let j=0;j<6;j++){const g=[P(a,j),P(e,j),P(e,j+1),P(a,j+1)];let v=norm(cross(sub(g[2],g[0]),sub(g[3],g[1])));if(v[1]<0)v=v.map(x=>-x);b.quad('snow',g,v,[[0,0],[1,0],[1,1],[0,1]],c);}}}
}
function mirrorBall(b,c,r){const Y=16;for(let j=0;j<Y;j++){const f0=j/Y*PI,f1=(j+1)/Y*PI,X=Math.max(5,Math.round(30*Math.sin((f0+f1)/2)));for(let i=0;i<X;i++){const g=.012,q=[[i+g,f0+.012],[i+1-g*3,f0+.012],[i+1-g*3,f1-.012],[i+g,f1-.012]].map(([a,f])=>[Math.sin(f)*Math.sin(a/X*TAU),Math.cos(f),Math.sin(f)*Math.cos(a/X*TAU)]);
  const n=norm(q[0].map((v,k)=>v+q[1][k]+q[2][k]+q[3][k]));b.quad('mirror',q.map(p=>p.map((v,k)=>c[k]+v*r)),n,[[0,0],[1,0],[1,1],[0,1]],[1,SIDE,((i*7+j*5)%9)/9,1]);}}
  b.lathe('blackIn',c,[[0,-r*.97],[r*.7,-r*.68],[r*.965,0],[r*.7,r*.68],[0,r*.97]],col(CEIL),24);}

/* ---------- a few simple pieces for scale ---------- */
const F1=(tone=.5,ao=1)=>[ao,FLOOR,tone,.75];
function furnish(b,open,R,IN){
  const rs=(s=>()=>(s=(s*16807)%2147483647)/2147483647)(77),Y=[0,1,0];let queen=false;
  // Each piece takes the free stretch of wall nearest to where it belongs: never a doorway, a window only if it must.
  const taken=[],turn=(a,c)=>Math.abs(((a-c)%TAU+TAU*1.5)%TAU-PI);
  const place=(want,half)=>{let best=null,cost=1e9;for(let i=0;i<120;i++){const t=want+(i%2?1:-1)*Math.ceil(i/2)/120*TAU,h=half/IN;let c=turn(t,want);
      if(open.some(o=>o.door&&turn(t,o.t)<o.h+h+(o.t?.5:1.1)/IN)||taken.some(([q,g])=>turn(t,q)<g+h))continue;
      const over=open.some(o=>!o.door&&turn(t,o.t)<o.h+h+.3/IN);if(over)c+=1.1;if(c<cost){cost=c;best={t,free:!over};}}
    if(best)taken.push([best.t,half/IN]);return best;};
  const blob=(x,z,X,hx,hz,soft,k)=>{const Z=[-X[2],0,X[0]],P=[[-1,-1],[1,-1],[1,1],[-1,1]].map(([a,c])=>[a*(hx+soft),c*(hz+soft)]);
    b.quad('blob',P.map(([u,v])=>[x+X[0]*u+Z[0]*v,.022,z+X[2]*u+Z[2]*v]),Y,P,[hx/5,hz/5,soft,k]);};
  const k=Math.min(1,.55+IN/26);
  // Rug.
  const rx=2.5*k*1.05,rz=4*k*1.05,ra=.32,RX=[Math.cos(ra),0,-Math.sin(ra)],RZ=[Math.sin(ra),0,Math.cos(ra)],rc=[-IN*.06,0,-IN*.02];
  {const P=[[-1,1],[1,1],[1,-1],[-1,-1]];b.quad('rug',P.map(([u,v])=>rc.map((c,i)=>c+RX[i]*u*rx+RZ[i]*v*rz+(i===1?.035:0))),Y,P.map(([u,v])=>[(u+1)/2,(v+1)/2]),F1(.5,.97));blob(rc[0],rc[2],RX,rx,rz,.12,.35);}
  // Bed against the wall on the right-hand side.
  {const s=place(PI*.62,2.75);if(s){const D=pol(s.t,1,0),X=pol(s.t+PI/2,1,0),B=D.map(x=>-x),L=3.33,w=IN<7?2.2:2.5,at=(x,y,d)=>[D[0]*(IN-.35-d)+X[0]*x,y,D[2]*(IN-.35-d)+X[2]*x];queen=w===2.5;
    b.soft('oak',at(0,1.55,.12),X,Y,B,[w+.12,1.15,.09],.06,F1(.5));b.soft('oak',at(0,.72,L+.15),X,Y,B,[w+.1,.2,L],.05,F1(.45,.85));
    for(const x of [-1,1])for(const d of [.5,2*L-.3])b.box('oak',at(x*(w-.2),.27,d),X.map(v=>v*.11),[0,.27,0],B.map(v=>v*.11),F1(.4,.7));
    b.soft('linen',at(0,1.25,L+.18),X,Y,B,[w,.36,L-.04],.2,F1(.5));
    b.soft('cover',at(0,1.33,L+1.05),X,Y,B,[w+.07,.42,L-.82],.24,F1(.5),5);b.soft('linen',at(0,1.42,2.05),X,Y,B,[w+.08,.37,.34],.2,F1(.56));
    for(const x of [-1,1]){const T=norm([B[0],1.5,B[2]]),N=norm(cross(X,T));b.soft('linen',at(x*w*.48,2.02,.72),X,T,N,[w*.42,.62,.25],.24,F1(.6),6);}
    {const T=norm([B[0]*1.1,1.2,B[2]*1.1]),N=norm(cross(X,T));b.soft('clay',at(.1,1.95,1.25),X,T,N,[.75,.5,.2],.19,F1(.5),6);}
    blob(at(0,0,L)[0],at(0,0,L)[2],X,w,L,.7,.78);
    if(s.free){const f=pol(s.t,IN-.06,5.5),q=X.map(x=>x*1.05);b.box('oak',f,q,[0,.75,0],D.map(x=>x*.05),F1(.4));                       // picture
    const g=pol(s.t,IN-.12,5.5);b.box('linen',g,X.map(x=>x*.95),[0,.65,0],D.map(x=>x*.01),F1(.55));
    for(const [x,y,w2,h,m] of [[-.2,-.2,.5,.3,'clay'],[.25,.12,.42,.36,'cover'],[-.3,.28,.18,.18,'ochre']])b.box(m,[g[0]-D[0]*.012+X[0]*x,g[1]+y,g[2]-D[2]*.012+X[2]*x],X.map(v=>v*w2*.6),[0,h*.6,0],D.map(v=>v*.006),F1(.5));}}}
  // Round table with two chairs across the room.
  {const s=place(PI*1.33,1.9);if(s){const c=pol(s.t,IN-Math.min(3.1,IN*.33),0);b.lathe('walnut',c,[[0,2.44],[1.55,2.44],[1.62,2.47],[1.62,2.53],[1.55,2.57],[0,2.57]],F1(.5),40);
    b.lathe('walnut',c,[[.95,0],[.95,.07],[.3,.2],[.17,.6],[.17,1.9],[.45,2.44]],F1(.4,.8),28);blob(c[0],c[2],[1,0,0],1.2,1.2,.6,.6);
    for(const a of [-1.25,1.25]){const o=pol(s.t+a,1,0),p=[c[0]+o[0]*2.0,0,c[2]+o[2]*2.0],B=o,X=[o[2],0,-o[0]],at=(x,y,d)=>[p[0]+X[0]*x+B[0]*d,y,p[2]+X[2]*x+B[2]*d];
      b.soft('oak',at(0,1.42,0),X,Y,B,[.78,.06,.75],.05,F1(.55));b.soft('linen',at(0,1.54,0),X,Y,B,[.72,.1,.69],.09,F1(.52),4);
      for(const x of [-.66,.66])for(const d of [-.62,.62]){const y=d>0?2.75:1.4,l=y/2;b.box('oak',at(x*(1+.0),l,d+(d>0?(l-1.4)*.06:0)),X.map(v=>v*.06),[B[0]*.12*(d>0),l,B[2]*.12*(d>0)],B.map(v=>v*.06),F1(.5,.9));}
      b.soft('oak',at(0,2.55,.74),X,Y,B,[.72,.24,.05],.045,F1(.55));blob(p[0],p[2],X,.6,.6,.4,.55);}
    b.lathe('white1',[c[0],2.57,c[2]],[[.0,0],[.2,.0],[.3,.18],[.25,.42],[.13,.6],[.16,.72]],F1(.6),20);
    for(let i=0;i<9;i++){const a=rs()*TAU,h=.8+rs()*.6,e=.25+rs()*.35;leaf(b,[c[0],3.2,c[2]],a,h,e,.10,rs);}}}
  // Plant in a pot near the door side.
  {const s=place(PI*1.72,.95);if(s){const p=pol(s.t,IN-1.25,0);b.lathe('clay',p,[[.5,0],[.72,.05],[.82,1.2],[.86,1.25],[.78,1.25],[.74,1.1],[0,1.1]],F1(.5),28);blob(p[0],p[2],[1,0,0],.65,.65,.45,.7);
    for(let i=0;i<5;i++){const a=i*1.26+.3,h=2.2+rs()*1.4,x=Math.sin(a)*.5,z=Math.cos(a)*.5;const q=[p[0]+x*.3,1.1,p[2]+z*.3],T=[p[0]+x,1.1+h,p[2]+z],ax=sub(T,q).map(v=>v/2);b.box('stem',q.map((v,j)=>(v+T[j])/2),[.028,0,0],ax,[0,0,.028],F1(.5));
      for(let j=0;j<8;j++){const f=.35+j/8*.7;leaf(b,q.map((v,o)=>v+(T[o]-v)*Math.min(1,f)),a+j*2.4+rs(),.25+rs()*.25,.7+rs()*.35,.24,rs);}}}}
  return queen;
}
function leaf(b,o,a,up,len,w,rs){                                                    // one bent leaf
  const D=[Math.sin(a),0,Math.cos(a)],S=[Math.cos(a),0,-Math.sin(a)],n=5,c=F1(.35+rs()*.5),P=(i,s)=>{const t=i/n,g=Math.sin(Math.min(1,t*1.02)*PI)**.7*w;return[o[0]+D[0]*len*t+S[0]*g*s,o[1]+up*t*1.4-up*1.15*t*t+Math.abs(s)*g*.25,o[2]+D[2]*len*t+S[2]*g*s];};
  for(let i=0;i<n;i++)for(const s of [-1,0]){const q=[P(i,s),P(i,s+1),P(i+1,s+1),P(i+1,s)],N=norm(cross(sub(q[1],q[0]),sub(q[3],q[0]))),u=N[1]<0?N.map(x=>-x):N;b.quad('leaf',q,u,[[0,0],[1,0],[1,1],[0,1]],c);}
}

/* ---------- the white interior: an idea, none of it from the kit ----------
 White paint, pine floor, a curved kitchen, a grey sofa, shell chairs. The 32 ft house also has room for a loft and a spiral stair. */
function rod(b,m,p,q,r0,r1,C,seg=10,caps=true){                    // round bar between two points
  const ax=norm(sub(q,p)),u=norm(cross(ax,Math.abs(ax[1])>.9?[1,0,0]:[0,1,0])),v=cross(ax,u),L=Math.hypot(...sub(q,p)),at=(a,o,r)=>o.map((x,i)=>x+(u[i]*Math.cos(a)+v[i]*Math.sin(a))*r),nn=a=>u.map((x,i)=>x*Math.cos(a)+v[i]*Math.sin(a));
  for(let i=0;i<seg;i++){const a=i/seg*TAU,e=(i+1)/seg*TAU;b.quad(m,[at(a,p,r0),at(e,p,r0),at(e,q,r1),at(a,q,r1)],[nn(a),nn(e),nn(e),nn(a)],[[a*r0,0],[e*r0,0],[e*r0,L],[a*r0,L]],C);
    if(caps)for(const [o,r,k] of [[p,r0,-1],[q,r1,1]])if(r>.03)b.tri(m,[o,at(a,o,r),at(e,o,r)],[0,1,2].map(()=>ax.map(x=>x*k)),[[0,0],[1,0],[0,1]],C);}
}
function placer(open,IN){const taken=[],turn=(a,c)=>Math.abs(((a-c)%TAU+TAU*1.5)%TAU-PI);
  return{taken,turn,place(want,half,win=1.1,gap=.5){let best=null,cost=1e9;for(let i=0;i<140;i++){const t=want+(i%2?1:-1)*Math.ceil(i/2)/140*TAU,h=half/IN;let c=turn(t,want);
      if(open.some(o=>o.door&&turn(t,o.t)<o.h+h+(o.t?gap:1.1)/IN)||taken.some(([q,g])=>turn(t,q)<g+h))continue;
      const over=open.filter(o=>!o.door&&turn(t,o.t)<o.h+h+.2/IN).length;c+=over*win;if(c<cost){cost=c;best={t,free:!over};}}
    if(best)taken.push([best.t,half/IN]);return best;}};}
const shade2=(b,x,z,X,hx,hz,soft,k)=>{const Z=[-X[2],0,X[0]],P=[[-1,-1],[1,-1],[1,1],[-1,1]].map(([a,c])=>[a*(hx+soft),c*(hz+soft)]);b.quad('blob',P.map(([u,v])=>[x+X[0]*u+Z[0]*v,.024,z+X[2]*u+Z[2]*v]),[0,1,0],P,[hx/5,hz/5,soft,k]);};
function kitchen(b,open,IN,turn,t,half,tall){
  const S=(ao=1,tone=.5)=>col(SIDE,ao,tone),r1=IN-.02,rf=IN-2.02,u=1.92,n=Math.max(3,Math.round(half*2/u)),w=half*2/n/IN,a0=t-half/IN,g=.018/IN,win=(a,e)=>open.some(o=>turn((a+e)/2,o.t)<o.h+(e-a)/2+.3/IN);
  // From left to right as you look at the wall, which is the way angles fall: unit 0 is the fridge if there is room for one.
  const stove=Math.floor(n*.5),sink=stove>=2?stove-2>=1?stove-2:0:n-1;
  b.bend('cab',rf+.22,r1,a0,a0+w*n,0,.36,S(.45));b.bend('cab',rf+.02,r1,a0,a0+w*n,.34,2.9,S(.92));
  b.bend('granite',rf-.08,r1,a0-.01/IN,a0+w*n+.01/IN,2.9,3.03,S(1),.3);b.bend('granite',r1-.06,r1,a0,a0+w*n,3.03,3.36,S(1),.3);
  const door=(a,e,y0,y1,r,knob)=>{b.bend('cab',r-.05,r+.03,a+g,e-g,y0,y1,S(1));const k=.17/IN;for(const [p,q,yy,zz] of [[a+g,a+g+k,y0,y1],[e-g-k,e-g,y0,y1],[a+g+k,e-g-k,y0,y0+.18],[a+g+k,e-g-k,y1-.18,y1]])b.bend('cab',r-.085,r-.045,p,q,yy,zz,S(1.0,.55));
    if(knob!==undefined){const ka=knob>0?e-g-.09/IN:a+g+.09/IN,ky=y0>3?y0+.18:y1-.2,c=pol(ka,r-.12,ky);b.box('steelIn',c,pol(ka+PI/2,.03,0),[0,.03,0],pol(ka,.04,0),S(1));}};
  for(let i=0;i<n;i++){const a=a0+i*w,e=a+w,m=(a+e)/2,T=pol(m+PI/2,1,0),D=pol(m,1,0),at=(x,yy,r)=>[D[0]*r+T[0]*x,yy,D[2]*r+T[2]*x];
    if(i===stove){
      b.bend('steelIn',rf-.10,rf+.05,a+g,e-g,.36,2.86,S(1));b.bend('blackIn',rf-.112,rf-.09,a+w*.14,e-w*.14,1.05,2.15,S(1));b.bend('steelIn',rf-.22,rf-.17,a+w*.1,e-w*.1,2.32,2.39,S(1));b.bend('blackIn',rf-.06,r1-.12,a+g*2,e-g*2,3.03,3.06,S(1));
      for(let k=0;k<5;k++){const q=a+w*(.14+k*.18),c=pol(q,rf-.1,2.62);rod(b,'steelIn',c,pol(q,rf-.18,2.62),.055,.05,S(1),10);}
      for(const [x,d] of [[-.42,.55],[.42,.55],[-.42,1.3],[.42,1.3]])b.lathe('blackIn',at(x,3.05,rf+d),[[.30,0],[.30,.05],[.24,.05],[.24,0]],S(.8),18);
      if(!win(a,e)){b.bend('steelIn',r1-1.5,r1,a+g,e-g,5.35,5.5,S(1));const q=(r,x,yy)=>at(x,yy,r),W=u*.47;                                            // hood
        const B=[q(r1-1.48,-W,5.5),q(r1-1.48,W,5.5),q(r1,W,5.5),q(r1,-W,5.5)],U=[q(r1-.95,-.45,6.35),q(r1-.95,.45,6.35),q(r1,.45,6.35),q(r1,-.45,6.35)];
        for(let k=0;k<4;k++){const j=(k+1)%4,f=[B[k],B[j],U[j],U[k]],nn=norm(cross(sub(f[1],f[0]),sub(f[3],f[0]))),o=dot(nn,sub(f[0],at(0,5.8,r1-.7)))<0?nn.map(x=>-x):nn;b.quad('steelIn',f,o,[[0,0],[1,0],[1,1],[0,1]],S(1));}
        b.box('steelIn',at(0,6.95,r1-.48),T.map(x=>x*.45),[0,.62,0],D.map(x=>x*.46),S(1));}
      continue;}
    if(i===stove-1&&n>3){b.bend('steelIn',rf-.07,rf+.03,a+g,e-g,.38,2.86,S(1));b.bend('blackIn',rf-.078,rf-.06,a+g,e-g,2.62,2.86,S(1));b.bend('steelIn',rf-.17,rf-.13,a+w*.1,e-w*.1,2.42,2.48,S(1));}   // dishwasher
    else if(i%2===0&&i!==sink){for(const [y0,y1] of [[.38,1.2],[1.24,2.05],[2.09,2.86]]){door(a,e,y0,y1,rf);const c=pol(m,rf-.13,(y0+y1)/2);b.box('steelIn',c,T.map(x=>x*.25),[0,.025,0],D.map(x=>x*.03),S(1));}}
    else{door(a,m,.38,2.86,rf,1);door(m,e,.38,2.86,rf,-1);}
    if(i===sink){b.bend('steelIn',rf+.45,rf+1.45,a+w*.12,e-w*.12,3.02,3.045,S(.55));const c=at(0,3.03,rf+1.62);rod(b,'steelIn',c,[c[0],4.0,c[2]],.045,.04,S(1));let p=[c[0],4.0,c[2]];for(let k=1;k<=7;k++){const f=k/7*PI,q=at(0,4.0+Math.sin(f)*.32,rf+1.62-.32*(1-Math.cos(f)));rod(b,'steelIn',p,q,.04,.04,S(1),8,false);p=q;}}
    if(tall&&!win(a,e)){b.bend('cab',r1-1.05,r1,a,e,4.55,7.25,S(.95));door(a,m,4.58,7.22,r1-1.05,1);door(m,e,4.58,7.22,r1-1.05,-1);}
  }
  // A few things on the counter and on top of the cupboards.
  const at2=(f,r,yy)=>pol(a0+w*n*f,r,yy);b.lathe('glassG',at2(.06,r1-.5,tall?7.25:3.03),[[0,0],[.16,0],[.24,.25],[.26,.6],[.16,.85],[.13,.95]],S(1),20);if(tall)b.lathe('glassG',at2(.11,r1-.45,7.25),[[0,0],[.12,0],[.15,.3],[.11,.6],[.10,.72]],S(1),18);
  b.lathe('white1',at2(.93,r1-.6,3.03),[[0,0],[.2,0],[.34,.12],[.42,.3],[.40,.3],[.3,.12],[0,.05]],S(1),22);for(let k=0;k<5;k++){const c=at2(.93,r1-.6,3.3);b.soft(k%2?'ochre':'clay',[c[0]+Math.sin(k*1.3)*.17,c[1]+(k===4?.12:0),c[2]+Math.cos(k*1.3)*.17],[1,0,0],[0,1,0],[0,0,1],[.11,.11,.11],.108,S(1),4);}
  for(let k=0;k<3;k++)rod(b,k===1?'glassG':'blackIn',at2(.18+k*.018,r1-.35,3.03),at2(.18+k*.018,r1-.35,3.75-k*.1),.10,.09,S(1),14);
  const e=t+half/IN,s=t-half/IN,p=[pol(t,rf,0)];shade2(b,p[0][0],p[0][2],pol(t+PI/2,1,0),half*.96,.25,.5,.5);return{a0:s,a1:e};
}
function sofa(b,c,face,len,chaise,k=1){                            // c: middle of the long part, face: the way you look when you sit
  const D=pol(face,1,0),X=pol(face+PI/2,1,0),Y=[0,1,0],at=(x,y,d)=>[c[0]+X[0]*x+D[0]*d,y,c[2]+X[2]*x+D[2]*d],F=F1(.5),h=len/2,sit=(x,d,w,l,nX=X,nD=D)=>b.soft('sofa',at(x,1.28,d),nX,Y,nD,[w,.30,l],.15,F,5,.5);
  b.soft('sofa',at(0,.68,0),X,Y,D,[h,.42,1.55],.07,F1(.42,.9),3,.5);                                                                           // base
  b.soft('sofa',at(0,1.55,-1.32),X,Y,D,[h,1.18,.30],.16,F,4,.5);for(const q of chaise?[-1]:[-1,1])b.soft('sofa',at(q*(h-.32),1.15,0),X,Y,D,[.32,.92,1.55],.16,F,4,.5);
  const n=Math.max(2,Math.round((len-.7)/2.6)),x0=-h+.64,x1=chaise?h-3.1:h-.64,w=(x1-x0)/n;for(let i=0;i<n;i++){const x=x0+w*(i+.5);sit(x,.28,w/2-.02,1.24);const T=norm([D[0]*-.22,1,D[2]*-.22]);b.soft('sofa',at(x,2.16,-.78),X,T,norm(cross(X,T)),[w/2-.05,.62,.30],.26,F1(.55),5,.5);}
  if(chaise){                                                      // the short side of the L runs away from the back, on the right-hand end
    const L=chaise/2;b.soft('sofa',at(h-1.55,.68,L-1.55),X,Y,D,[1.55,.42,L],.07,F1(.42,.9),3,.5);b.soft('sofa',at(h-.28,1.55,L-1.55),X,Y,D,[.30,1.18,L],.16,F,4,.5);
    const m=Math.max(2,Math.round((chaise-.6)/2.6)),d=(chaise-.4)/m;for(let i=0;i<m;i++){const z=-1.05+d*(i+.5);b.soft('sofa',at(h-1.85,1.28,z),X,Y,D,[1.24,.30,d/2-.02],.15,F,5,.5);if(i||m<3){const T=norm([X[0]*.22,1,X[2]*.22]);b.soft('sofa',at(h-.86,2.16,z+.1),D,T,norm(cross(D,T)),[d/2-.08,.62,.30],.26,F1(.55),5,.5);}}}
  for(const [x,d,a] of [[-h+1.15,-.35,.35],[chaise?h-1.5:h-1.2,-.30,-.4]]){const T=norm([D[0]*-.42,1,D[2]*-.42]),q=pol(face+PI/2+a,1,0);b.soft('white2',at(x,2.12,d),q,T,norm(cross(q,T)),[.72,.66,.24],.22,F1(.6),6,.5);}
  shade2(b,at(0,0,0)[0],at(0,0,0)[2],X,h,1.55,.5,.72);if(chaise){const q=at(h-1.55,0,chaise/2-1.4);shade2(b,q[0],q[2],X,1.55,chaise/2,.5,.6);}
}
function shellChair(b,c,face){
  const D=pol(face,1,0),X=pol(face+PI/2,1,0),at=(x,y,d)=>[c[0]+X[0]*x+D[0]*d,y,c[2]+X[2]*x+D[2]*d],U=8,V=12,F=F1(.6);
  const pt=(u,v)=>{const a=v<.5?v/.5:1,k=v<.5?0:(v-.5)/.5,w=.76*(1-.10*(1-a)**2)*(1-.16*k*k),d=.72-1.15*a-(.02+.42*k)*k*.55-.10*Math.sin(Math.min(1,Math.max(0,(v-.35)/.3))*PI/2),y=1.44+.05*(1-a)**3*-1+1.22*Math.max(0,k)**.9+.12*Math.sin(Math.max(0,Math.min(1,(v-.32)/.36))*PI/2)*(k<=0?1:1);const lift=.40*u**4*(1-.55*k)+.03*u*u;return at(u*w,y+lift*(1-k*.8),d+u**4*.26*k+u*u*.10*k);};
  const nm=(u,v)=>{const e=.04,a=sub(pt(Math.min(1,u+e),v),pt(Math.max(-1,u-e),v)),q=sub(pt(u,Math.min(1,v+e)),pt(u,Math.max(0,v-e)));return norm(cross(q,a));};
  for(let i=0;i<U;i++)for(let j=0;j<V;j++){const q=[[i,j],[i+1,j],[i+1,j+1],[i,j+1]].map(([a,e])=>[a/U*2-1,e/V]),P=q.map(x=>pt(...x));b.quad('white1',P,q.map(x=>nm(...x)),q,F);}
  for(const x of [-1,1])for(const d of [-1,1])rod(b,'lightoak',at(x*.70,.0,d*.66),at(x*.34,1.36,d*.30-.05),.045,.06,F1(.5,.9),8);
  for(const x of [-1,1])rod(b,'blackIn',at(x*.55,.52,-.48),at(-x*.40,1.12,.28),.016,.016,F,6);const p=at(0,0,-.05);shade2(b,p[0],p[2],X,.5,.5,.45,.5);
}
function ovalTable(b,c,a,rx,rz){const X=pol(a+PI/2,1,0),Z=pol(a,1,0),n=48,P=(t,k,y)=>[c[0]+X[0]*Math.sin(t)*rx*k+Z[0]*Math.cos(t)*rz*k,y,c[2]+X[2]*Math.sin(t)*rx*k+Z[2]*Math.cos(t)*rz*k],F=F1(.6);
  for(let i=0;i<n;i++){const t=i/n*TAU,e=(i+1)/n*TAU,N=q=>norm([X[0]*Math.sin(q)/rx+Z[0]*Math.cos(q)/rz,0,X[2]*Math.sin(q)/rx+Z[2]*Math.cos(q)/rz]);b.tri('white1',[P(t,1,2.46),P(e,1,2.46),[c[0],2.46,c[2]]],[[0,1,0],[0,1,0],[0,1,0]],[[0,0],[1,0],[0,1]],F);b.quad('white1',[P(t,.97,2.36),P(e,.97,2.36),P(e,1,2.46),P(t,1,2.46)],[N(t),N(e),N(e),N(t)],[[0,0],[1,0],[1,1],[0,1]],F);b.tri('white1',[P(t,.97,2.36),P(e,.97,2.36),[c[0],2.36,c[2]]],[[0,-1,0],[0,-1,0],[0,-1,0]],[[0,0],[1,0],[0,1]],F1(.5,.5));}
  b.lathe('white1',c,[[Math.min(1.15,rz*.8),0],[Math.min(1.12,rz*.78),.05],[.5,.16],[.2,.55],[.13,1.3],[.2,1.95],[.6,2.36]],F1(.55,.9),28);shade2(b,c[0],c[2],X,rx*.6,rz*.6,.9,.55);}
function telescope(b,c,face){const D=pol(face,1,0),X=pol(face+PI/2,1,0),at=(x,y,d)=>[c[0]+X[0]*x+D[0]*d,y,c[2]+X[2]*x+D[2]*d],F=F1(.5),top=at(0,3.25,0);
  for(let i=0;i<3;i++){const t=face+.5+i*TAU/3,q=pol(t,1.35,0),m=[c[0]+q[0]*.52,1.55,c[2]+q[2]*.52];rod(b,'steelIn',[c[0]+q[0]*.1,3.1,c[2]+q[2]*.1],m,.075,.07,F);rod(b,'steelIn',m,[c[0]+q[0],.02,c[2]+q[2]],.05,.045,F);rod(b,'blackIn',[c[0]+q[0]*.95,.1,c[2]+q[2]*.95],[c[0]+q[0]*1.02,0,c[2]+q[2]*1.02],.07,.07,F);}
  b.lathe('blackIn',[c[0],3.05,c[2]],[[0,0],[.18,0],[.2,.25],[0,.3]],F,14);const e=.42,p=at(0,3.95-1.15*Math.sin(e),-1.15*Math.cos(e)),q=at(0,3.95+1.75*Math.sin(e),1.75*Math.cos(e)),mix3=k=>p.map((v,i)=>v+(q[i]-v)*k);
  rod(b,'blackG',p,q,.29,.29,F,22);rod(b,'steelIn',mix3(.98),mix3(1.01),.31,.31,F,22);rod(b,'steelIn',mix3(.30),mix3(.34),.305,.305,F,22);rod(b,'steelIn',mix3(.52),mix3(.56),.305,.305,F,22);rod(b,'blackIn',at(0,3.3,0),mix3(.43),.12,.12,F);
  const u=at(.28,4.5,-.5);rod(b,'blackIn',at(.1,4.05,-.45),u,.07,.06,F);rod(b,'blackG',at(-.16,4.36,-.85),at(-.16,4.62,.05),.06,.075,F);shade2(b,c[0],c[2],X,.7,.7,.8,.35);}
function chest(b,at,T,N,w,h,d){                                     // at(x along, y, out from the wall)
  const F=(k=.5)=>col(SIDE,1,k),bx=(m,x,y,z,hx,hy,hz,k)=>b.box(m,at(x,y,z),T.map(v=>v*hx),[0,hy,0],N.map(v=>v*hz),F(k));bx('chest',0,h/2,d/2,w/2,h/2,d/2,.35);bx('chest',0,h+.05,d/2+.03,w/2+.08,.05,d/2+.08,.6);
  const f=d+.03,row=(y0,y1,n,kind)=>{const cw=(w-.2)/n;for(let i=0;i<n;i++){const x=-w/2+.1+cw*(i+.5),y=(y0+y1)/2,hx=cw/2-.035,hy=(y1-y0)/2-.035;bx('chest',x,y,f,hx,hy,.03,.62+.1*((i+n)%2));
    if(kind==='bars'){for(let k=-3;k<=3;k++)bx('chest',x+k*hx/4,y,f+.04,.018,hy*.8,.014,.3);for(let k=-1;k<=1;k++)bx('chest',x,y+k*hy*.45,f+.045,hx*.85,.018,.014,.3);}
    else{bx('chest',x,y,f+.035,hx*.8,hy*.72,.012,.45);bx('blackIn',x+(kind==='pair'?(i%2?-1:1)*hx*.72:0),y,f+.07,kind==='pair'?.02:.14,kind==='pair'?.14:.02,.02,.5);}}};
  row(.12,h*.30,2,'pair');row(h*.30,h*.40,3);row(h*.40,h*.52,2,'bars');row(h*.52,h*.62,2);row(h*.62,h*.84,2,'pair');row(h*.84,h-.08,2);}
function plantPot(b,p,y,s,rs){b.lathe('clay',[p[0],y,p[2]],[[0,0],[.32*s,0],[.42*s,.55*s],[.46*s,.6*s],[.38*s,.6*s],[.36*s,.5*s],[0,.5*s]],F1(.5),20);for(let i=0;i<16;i++)leaf(b,[p[0],y+.5*s,p[2]],i*2.4+rs(),(.35+rs()*.75)*s,(.6+rs()*.55)*s,.17*s,rs);}
function whiteHome(b,{open,R,IN,H,N,size,y,above}){
  const rs=seeded(31),{place,turn,taken}=placer(open,IN),Y=[0,1,0],big=size===32,mid=size>=24;let loft=false;
  const rug=(m,c,a,hx,hz)=>{const X=pol(a+PI/2,1,0),Z=pol(a,1,0),P=[[-1,1],[1,1],[1,-1],[-1,-1]];b.quad(m,P.map(([u,v])=>[c[0]+X[0]*u*hx+Z[0]*v*hz,.03,c[2]+X[2]*u*hx+Z[2]*v*hz]),Y,P.map(([u,v])=>[(u+1)/2,(v+1)/2]),F1(.5,.97));return{X,Z};};
  const striped=(c,a,hx,hz,n)=>{const X=pol(a+PI/2,1,0),Z=pol(a,1,0),at=(u,v)=>[c[0]+X[0]*u+Z[0]*v,.03,c[2]+X[2]*u+Z[2]*v];for(let i=0;i<n;i++){const v0=-hz+2*hz*i/n,v1=-hz+2*hz*(i+1)/n;b.quad(i%2?'white2':'greyrug',[at(-hx,v0),at(hx,v0),at(hx,v1),at(-hx,v1)],Y,[[0,0],[1,0],[1,1],[0,1]],F1(.5,.95));}};
  if(big)taken.push([1.57,1.27]);                                  // the wall under the loft
  // Kitchen along the round wall, where the windows leave it the most room.
  const kh={16:2.9,20:3.8,24:4.8,32:6.6}[size],k=place(big?5.25:5.0,kh,.45,.4);if(k)kitchen(b,open,IN,turn,k.t,kh,true);
  if(big){
    const sc=pol(4.05,6.3,0);striped(pol(3.95,9.6,0),4.05,3.9,2.6,9);sofa(b,sc,4.05,9.6,7.2);
    const tc=pol(5.55,7.2,0);rug('rug2',tc,5.25,4.0,5.2);ovalTable(b,tc,5.25,1.75,3.1);for(const [x,z] of [[-1,-1.4],[-1,1.4],[1,-1.4],[1,1.4]]){const X=pol(5.25+PI/2,1,0),Z=pol(5.25,1,0);shellChair(b,[tc[0]+X[0]*x*2.35+Z[0]*z,0,tc[2]+X[2]*x*2.35+Z[2]*z],5.25+PI/2+(x>0?PI:0));}
    for(const z of [-1,1]){const Z=pol(5.25,1,0);shellChair(b,[tc[0]+Z[0]*z*3.7,0,tc[2]+Z[2]*z*3.7],5.25+(z>0?PI:0));}
    b.lathe('white1',[tc[0],2.46,tc[2]],[[0,0],[.2,0],[.3,.18],[.25,.42],[.13,.6],[.16,.72]],F1(.6),20);for(let i=0;i<11;i++)leaf(b,[tc[0],3.1,tc[2]],i*2.4,.7+rs()*.6,.3+rs()*.4,.11,rs);
    telescope(b,pol(3.02,IN-3.0,0),3.2);floorLamp(b,pol(4.85,9.6,0),4.0);loft=loftAndStair(b,{open,IN,H,y,N,above,rs});
  }else if(mid){
    const s=pol(3.55,3.4,0);striped(pol(3.55,6.2,0),3.55,3.2,2.0,7);sofa(b,s,3.55,6.9,0);telescope(b,pol(2.72,IN-2.3,0),2.85);floorLamp(b,pol(4.35,5.3,0),3.4);
    const tc=pol(5.35,4.7,0);rug('rug2',tc,5.35,2.9,3.7);ovalTable(b,tc,5.35,1.6,1.6);for(let i=0;i<4;i++){const a=5.35+.78+i*PI/2,q=pol(a,2.35,0);shellChair(b,[tc[0]+q[0],0,tc[2]+q[2]],a+PI);}
    bed(b,place(1.62,2.75),IN);const c=place(.72,1.55);if(c)wallChest(b,c.t,IN,2.8,5.4);
  }else{
    const w=place(size===20?2.75:2.3,size===20?2.8:2.4,.25);if(w){const c=pol(w.t,IN-2.0,0);sofa(b,c,w.t+PI,size===20?5.6:4.8,0);}
    const tc=pol(size===20?3.95:3.85,IN-3.0,0);rug('rug2',tc,3.95,size===20?2.3:1.9,size===20?2.9:2.4);ovalTable(b,tc,3.95,1.25,1.25);for(const a of [-1.25,1.25]){const q=pol(3.95+a,1.95,0);shellChair(b,[tc[0]+q[0],0,tc[2]+q[2]],3.95+a+PI);}
    const c=place(1.3,1.35);if(c)wallChest(b,c.t,IN,2.4,4.6);
  }
  if(!big){const q=place(6.0,.8);if(q)plantPot(b,pol(q.t,IN-1.2,0),0,2.0,rs);}
  return loft;
}
function wallChest(b,t,IN,w,h){const D=pol(t,1,0),T=pol(t+PI/2,1,0),B=D.map(x=>-x),z=Math.sqrt(IN*IN-w*w/4)-.05;chest(b,(x,y,o)=>[D[0]*(z-o)+T[0]*x,y,D[2]*(z-o)+T[2]*x],T,B,w,h,1.3);const p=pol(t,z-.65,0);shade2(b,p[0],p[2],T,w/2,.65,.4,.7);plantPot(b,pol(t,z-.65,0),h+.1,1.15,seeded(5));}
function floorLamp(b,c,lean){const F=F1(.6),D=pol(lean,1,0);b.lathe('steelIn',c,[[.55,0],[.55,.08],[.1,.12],[0,.12]],F,24);rod(b,'steelIn',[c[0],.1,c[2]],[c[0],5.4,c[2]],.035,.03,F);let p=[c[0],5.4,c[2]];for(let i=1;i<=8;i++){const a=i/8*PI*.62,q=[c[0]+D[0]*1.15*(1-Math.cos(a)),5.4+1.0*Math.sin(a),c[2]+D[2]*1.15*(1-Math.cos(a))];rod(b,'steelIn',p,q,.03,.028,F,8,false);p=q;}
  const s=[p[0],p[1]-.85,p[2]];b.lathe('lampW',s,[[.72,0],[.72,.85]],F,30);b.lathe('lampW',s,[[0,.06],[.71,.06]],F,30);b.lathe('lampW',s,[[0,.84],[.71,.84]],F,30);shade2(b,c[0],c[2],[1,0,0],.5,.5,.25,.5);}
function bed(b,s,IN,m='white2'){if(!s)return;const D=pol(s.t,1,0),X=pol(s.t+PI/2,1,0),B=D.map(x=>-x),Y=[0,1,0],L=3.33,w=2.5,at=(x,y,d)=>[D[0]*(IN-.35-d)+X[0]*x,y,D[2]*(IN-.35-d)+X[2]*x];
  b.soft('chest',at(0,1.45,.1),X,Y,B,[w+.1,1.2,.09],.05,F1(.5));b.soft('chest',at(0,.7,L+.15),X,Y,B,[w+.08,.18,L],.05,F1(.45,.85));for(const x of [-1,1])for(const d of [.5,2*L-.3])b.box('chest',at(x*(w-.2),.27,d),X.map(v=>v*.1),[0,.27,0],B.map(v=>v*.1),F1(.4,.7));
  b.soft('white2',at(0,1.22,L+.18),X,Y,B,[w,.36,L-.04],.2,F1(.5));b.soft('white2',at(0,1.32,L+.9),X,Y,B,[w+.07,.40,L-.75],.24,F1(.56),5);b.soft('greyrug',at(0,1.36,2*L-1.2),X,Y,B,[w+.1,.40,.8],.2,F1(.6),5);
  for(const x of [-1,1]){const T=norm([B[0],1.5,B[2]]);b.soft('white2',at(x*w*.48,1.98,.72),X,T,norm(cross(X,T)),[w*.42,.62,.25],.24,F1(.6),6);}const c=at(0,0,L);shade2(b,c[0],c[2],X,w,L,.7,.75);}
const LOFT={a:1.57,d:5,y:8.35};
function loftAndStair(b,{open,IN,H,y,N,above,rs}){
  const {a,d:dL,y:fy}=LOFT,A=pol(a,1,0),T=pol(a+PI/2,1,0),B=A.map(x=>-x),Y=[0,1,0],at=(s,yy,d)=>[A[0]*d+T[0]*s,yy,A[2]*d+T[2]*s],half=Math.sqrt((IN-.04)**2-dL*dL),W=(ao=1,t=.5)=>col(SIDE,ao,t),door=[5.0,8.0],head=6.9;
  // The wall under the loft, with one doorway.
  const wall=(s0,s1,y0,y1)=>{const n=Math.max(1,Math.round((s1-s0)/.8));for(let i=0;i<n;i++){const p=s0+(s1-s0)*i/n,q=s0+(s1-s0)*(i+1)/n,ao=(s,v)=>W(Math.min(1,.55+.45*Math.min(1,Math.min(v/.8,(half-Math.abs(s))/1.6))));
      const ys=[y0,...[.35,.8,2,4,6].filter(v=>v>y0&&v<y1),y1];for(let j=0;j<ys.length-1;j++)for(const [dd,nn] of [[dL,B],[dL+.36,A]])b.quad('wallIn',[at(p,ys[j],dd),at(q,ys[j],dd),at(q,ys[j+1],dd),at(p,ys[j+1],dd)],nn,[[p,ys[j]],[q,ys[j]],[q,ys[j+1]],[p,ys[j+1]]],[ao(p,ys[j]),ao(q,ys[j]),ao(q,ys[j+1]),ao(p,ys[j+1])]);}};
  wall(-half,door[0],0,7.55);wall(door[1],half,0,7.55);wall(door[0],door[1],head,7.55);
  for(const s of door)b.box('whiteIn',at(s,head/2,dL+.18),T.map(v=>v*.02),[0,head/2,0],A.map(v=>v*.19),W(.8));b.box('whiteIn',at(6.5,head,dL+.18),T.map(v=>v*1.5),[0,.02,0],A.map(v=>v*.19),W(.7));
  for(const [s0,s1] of [[-half+.1,door[0]],[door[1],half-.1]])b.box('whiteIn',at((s0+s1)/2,.2,dL-.03),T.map(v=>v*(s1-s0)/2),[0,.2,0],A.map(v=>v*.03),W(.9));
  // Loft floor and its white edge.
  b.box('whiteIn',at(0,7.95,dL+.12),T.map(v=>v*(half-.05)),[0,.41,0],A.map(v=>v*.14),W(1));b.box('whiteIn',at(0,7.5,dL+.05),T.map(v=>v*(half-.05)),[0,.05,0],A.map(v=>v*.16),W(.8));
  const rim=IN-.62,m=36,hs=Math.sqrt(rim*rim-dL*dL);for(let i=0;i<m;i++){const p=-hs+2*hs*i/m,q=-hs+2*hs*(i+1)/m,e=s=>Math.sqrt(Math.max(dL*dL,rim*rim-s*s)),ks=[0,.34,.67,1];for(let k=0;k<3;k++){const f=(s,v)=>dL+(e(s)-dL)*v,P=[at(p,fy,f(p,ks[k])),at(q,fy,f(q,ks[k])),at(q,fy,f(q,ks[k+1])),at(p,fy,f(p,ks[k+1]))];b.quad('floor',P,Y,P.map(v=>[v[0],v[2]]),[k,k,k+1,k+1].map(v=>col(FLOOR,v===3?.4:.9)));}}
  // Railing: as high as the roof leaves room for.
  const ceil=s=>y(Math.hypot(s,dL))-.55,rail=s=>Math.min(3.05,ceil(s)-fy-.25),gate=[-2.35,.35],R0=dL+.12,ends=10.6;
  const run=(s0,s1)=>{const n=Math.round((s1-s0)/.36);let prev=null;for(let i=0;i<=n;i++){const s=s0+(s1-s0)*i/n,h=rail(s),post=i===0||i===n;b.box('whiteIn',at(s,fy+h/2,R0),T.map(v=>v*(post?.09:.032)),[0,h/2,0],A.map(v=>v*(post?.09:.032)),col(CEIL,.95));
      if(prev!==null){const p=at(prev,fy+rail(prev)+.04,R0),q=at(s,fy+h+.04,R0),c=p.map((v,k)=>(v+q[k])/2),X=sub(q,p).map(v=>v/2),U=norm(cross(A,X));b.box('lightoak',c,X.map(v=>v*1.02),(U[1]<0?U.map(v=>-v):U).map(v=>v*.05),A.map(v=>v*.11),col(CEIL,1));b.box('whiteIn',at((prev+s)/2,fy+.16,R0),T.map(v=>v*(s-prev)/2),[0,.04,0],A.map(v=>v*.04),col(CEIL,.9));}prev=s;}};
  run(-ends,gate[0]);run(gate[1],ends);
  // Spiral stair: twelve steps around a post, ending at the gap in the railing.
  const c=at(-1.0,0,dL-2.62),n=12,rise=fy/(n+1),st=PI*1.86/n,r1=2.42,F=(k=1,t=.5)=>col(SIDE,k,t),dir=t=>pol(t,1,0);rod(b,'whiteG',[c[0],0,c[2]],[c[0],fy+3.6,c[2]],.17,.17,F(),20);b.lathe('steelIn',c,[[.36,0],[.36,.05],[.18,.08]],F(),20);b.lathe('whiteG',[c[0],fy+3.6,c[2]],[[.17,0],[.12,.12],[0,.17]],F(),16);
  const ang=i=>a+PI*.0+(n+.5-i)*st,edge=(t,h,r)=>[c[0]+Math.sin(t)*r,h,c[2]+Math.cos(t)*r];let last=null;
  for(let i=1;i<=n+1;i++){const t=ang(i),h=rise*i,top=i===n+1,w=top?.62:st*.62,t0=t-w,t1=t+w;if(!top){for(let k=0;k<4;k++){const p=t0+(t1-t0)*k/4,q=t0+(t1-t0)*(k+1)/4;for(const [yy,s] of [[h,1],[h-.15,-1]])b.quad('lightoak',[edge(p,yy,.17),edge(q,yy,.17),edge(q,yy,r1),edge(p,yy,r1)],[0,s,0],[[.2,p*2],[.2,q*2],[r1,q*2],[r1,p*2]],s>0?F1(.55,.95):F1(.5,.5));b.quad('lightoak',[edge(p,h-.15,r1),edge(q,h-.15,r1),edge(q,h,r1),edge(p,h,r1)],[dir(p),dir(q),dir(q),dir(p)],[[0,p*2],[0,q*2],[.15,q*2],[.15,p*2]],F());}
      for(const [q,s] of [[t0,-1],[t1,1]])b.quad('lightoak',[edge(q,h-.15,.17),edge(q,h-.15,r1),edge(q,h,r1),edge(q,h,.17)],[Math.cos(q)*s,0,-Math.sin(q)*s],[[0,0],[2.3,0],[2.3,.15],[0,.15]],F(.9));b.lathe('whiteG',[c[0],h-.2,c[2]],[[.23,0],[.23,.22]],F(),14);}
    if(!top)for(const f of [-.25,.25]){const q=t-f*st*2*.5*1.0,hh=h+(f<0?1:-1)*rise*.25;rod(b,'whiteIn',edge(q,h,r1-.08),edge(q,hh+2.95,r1-.05),.028,.028,F(),7,false);}
    for(let k=0;k<4;k++){const f=i-.5+k/4;if(f>n+.75)break;const p=edge(a+(n+.5-f)*st,rise*f+2.95,r1-.05);if(last)rod(b,'lightoak',last,p,.062,.062,F(),10,false);last=p;}}
  {const L=[edge(ang(n+.4),fy,.1),edge(ang(n+.4),fy,r1),at(gate[1],fy,dL+.3),at(gate[0],fy,dL+.3)],q=[at(-2.0,fy-.07,dL-1.0),at(0,fy-.07,dL-1.0)];b.box('lightoak',at(-1.0,fy-.08,dL-.95),T.map(v=>v*1.05),[0,.075,0],A.map(v=>v*1.0),F1(.55,.95));}   // landing
  shade2(b,c[0],c[2],T,1.4,1.4,1.3,.35);
  // Along the wall: pictures and the old wooden cabinet.
  const flat=(s,yy,d)=>at(s,yy,dL-d);for(const [s,yy,w,h2,m] of [[-6.6,5.9,.42,.55,'clay'],[-5.4,6.1,.55,.42,'cover'],[-4.2,5.9,.42,.55,'leaf'],[-5.4,4.95,.55,.42,'ochre'],[-6.6,4.5,.42,.55,'cover'],[-4.2,4.5,.42,.55,'clay'],[-5.4,3.8,.55,.42,'leaf']]){b.box('whiteG',flat(s,yy,.05),T.map(v=>v*(w+.12)),[0,h2+.12,0],A.map(v=>v*.045),W(1));b.box('white2',flat(s,yy,.10),T.map(v=>v*w),[0,h2,0],A.map(v=>v*.004),W(1));b.box(m,flat(s+.05,yy-.04,.108),T.map(v=>v*w*.68),[0,h2*.66,0],A.map(v=>v*.004),W(1));b.box('ochre',flat(s-.1,yy+h2*.15,.114),T.map(v=>v*w*.3),[0,h2*.28,0],A.map(v=>v*.003),W(1));}
  chest(b,(x,yy,o)=>at(11+x*-1,yy,dL-o),T.map(v=>-v),B,3.1,5.9,1.35);{const p=at(11,0,dL-.7);shade2(b,p[0],p[2],T,1.55,.7,.4,.7);plantPot(b,at(11,0,dL-.65),6.0,1.3,rs);}
  {const p=at(0,0,dL-.05);shade2(b,p[0],p[2],T,half,.02,.55,.35);}
  // Up in the loft: a low bed and a chest. The space gets low toward the outside wall.
  const lift=(s,d)=>at(s,fy,d);{const X=T,q=(x,yy,z)=>at(4.6+z,fy+yy,dL+3.4+x);b.soft('chest',q(0,.55,0),A,Y,T,[2.4,.16,3.3],.05,F1(.5));b.soft('white2',q(0,.95,0),A,Y,T,[2.3,.34,3.2],.2,F1(.55),4);b.soft('white2',q(0,1.05,.5),A,Y,T,[2.36,.34,2.6],.2,F1(.6),4);for(const x of [-1,1])b.soft('white2',q(x*1.1,1.45,-2.5),A,Y,T,[.95,.22,.6],.2,F1(.62),5);}
  b.box('chest',at(-5.2,fy+1.15,dL+2.6),T.map(v=>v*1.3),[0,1.15,0],A.map(v=>v*.7),F1(.5));
  return true;
}

/* ---------- Filament ---------- */
function half(f){const o=new Uint16Array(f.length),v=new Float32Array(1),i=new Int32Array(v.buffer);
  for(let k=0;k<f.length;k++){v[0]=Math.min(60000,f[k]);const x=i[0],e=(x>>23&255)-112;o[k]=e<=0?0:e>30?0x7bff:(x>>16&0x8000)|e<<10|x>>13&0x3ff;}return o;}
class Stage{
  async load(progress,first){
    if(!window.Filament)throw new Error('3D engine is missing');if(!document.createElement('canvas').getContext('webgl2'))throw new Error('no WebGL 2');
    this.small=SMALL;
    const files=MATS.map(m=>`mat/${m}.filamat`),names=[...TEX,'~first'];let engine=0,done=0;
    const tell=()=>progress(Math.min(.99,engine*.45+done/names.length*.55));
    const init=new Promise((ok,no)=>{const bad=e=>{const t=String(e.reason?.message||e.reason||e.message||'');if(/abort|wasm|webgl/i.test(t))no(new Error(t.slice(0,120)));};   // the engine only complains to the page when it can't start
      addEventListener('unhandledrejection',bad);addEventListener('error',bad);setTimeout(()=>no(new Error('3D engine did not load')),60000);Filament.init(files,()=>{engine=1;tell();ok();});});
    const pics={};await Promise.all([init,...names.map(async n=>{if(n==='~first')await this.fetchScene(first);else pics[n]=await this.picture(n);done++;tell();})]);
    this.pics=pics;
  }
  async picture(n,src=`tex/${n}.jpg`){const im=new Image();im.src=src;await im.decode();return im;}
  // One place at one time of day: sky, far land, three rings of trees, the ground from above, and the light it all gives.
  async fetchScene(key){
    const all=this.scenes??={};return all[key]??=(async()=>{const at=`scene/${key}/`,dir=at+(this.small?'s/':''),pics={};
      const [ibl]=await Promise.all([fetch(at+'sky.ktx').then(r=>{if(!r.ok)throw new Error('no light');return r.arrayBuffer();}),...['sky','far','r1','r2','r3','gnear','gfar'].map(async n=>{pics[n]=await this.picture(n,dir+n+'.webp');})]);
      return{pics,ibl:new Uint8Array(ibl)};})().catch(e=>{delete all[key];throw e;});}
  start(){
    const F=Filament,opts={antialias:false,powerPreference:'high-performance'};
    const e=this.engine=F.Engine.create(canvas,opts);this.gl=canvas.getContext('webgl2');
    this.scene=e.createScene();this.view=e.createView();this.renderer=e.createRenderer();this.swap=e.createSwapChain();
    this.cam=e.createCamera(F.EntityManager.get().create());this.view.setCamera(this.cam);this.view.setScene(this.scene);
    this.cam.setExposureDirect?this.cam.setExposureDirect(1):this.cam.setExposure(1,1.2,100);
        this.sam=(rep=true,mip=true)=>{const s=new F.TextureSampler(mip?F.MinFilter.LINEAR_MIPMAP_LINEAR:F.MinFilter.LINEAR,F.MagFilter.LINEAR,rep?F.WrapMode.REPEAT:F.WrapMode.CLAMP_TO_EDGE);s.setAnisotropy(8);return s;};
    this.tex={};this.mean={};
    for(const [n,im] of Object.entries(this.pics))this.upload(n,im);
    this.tex.plain=this.image(new Uint8Array(16).fill(255),2,2,F.Texture$InternalFormat.SRGB8_A8,F.PixelDataType.UBYTE,true);this.mean.plain=[1,1,1];this.pics=null;
    this.mat=Object.fromEntries(MATS.map(m=>[m,e.createMaterial(`mat/${m}.filamat`)]));
    this.sun=F.EntityManager.get().create();
    F.LightManager.Builder(F.LightManager$Type.DIRECTIONAL).color([1,.93,.82]).intensity(4).direction([0,-1,0]).castShadows(true).build(e,this.sun);this.scene.addEntity(this.sun);
    this.view.setMultiSampleAntiAliasingOptions({enabled:true,sampleCount:4});this.view.setAntiAliasing(F.View$AntiAliasing.FXAA);
    this.view.setShadowType?.(F.View$ShadowType.DPCF);
    this.instances();this.surroundings();this.house=[];this.live={};
  }
  // cut: the lower half of the picture is the cut-out mask for the upper half.
  read(im,cut){
    const w=im.naturalWidth,h=im.naturalHeight,c=document.createElement('canvas');c.width=w;c.height=h;const x=c.getContext('2d',{willReadFrequently:true});x.drawImage(im,0,0);let d=x.getImageData(0,0,w,h).data;c.width=c.height=0;
    if(!cut)return[d,w,h];
    const H=h>>1,n=w*H*4;for(let i=3,j=n;i<n;i+=4,j+=4)d[i]=d[j];return[new Uint8ClampedArray(d.buffer,0,n),w,H];}
  upload(n,im){
    const [d,w,h]=this.read(im);let r=0,g=0,b=0,k=0;const L=v=>(v/255)**2.2;for(let i=0;i<d.length;i+=4*997){r+=L(d[i]);g+=L(d[i+1]);b+=L(d[i+2]);k++;}this.mean[n]=[r/k,g/k,b/k];
    this.tex[n]=this.picTex(d,w,h);
  }
  picTex(d,w,h){return this.image(new Uint8Array(d.buffer,d.byteOffset,d.length),w,h,Filament.Texture$InternalFormat.SRGB8_A8,Filament.PixelDataType.UBYTE,true);}
  // Hang a scene around the house. The one before it goes, so memory stays about the same.
  hang(key,got){
    if(this.live.key===key)return;const F=Filament,e=this.engine,old=this.live,T={},wrap=this.wrap,edge=this.edge;
    for(const n in got.pics)T[n]=this.picTex(...this.read(got.pics[n],/^(far|r\d)$/.test(n)));
    for(const n in LAYERS)this.inst['v_'+n].setTextureParameter('pano',T[n],wrap);
    this.inst.hill.setTextureParameter('near',T.gnear,edge);this.inst.hill.setTextureParameter('far',T.gfar,edge);
    for(const m of this.mirrors){m.setTextureParameter('sky',T.sky,wrap);m.setTextureParameter('land',T.far,wrap);}
    const ibl=e.createIblFromKtx1(got.ibl);this.scene.setIndirectLight(ibl);this.ibl=ibl;
    this.live={key,T,ibl};if(old.T){for(const t of Object.values(old.T))e.destroyTexture(t);try{e.destroyIndirectLight(old.ibl);}catch{}}
    for(const k in this.scenes)if(k!==key)delete this.scenes[k];                       // the browser keeps the files, so going back is quick
  }
  image(data,w,h,fmt,type,mips){const F=Filament,e=this.engine,levels=mips?Math.floor(Math.log2(Math.max(w,h)))+1:1;
    const t=F.Texture.Builder().width(w).height(h).levels(levels).sampler(F.Texture$Sampler.SAMPLER_2D).format(fmt).build(e);
    t.setImage(e,0,F.PixelBuffer(data,F.PixelDataFormat.RGBA,type));if(mips)t.generateMipmaps(e);return t;}
  instances(){
    const wrap=this.wrap=this.sam(),I=this.inst={};this.edge=this.sam(false);this.mirrors=[];
    const room=(n,tex,tile,look,tint=[1,1,1])=>{const m=I[n]=this.mat.room.createInstance();m.setTextureParameter('wood',this.tex[tex],wrap);m.setFloat2Parameter('tile',tile);m.setFloat4Parameter('look',look);m.setFloat3Parameter('tint',tint);m.setFloat4Parameter('disco',[0,0,8,0]);m.setFloat4Parameter('glow',[0,0,0,0]);m.kind='room';return m;};this.room=room;
    const out=(n,tex,tile,look,tint=[1,1,1])=>{const m=I[n]=this.mat.out.createInstance();m.setTextureParameter('wood',this.tex[tex],wrap);m.setFloat2Parameter('tile',tile);m.setFloat4Parameter('look',look);m.setFloat3Parameter('tint',tint);return m;};
    room('wallIn','maple',[1/4,1/8],[.42,.75,.25,0]);room('seam','plain',[1,1],[.6,.2,0,0],lin('#b8946a'));room('ceil','maple',[1/4,1/8],[.5,.1,.2,24]);
    room('floor','floor',[1/8,1/8],[.2,.72,.35,0],[.76,.63,.46]);room('base','floor',[1/8,1/8],[.4,.8,0,0],[1,.95,.88]);room('cap','floor',[1/8,1/8],[.5,.5,0,0]);
    room('trimIn','sapele',[1/2,1/8],[.40,.32,.5,0]);room('panelIn','panel',[1/2,1/4],[.36,1,.2,0]);
    room('rafter','sapele',[1/2,1/8],[.5,.12,.5,0]);room('hoop','sapele',[1/2,1/8],[.45,.2,.5,0],[1.7,2.9,2.2]);room('hoopC','sapele',[1/2,1/8],[.45,.15,.5,0],[2.0,3.5,2.6]);
    room('crown','birch',[1/4,1/8],[.6,.4,0,0]);room('whiteIn','plain',[1,1],[.35,1,0,0],[.9,.9,.87]);room('blackIn','plain',[1,1],[.4,1,0,0],[.018,.018,.02]);
    room('blade','plain',[1,1],[.45,1,0,0],[.035,.037,.04]);room('fan','birch',[1/2,1/2],[.4,.8,0,0]);
    room('oak','floor',[1/3,1/6],[.42,.8,.2,0],[.92,.80,.66]);room('walnut','sapele',[1/2,1/6],[.32,1,.3,0],[1.25,1.35,1.3]);room('linen','plain',[1,1],[.9,.15,0,0],[.74,.70,.62]);
    room('cover','plain',[1,1],[.9,.12,0,0],lin('#3f5e66'));room('clay','plain',[1,1],[.75,.25,0,0],lin('#b4623f'));room('ochre','plain',[1,1],[.8,.2,0,0],lin('#c79a4a'));room('white1','plain',[1,1],[.3,1,0,0],[.78,.77,.73]);
    room('leaf','plain',[1,1],[.4,.8,0,0],lin('#4c6b3a'));room('stem','plain',[1,1],[.7,.3,0,0],lin('#5b4a33'));room('rug','rug',[1,1],[.95,.05,0,0],[.95,.95,.95]);
    out('panelOut','panel',[1/2,1/4],[.42,0,.2,0],[1.2,1.12,1.05]);out('blade1','plain',[1,1],[.8,-1,0,0],lin('#8a7146'));out('blade2','plain',[1,1],[.8,-1,0,0],lin('#5c6635'));out('lamp','plain',[1,1],[.5,0,0,9],[1,.72,.42]);
    I.blob=this.mat.blob.createInstance();
    out('cedar','cedar',[1/8,1/8],[.62,0,1.5,0]);out('vinyl','plain',[1,1],[.55,0,0,0]);out('trimOut','sapele',[1/2,1/8],[.42,0,.8,0],[1.15,1.05,1]);
    out('white','plain',[1,1],[.4,0,0,0],[.8,.81,.8]);out('black','plain',[1,1],[.4,0,0,0],[.02,.021,.023]);out('dark','plain',[1,1],[.45,.6,0,0],[.06,.065,.07]);
    out('steel','steel',[1/3,1/3],[.42,1,0,0],[1.72,1.55,1.36]);out('zinc','steel',[1/3,1/3],[.6,-1,0,0],[.62,.65,.68]);out('membrane','plain',[1,1],[.85,-1,0,0]);out('soffit','cedar',[1/8,1/8],[.7,0,.5,0],[.8,.75,.7]);out('deck','deck',[1/6,1/6],[.7,0,1,0]);
    for(const n of ['pane','dome','disk','mesh']){const m=I[n]=this.mat.glass.createInstance();m.setFloat4Parameter('tint',[.5,.6,.6,.05]);m.setFloat4Parameter('look',[1,0,0,0]);this.mirrors.push(m);}
    out('rock','rock',[1/5,1/5],[.85,-1,1.2,0]);out('snow','plain',[1,1],[.75,-1,0,0],[.86,.89,.94]);I.glow=this.mat.glow.createInstance();
    for(const n in LAYERS){const m=I['v_'+n]=this.mat.view.createInstance(),[a,b]=LAYERS[n];m.setFloat4Parameter('span',[a*DEG,b*DEG,.06,n==='sky'?1:0]);}
    I.hill=this.mat.hill.createInstance();I.hill.setTextureParameter('grain',this.tex.ground,wrap);I.shade=this.mat.shade.createInstance();
    room('can','plain',[1,1],[.5,0,0,0],[1,1,1]);room('lampW','plain',[1,1],[.8,0,0,0],[1,1,1]);room('mirror','plain',[1,1],[.06,14,0,0],[.35,.36,.38]);
    // The white interior. Its four pictures load the first time somebody picks it, so these start plain.
    room('cab','plain',[1,1],[.34,.8,0,0],[.80,.795,.77]);room('granite','plain',[1/2,1/2],[.10,1,0,0],[.03,.03,.032]);room('steelIn','steel',[1/2,1/2],[.24,7,0,0],[.52,.52,.52]);room('glassG','plain',[1,1],[.06,1.2,0,0],lin('#1f6b45'));
    room('sofa','plain',[1/3,1/3],[.85,.25,.25,0],lin('#a39aa6'));room('white2','plain',[1/3,1/3],[.9,.1,.1,0],[.83,.82,.79]);room('whiteG','plain',[1,1],[.18,1,0,0],[.84,.84,.82]);room('blackG','plain',[1,1],[.12,1.2,0,0],[.015,.015,.018]);
    room('lightoak','floor',[1/3,1/6],[.35,.8,.2,0],[1.0,.80,.52]);room('chest','sapele',[1/2,1/4],[.34,.9,.4,0],[1.7,2.0,1.5]);room('rug2','plain',[1,1],[.95,.05,0,0],[.98,.98,.98]);room('greyrug','plain',[1/2,1/2],[.95,.05,0,0],lin('#77808c'));
    this.roomLook=(n,tex,tint,look)=>{I[n].setTextureParameter('wood',this.tex[tex],wrap);I[n].setFloat3Parameter('tint',tint);if(look)I[n].setFloat4Parameter('look',look);};
  }
  mesh(b,mi,opt={}){
    const F=Filament,e=this.engine,n=b.p.length/3,p=new Float32Array(b.p);let lo=[1e9,1e9,1e9],hi=[-1e9,-1e9,-1e9];
    for(let i=0;i<p.length;i++){const k=i%3;if(p[i]<lo[k])lo[k]=p[i];if(p[i]>hi[k])hi[k]=p[i];}
    const A=F.VertexAttribute,T=F.VertexBuffer$AttributeType,vb=F.VertexBuffer.Builder().vertexCount(n).bufferCount(4).attribute(A.POSITION,0,T.FLOAT3,0,0).attribute(A.TANGENTS,1,T.SHORT4,0,0).normalized(A.TANGENTS).attribute(A.UV0,2,T.FLOAT2,0,0).attribute(A.COLOR,3,T.UBYTE4,0,0).normalized(A.COLOR).build(e);
    vb.setBufferAt(e,0,p);vb.setBufferAt(e,1,Int16Array.from(b.q,x=>Math.round(x*32767)||(x<0?-1:0)));vb.setBufferAt(e,2,new Float32Array(b.u));vb.setBufferAt(e,3,Uint8Array.from(b.c,x=>Math.min(255,Math.max(0,Math.round(x*255)))));
    const ix=new Uint32Array(n);for(let i=0;i<n;i++)ix[i]=i;const ib=F.IndexBuffer.Builder().indexCount(n).bufferType(F.IndexBuffer$IndexType.UINT).build(e);ib.setBuffer(e,ix);
    const ent=F.EntityManager.get().create(),c=lo.map((x,i)=>(x+hi[i])/2),h=lo.map((x,i)=>(hi[i]-x)/2+.01);
    F.RenderableManager.Builder(1).boundingBox({center:c,halfExtent:h}).material(0,mi).geometry(0,F.RenderableManager$PrimitiveType.TRIANGLES,vb,ib).castShadows(opt.cast!==false).receiveShadows(opt.receive!==false).culling(opt.cull!==false).priority(opt.priority??4).build(e,ent);
    this.scene.addEntity(ent);return{ent,vb,ib,tris:n/3,src:b};
  }
  surroundings(){
    const w=[1,0,.5,1],uv=[[0,0],[1,0],[1,1],[0,1]],up=[0,1,0],n=96;
    const turn=(name,prof,o)=>{const b=new Batch();for(let j=0;j<prof.length-1;j++)for(let i=0;i<n;i++){const a=i/n*TAU,e=(i+1)/n*TAU,P=(t,k)=>{const [r,y]=typeof prof[k]==='function'?prof[k](t):prof[k];return pol(t,r,y);};b.quad(name,[P(a,j),P(e,j),P(e,j+1),P(a,j+1)],up,uv,w);}
      return this.mesh(b.by.get(name),this.inst[name],{cast:false,receive:false,cull:false,...o});};
    const dome=[];for(let i=0;i<=14;i++){const f=(-4+i/14*94)*DEG;dome.push([Math.cos(f)*9000,10+Math.sin(f)*9000]);}
    turn('v_sky',dome,{priority:0});
    turn('v_far',[...[400,600,900,1400,2100,3200,4600].map(r=>t=>[r,hill(r,t)+14]),[6200,-1380],[6200,1240]],{priority:1});
    for(const [k,p] of [['r3',2],['r2',3],['r1',4]]){const [a,b,r]=LAYERS[k];turn('v_'+k,[[r,10+Math.tan(b*DEG)*r],[r,10+Math.tan(a*DEG)*r]],{priority:p});}
    const rs=[0,12,26,40,50,58,66,76,88,102,120,145,180,225,285,360,450];
    turn('hill',rs.map(r=>t=>[r,hill(r,t)]),{});
    this.shadeMesh=turn('shade',rs.slice(0,13).map(r=>t=>[r,hill(r,t)+.04]),{receive:true,priority:5});
  }
  drop(list){const e=this.engine;for(const o of list){this.scene.remove(o.ent);e.destroyEntity(o.ent);e.destroyVertexBuffer(o.vb);e.destroyIndexBuffer(o.ib);}}
  setHouse(h){const old=this.house;this.house=[];const clear=new Set(['pane','dome','blob','disk','mesh','lamp','glow']),flat=new Set(['seam','blade1','blade2','rug','can','lampW']);
    for(const [m,b] of h.batch.by){const k=old.findIndex(o=>o.src===b);if(k>=0){this.house.push(...old.splice(k,1));continue;}this.house.push(this.mesh(b,this.inst[m],{cast:!clear.has(m)&&!flat.has(m),receive:!clear.has(m),priority:m==='blob'||m==='glow'?6:clear.has(m)?7:4}));}
    this.drop(old);}
  setLight(r){const F=Filament,make=(d,w,h,mips)=>this.image(half(d),w,h,F.Texture$InternalFormat.RGBA16F,F.PixelDataType.HALF,mips);
    const a=make(r.light,r.W,r.V,false),b=make(r.shine,r.SW,r.SV,true),s1=this.s1??=this.sam(true,false),s2=this.wrap;
    for(const m of Object.values(this.inst))if(m.kind==='room'){m.setTextureParameter('light',a,s1);m.setTextureParameter('shine',b,s2);}
    if(this.maps)for(const t of this.maps)this.engine.destroyTexture(t);this.maps=[a,b];}
  tone(o){                                                        // overall look: contrast, warmth
    const F=Filament,g=F.ColorGrading.Builder().quality(F.ColorGrading$QualityLevel.HIGH).toneMapping(F.ColorGrading$ToneMapping[o.map]).exposure(o.exposure).contrast(o.contrast).saturation(o.saturation).whiteBalance(o.warm,0).build(this.engine);
    this.view.setColorGrading(g);if(this.grade)this.engine.destroyColorGrading(this.grade);this.grade=g;
    this.view.setBloomOptions({enabled:true,strength:o.bloom,resolution:384,levels:6,threshold:true,highlight:1000});
    this.view.setAmbientOcclusionOptions({enabled:true,radius:.9,power:1.2,bias:.01,intensity:1,quality:F.View$QualityLevel.MEDIUM,resolution:.5});}
  async homeTex(){if(this.home)return;this.home=1;await Promise.all(HOME_TEX.map(async n=>this.upload(n,await this.picture(n))));const I=this.inst,w=this.wrap,t=(m,n,tint)=>{I[m].setTextureParameter('wood',this.tex[n],w);if(tint)I[m].setFloat3Parameter('tint',tint);};
    t('rug2','rug2');t('granite','granite',[.75,.75,.78]);t('sofa','velvet',lin('#aca6a3').map(x=>x*1.3));t('white2','velvet',[1.2,1.18,1.13]);t('greyrug','velvet',lin('#77808c').map(x=>x*1.4));this.home=2;}
  // beginFrame says no while the graphics chip is still busy with the last picture. Then nothing is drawn and the caller has to ask again.
  render(force){const ok=this.renderer.beginFrame(this.swap)||force;if(ok){this.renderer.renderView(this.view);this.renderer.endFrame();}this.engine.execute();return ok;}
}

/* ---------- looks ---------- */
const IN_TONE={map:'FILMIC',exposure:.2,contrast:1.03,saturation:1.04,warm:.03,bloom:.10},OUT_TONE={map:'FILMIC',exposure:.2,contrast:1.05,saturation:1.04,warm:.02,bloom:.06};
const T=(o,b={})=>({...o,...b});
// Per time of day: gain of the room's own light, brightness of the scenery, sun, light from the sky, look of the picture.
const LOOK={
  day:{in:{gain:3.05,view:1.7,sun:4.2,ibl:1.0,tone:IN_TONE},out:{gain:.55,view:1.0,sun:2.7,ibl:.85,tone:OUT_TONE},above:{gain:1.9,view:1.0,sun:2.4,ibl:1.0,tone:OUT_TONE}},
  sunset:{in:{gain:2.15,view:1.25,sun:4.6,ibl:1.0,tone:T(IN_TONE,{bloom:.22,warm:.05,contrast:1.05})},out:{gain:1.6,view:1.0,sun:3.6,ibl:1.25,tone:T(OUT_TONE,{bloom:.22,warm:.04,contrast:1.07,saturation:1.08})},above:{gain:1.7,view:1.0,sun:2.6,ibl:1.0,tone:T(OUT_TONE,{bloom:.14,warm:.03})}},
  dusk:{in:{gain:1.25,view:.55,sun:0,ibl:.3,tone:T(IN_TONE,{exposure:.25,bloom:.18,warm:.02})},out:{gain:1.35,view:.95,sun:0,ibl:.8,tone:T(OUT_TONE,{exposure:.3,bloom:.26})},above:{gain:1.15,view:.9,sun:0,ibl:.8,tone:T(OUT_TONE,{exposure:.3,bloom:.16})}}};
const SUN_COLOR={day:[1,.93,.82],sunset:[1,.47,.17],dusk:[1,1,1]};

/* ---------- camera ---------- */
const FIRST=.45;
const eye={mode:'out',yaw:0,pitch:0,fov:0,x:0,z:0,orbit:FIRST,lift:.27,dist:1,vy:0,vp:0,get inside(){return this.mode==='in';}};
async function main(){
  const say=(t,show=true)=>{const m=$('msg');if(m&&!window.houseFailed){m.textContent=t;m.hidden=!show;}};
  say('Loading the 3D view');
  await new Promise(r=>window.onHouseChange?r():addEventListener('house-state',r,{once:true}));
  const keyOf=c=>`${c.season}-${c.light}`,st=new Stage(),first=keyOf(window.houseState());await st.load(f=>say(`Loading the 3D view, ${Math.round(f*100)}%`),first);
  const LIST=await (await fetch('scene/list.json')).json();
  st.start();
  let cur=null,house=null,job=0,worker=null,W=1,H=1,scale=1,asked=false,owed=0,last=0,slow=0,quick=0,moving=false,skipped=0,lit=false,shown=false,ready=false,ease=null,bright=1,seen=0,run=false,drawn=0;const BASE=.35;
  let scene=null;const info=()=>LIST[scene],lamps=()=>cur.light!=='day',evening=()=>cur.light==='dusk',look=()=>LOOK[cur.light][eye.mode];
  // Like a camera, open up a little in a dim room and close down in a bright one.
  const expose=()=>{const g=look().gain*(eye.inside&&cur.light==='day'?bright:1)*(cur.disco?(cur.light==='day'?.75:cur.light==='sunset'?.45:.27):1);for(const m of Object.values(st.inst))if(m.kind==='room')m.setFloatParameter('gain',g);};
  const newLight=r=>{let a=0,n=0;for(let i=0;i<r.light.length*.5;i+=52){a+=r.light[i]*.3+r.light[i+1]*.6+r.light[i+2]*.1;n++;}seen=a/n;bright=Math.min(1.9,Math.max(.55,(BASE/seen)**.75));expose();st.setLight(r);lit=true;ready=true;draw(4);};
  try{worker=new Worker('light.js');worker.onmessage=e=>{if(e.data.id===job)newLight(e.data);};worker.onerror=()=>{worker=null;light();};}catch{worker=null;}
  const white=()=>cur.style==='white',rafterTint=()=>white()?[2.3,3.0,2.2]:cur.ceiling==='maple'?[1.9,3.7,2.9]:[3.0,3.8,3.9],PAINT=[.86,.855,.835];
  function lightInput(){
    const L=look(),mul=(a,b)=>a.map((x,i)=>x*b[i]),m=Object.fromEntries(Object.entries(st.mean).map(([k,c])=>{const g=c[0]*.3+c[1]*.6+c[2]*.1;return[k,c.map(x=>x*.55+g*.45)];})),wall=white()?PAINT:m[cur.interior==='maple'?'maple':'birch'],ceil=white()?PAINT:cur.ceiling==='liner'?[.66,.63,.57]:m[cur.ceiling],E=info(),
      wk=cur.light==='day'?.62:cur.light==='sunset'?.25:.35,warm=c=>{const y=c[0]*.3+c[1]*.6+c[2]*.1;return c.map((x,i)=>(x*(1-wk)+y*wk)*[1.05,1,.94][i]);};   // like a camera set for the room, so white paint stays white
    return{R:house.IN,H:house.H,Rr:RING,P:PITCH,ribs:house.N,sun:sunAt(E.sun),sunPower:L.sun*.62,sunColor:SUN_COLOR[cur.light],env:E.env.map(q=>q.map(warm)),top:warm(E.top),ground:E.ground,view:L.view/L.gain,glint:cur.light==='day'?1.2:1,lamp:evening()?1:cur.light==='sunset'?.38:0,cans:white(),open:house.open.map(({t,w,y0,y1,glass,door})=>({t,w:door&&(t||!eye.inside)?w-.8:w-.3,y0:y0+.15,y1:y1-.15,glass})),
      alb:{floor:white()&&st.home===2?m.pine:m.floor,wall,ceil,ring:m.birch,rafter:mul(m.sapele,rafterTint())}};}
  function light(){const id=++job,msg={id,house:lightInput()};
    if(worker)worker.postMessage(msg);else newLight(roomLight(msg.house));}
  // Switch the scenery. The old view stays up until the new one is here.
  let wanted=null;
  async function place(){
    const key=keyOf(cur);wanted=key;if(scene===key)return true;
    if(scene)say('Loading the view');
    try{const got=await st.fetchScene(key);if(wanted!==key)return false;st.hang(key,got);scene=key;if(shown)say('',false);return true;}
    catch(e){if(wanted!==key)return false;if(!scene)throw e;say('That view did not load. Check your connection and try again.');setTimeout(()=>{if(wanted===key)say('',false);},5000);const [season,light]=scene.split('-');window.setHouse?.({season,light});return false;}
  }
  function mood(){
    const L=look(),I=st.inst,v=L.view;expose();
    for(const n in LAYERS)I['v_'+n].setFloat4Parameter('tone',[v,v,v,1]);for(const m of st.mirrors)m.setFloat4Parameter('tone',[v,v,v,1]);
    const ht=cur.light==='sunset'?cur.season==='winter'?[1.22,.97,.86]:[1.35,1.02,.70]:cur.season==='winter'&&cur.light==='day'?[.89,.91,.94]:[1,1,1];I.hill.setFloat4Parameter('tone',[...ht.map(x=>x*v),cur.season==='winter'?0:.75]);
    const sh=cur.light==='day'?cur.season==='winter'?[.10,.15,.26,.50]:[.03,.045,.07,.62]:cur.light==='sunset'?[.045,.035,.06,.55]:[0,0,0,0];I.shade.setFloat4Parameter('dark',sh.map((x,i)=>i<3?x*v:x));
    const lm=st.engine.getLightManager?.();if(lm){const i=lm.getInstance(st.sun);lm.setIntensity(i,L.sun);lm.setColor(i,SUN_COLOR[cur.light]);lm.setDirection(i,sunAt(cur.light==='dusk'?[3.83,.3]:info().sun).map(x=>-x));}
    const w=cur.season==='winter',dk=x=>x.map(v=>v*{day:1,sunset:.8,dusk:.34}[cur.light]);I.blade1.setFloat3Parameter('tint',dk(lin(w?'#8a7a5c':'#a5894f')));I.blade2.setFloat3Parameter('tint',dk(lin('#66703a')));I.rock.setFloat3Parameter('tint',dk(w?[.8,.82,.86]:[1,.97,.92]));
    st.ibl.setIntensity(L.ibl);st.tone(L.tone);glass();draw(3);
  }
  function glass(){                                                // clear from inside, mirroring from outside, with the lit room showing through once it gets dark
    const I=st.inst,li=cur.light,out=!eye.inside,g=(m,t,l)=>{m.setFloat4Parameter('tint',t);m.setFloat4Parameter('look',l);};
    if(out)g(I.pane,li==='dusk'?[.02,.022,.022,.10]:li==='sunset'?[.018,.02,.02,.34]:[.018,.024,.022,.80],[li==='dusk'?.9:li==='sunset'?6.6:2.6,0,0,0]);else g(I.pane,[.5,.6,.55,li==='day'?.03:.0],[li==='day'?.3:li==='sunset'?.5:1.3,0,0,0]);
    const t=cur.tint?[.10,.085,.07,.62]:[.62,.68,.70,out?.42:.10],dim={day:1,sunset:.6,dusk:out?.22:.05}[li];for(const i of [0,1,2])t[i]*=dim;
    g(I.dome,t,li!=='day'&&out?[.8,.10,.065,.03]:[out?1.2:.3,0,0,0]);
    g(I.disk,[.55,.68,.64,.12],[.8,0,0,0]);g(I.mesh,[.05,.05,.05,.38],[0,0,0,0]);
    I.glow.setFloat3Parameter('tint',li==='dusk'?[.42,.27,.13]:li==='sunset'?[.13,.07,.03]:[0,0,0]);
  }
  function finishes(){
    const s=cur,I=st.inst,w=white(),lit=evening()?1:s.light==='sunset'?.8:.35,k=1/look().gain;
    if(w){st.roomLook('wallIn','plain',PAINT,[.75,.3,0,0]);st.roomLook('seam','plain',PAINT.map(x=>x*.93),[.75,.2,0,0]);}
    else{st.roomLook('wallIn',s.interior==='maple'?'maple':'birch',s.interior==='maple'?[1.10,1.03,1.0]:[1.02,1,.97],[.42,.75,.25,0]);st.roomLook('seam','plain',lin('#b8946a'),[.6,.2,0,0]);}
    if(s.ceiling==='liner'||w)st.roomLook('ceil','plain',w?PAINT:[.66,.63,.57],[.7,.35,0,house.N]);else st.roomLook('ceil',s.ceiling,s.ceiling==='maple'?[1.36,1.24,1.16]:[1.2,1.14,1.06],[.5,.1,.2,house.N]);
    st.roomLook('floor',w&&st.home===2?'pine':'floor',w&&st.home===2?eye.mode==='above'?[.86,.82,.74]:[1.02,.86,.66]:[.76,.63,.46]);st.roomLook('base',w?'plain':'floor',w?PAINT:[1,.95,.88]);st.roomLook('trimIn','sapele',w?[1.75,1.75,1.15]:[1,1,1]);st.roomLook('panelIn',w?'plain':'panel',w?PAINT:[1,1,1]);
    st.roomLook('blade','plain',w?[.78,.78,.76]:[.035,.037,.04]);st.roomLook('fan',w?'steel':'birch',w?[.7,.7,.7]:[1,1,1]);
    for(const [n,q] of [['can',9],['lampW',s.light==='day'?1.6:2.8]])I[n].setFloat4Parameter('glow',[1*q*lit,.86*q*lit,.66*q*lit,0]);
    I.rafter.setFloat3Parameter('tint',rafterTint());I.floor.setFloat4Parameter('look',[w?.16:.2,eye.mode==='above'?.06:s.light==='sunset'?.9:.36,.3,0]);
    I.vinyl.setFloat3Parameter('tint',lin((s.wall==='duro'?ROOF_COLORS[s.duroColor]:WALL_COLORS[s.wallColor])||'#f0efe9').map((x,i,c)=>x*.78+.2*(c[0]*.3+c[1]*.6+c[2]*.1)));I.membrane.setFloat3Parameter('tint',lin(ROOF_COLORS[s.roofColor]||'#565b5e').map((x,i)=>x**1.27*[1.07,1,.93][i]));
    I.soffit.setFloat3Parameter('tint',s.soffit&&s.roof==='metal'?[.5,.5,.5]:[.8,.75,.7]);
    for(const m of Object.values(I))if(m.kind==='room')m.setFloat4Parameter('room',[house.IN,house.H,RING,PITCH]);
    party();glass();
  }
  // The mirror ball. One turn takes about two minutes and nothing ever blinks. With motion reduced it hangs still.
  let spin=.6,beat=0,seenNow=true;const by=()=>house?house.top-1.45-(cur.fan?1.5:.9):8;
  function party(){const on=cur.disco?({day:.55,sunset:.9,dusk:1.15}[cur.light])*(eye.inside?1:1.5):0,c=on?spin*.5:0;
    for(const m of Object.values(st.inst))if(m.kind==='room')m.setFloat4Parameter('disco',[on,spin,by(),0]);
    if(on&&cur.light!=='day'){const h=[.5+.5*Math.sin(spin*2),.5+.5*Math.sin(spin*2+4.2),.5+.5*Math.sin(spin*2+2.1)];st.inst.glow.setFloat3Parameter('tint',h.map((x,i)=>(.10+.34*x)*[1,.55,1][i]*(evening()?1:.45)));}}
  const dancing=()=>cur?.disco&&!calm.matches&&seenNow&&!document.hidden;
  new IntersectionObserver(e=>{seenNow=e.at(-1).isIntersecting;if(dancing())draw(2);}).observe(view3);document.addEventListener('visibilitychange',()=>{if(dancing())draw(2);});calm.addEventListener?.('change',()=>draw(2));
  function rebuild(){window.houseReady=false;ready=false;house=buildHouse({...cur,snow:cur.season==='winter',lamps:lamps()},eye.mode);st.setHouse(house);finishes();light();caption();draw(3);}
  function caption(){const c=$('cap');if(!c)return;const on=eye.mode==='above';c.hidden=!on;
    c.textContent=on?`About ${ACROSS[cur.size]} across inside, ${AREA[cur.size]} sq ft.`+(house.queen?' The bed is a queen, 5 ft by 6 ft 8 in.':house.loft?' The loft has about 6 ft of headroom at the railing.':''):'';}

  /* camera */
  const clamp=(x,a,b)=>Math.min(b,Math.max(a,x));
  const vfov=(h,a,cap)=>Math.min(cap,2*Math.atan(Math.tan(h*PI/360)/a)*180/PI);
  const top=()=>eye.mode==='above'?1.5:.62;
  function aim(){
    const a=W/H,R=house.R,up=house.H-8;let p,t,f;
    if(eye.inside){
      f=vfov(eye.fov,a,82);p=[eye.x*house.IN,4.75,eye.z*house.IN];
      const c=Math.cos(eye.pitch);t=[p[0]+Math.sin(eye.yaw)*c,p[1]+Math.sin(eye.pitch),p[2]+Math.cos(eye.yaw)*c];
    }else{
      f=a>=1?34:Math.min(62,vfov(38,a,62));const v=f*PI/360,h=Math.atan(Math.tan(v)*a),c=Math.cos(eye.lift),over=eye.mode==='above';
      const fit=over?Math.max((R+1.6)/Math.sin(h),(R+1.2)/Math.sin(v))*1.03:Math.max((R+(cur.style!=='empty'?3.1:1.4))/Math.sin(h),(R*.55+5.8+up*.6)/Math.sin(v))*(over?1.02:1.3),d=Math.min(130,fit*eye.dist);
      t=over?[0,2,0]:[0,4+R*.2+up*.6,0];p=[Math.sin(eye.orbit)*c*d,Math.max(hill(c*d,eye.orbit)+4,t[1]+Math.sin(eye.lift)*d),Math.cos(eye.orbit)*c*d];
      if(!over)t[1]+=d*Math.tan(f*(a>=1?.165:.115)*DEG)*clamp(1.35-eye.lift*1.1,.5,1);      // the house low in the picture, the far hills above it
    }
    st.cam.setProjectionFov(f,a,eye.inside?.1:1.5,30000,Filament.Camera$Fov.VERTICAL);st.cam.lookAt(p,t,[0,1,0]);
  }
  function stand(){
    ease=null;eye.vy=eye.vp=0;eye.dist=1;
    if(eye.mode==='in'){eye.x=-.25/(cur.size/2-THICK);eye.z=cur.style==='white'?.9:1+.3/(cur.size/2-THICK);eye.yaw=PI+(cur.style==='white'&&cur.size===32?.16:.02);eye.pitch=cur.style==='white'?.07:.13;eye.fov=W/H>1?98:70;}
    else if(eye.mode==='above'){eye.orbit=0;eye.lift=1.2;}else{eye.orbit=FIRST;eye.lift=cur&&cur.light!=='day'?.2:.27;}
    mood();rebuild();}
  function glide(to,ms){                                           // ease to a view, or jump when motion is reduced
    eye.vy=eye.vp=0;if(calm.matches){Object.assign(eye,to);ease=null;}else ease={from:Object.fromEntries(Object.keys(to).map(k=>[k,eye[k]])),to,t0:0,ms};draw(3);}
  const near=(from,to)=>from+((to-from+PI)%TAU+TAU)%TAU-PI;        // the short way round

  /* draw only when something changed, like the chess board */
  function draw(n=2){owed=Math.max(owed,n);if(!asked){asked=true;requestAnimationFrame(frame);}}
  function frame(now){
    asked=false;const dt=Math.min(50,now-last);last=now;
    const live=moving||Math.abs(eye.vy)+Math.abs(eye.vp)>1e-4||ease;
    if(live){
      if(!moving){if(eye.inside){eye.yaw+=eye.vy;eye.pitch=clamp(eye.pitch+eye.vp,-1.2,1.35);}else{eye.orbit+=eye.vy;eye.lift=clamp(eye.lift+eye.vp,-.02,top());}eye.vy*=.92;eye.vp*=.92;}
      if(ease){ease.t0||=now;const k=Math.min(1,(now-ease.t0)/ease.ms),q=k*k*(3-2*k);for(const n in ease.to)eye[n]=ease.from[n]+(ease.to[n]-ease.from[n])*q;if(k===1)ease=null;}
      owed=Math.max(owed,2);
    }
    if(dancing()&&ready){beat+=dt;if(beat<30&&!live&&owed<=0){draw(0);return;}spin+=beat*TAU/120000;beat=0;party();}   // 30 pictures a second are plenty for the ball
    aim();
    if(st.render(skipped>=6)){
      if(live&&run){const gap=now-drawn;gap>34?slow+=gap>90?2:1:quick++;if(slow>12&&slow>quick&&scale>.5){scale=Math.max(.5,scale*.8);slow=quick=0;resize();}if(quick>90)slow=quick=0;}   // slow device: draw fewer pixels
      run=!!live;drawn=now;skipped=0;owed=Math.max(0,owed-1);window.houseFrames=(window.houseFrames|0)+1;
      if(lit&&!shown&&ready){shown=true;reveal();}
      if(ready&&owed<=1||dancing()&&ready)window.houseReady=true;
    }else skipped++;
    if(owed>0)draw(owed);else if(dancing())draw(0);
  }
  function reveal(){const m=$('msg'),p=$('still');if(m)m.hidden=true;
    if(p){p.style.transition='opacity .5s';p.style.opacity=0;setTimeout(()=>{p.hidden=true;},550);}
    if(!calm.matches&&eye.mode==='out'&&!moving){eye.orbit=FIRST-.65;glide({orbit:FIRST},5000);}}
  function resize(){const w=view3.clientWidth,h=view3.clientHeight;if(!w||!h)return;const r=Math.min(devicePixelRatio||1,2)*scale,cw=Math.round(w*r),ch=Math.round(h*r);W=w;H=h;
    if(canvas.width!==cw||canvas.height!==ch){canvas.width=cw;canvas.height=ch;st.view.setViewport([0,0,cw,ch]);}if(house)draw(3);}

  /* touch, mouse, wheel, keys */
  const ptr=new Map();let gap=0;
  canvas.addEventListener('pointerdown',e=>{try{canvas.setPointerCapture(e.pointerId);}catch{}ptr.set(e.pointerId,[e.clientX,e.clientY]);moving=true;ease=null;eye.vy=eye.vp=0;gap=0;});
  const up=e=>{ptr.delete(e.pointerId);moving=ptr.size>0;gap=0;if(calm.matches)eye.vy=eye.vp=0;draw(3);};canvas.addEventListener('pointerup',up);canvas.addEventListener('pointercancel',up);
  const zoom=k=>{if(eye.inside)eye.fov=clamp(eye.fov*k,40,108);else eye.dist=clamp(eye.dist*k,.55,1.6);draw(3);};
  const tilt=(a,b)=>{if(eye.inside){eye.yaw+=a;eye.pitch=clamp(eye.pitch+b,-1.2,1.35);}else{eye.orbit+=a;eye.lift=clamp(eye.lift+b,-.02,top());}};
  canvas.addEventListener('pointermove',e=>{const o=ptr.get(e.pointerId);if(!o)return;const dx=e.clientX-o[0],dy=e.clientY-o[1];ptr.set(e.pointerId,[e.clientX,e.clientY]);
    if(ptr.size===2){const [a,b]=[...ptr.values()],g=Math.hypot(a[0]-b[0],a[1]-b[1]);if(gap)zoom(gap/g);gap=g;return;}
    const k=eye.inside?eye.fov/W*PI/180*1.1:.0062;eye.vy=dx*k*(eye.inside?1:-1);eye.vp=dy*k*(eye.inside?1:.7);tilt(eye.vy,eye.vp);draw(2);});
  canvas.addEventListener('wheel',e=>{e.preventDefault();ease=null;zoom(Math.exp(e.deltaY*.0012));},{passive:false});
  canvas.addEventListener('keydown',e=>{const k={ArrowLeft:[1,0],ArrowRight:[-1,0],ArrowUp:[0,1],ArrowDown:[0,-1]}[e.key];if(!k)return;e.preventDefault();ease=null;tilt(eye.inside?k[0]*.12:-k[0]*.14,k[1]*.08);draw(3);});
  canvas.addEventListener('webglcontextlost',e=>{e.preventDefault();window.houseFailed='context lost';fail('The 3D view stopped. Reload the page to bring it back.');});
  const bIn=$('inside'),bUp=$('above');
  function go(mode){eye.mode=mode;
    if(bIn){bIn.textContent=mode==='in'?'Step outside':'Step inside';bIn.setAttribute('aria-pressed',mode==='in');}
    if(bUp){bUp.textContent=mode==='above'?'Roof on':'Roof off';bUp.setAttribute('aria-pressed',mode==='above');}
    stand();}
  if(bIn)bIn.onclick=()=>go(eye.mode==='in'?'out':'in');
  if(bUp)bUp.onclick=()=>go(eye.mode==='above'?'out':'above');

  window.houseView={
    look(i,n){if(!house)return;const t=i/n*TAU;
      if(eye.mode==='out')glide({orbit:near(eye.orbit,t+.12),lift:.27},900);
      else if(eye.mode==='in'){                                    // stand back from a piece of wall that is right behind you
        let x=eye.x,z=eye.z;if(Math.hypot(Math.sin(t)-x,Math.cos(t)-z)<.95){x=-Math.sin(t)*.55;z=-Math.cos(t)*.55;}
        glide({x,z,yaw:near(eye.yaw,Math.atan2(Math.sin(t)-x,Math.cos(t)-z)),pitch:.02},900);}},
    picture(w=1200){try{if(!shown)return'';aim();st.render(true);const c=document.createElement('canvas'),k=Math.min(1,w/canvas.width);c.width=Math.round(canvas.width*k);c.height=Math.round(canvas.height*k);
      const x=c.getContext('2d');x.imageSmoothingQuality='high';x.drawImage(canvas,0,0,c.width,c.height);const d=x.getImageData(c.width>>1,c.height>>1,1,1).data;return d[3]?c.toDataURL('image/jpeg',.86):'';}catch{return'';}}};

  resize();
  cur={...window.houseState()};await place();cur=null;
  window.onHouseChange(async s=>{
    const was=cur;cur={...s};
    if(s.style==='white'&&!st.home)st.homeTex().then(()=>{if(cur.style==='white'){finishes();light();draw(3);}}).catch(()=>{st.home=0;});
    if(!was){stand();return;}
    const diff=(...k)=>k.some(k=>was[k]!==s[k]);
    if(diff('season','light')){const old=scene,ok=await place();if(!ok||scene===old&&keyOf(cur)!==scene)return;mood();rebuild();return;}
    if(diff('size','height','roof','wall','finish','open','crank','ceiling','fan','screen','disk','soffit','rafter','style','disco')){if(eye.inside&&diff('size','style')&&(s.style==='white'||was.style==='white')){stand();return;}if(diff('disco'))mood();rebuild();}
    else{finishes();if(was.interior!==s.interior){window.houseReady=ready=false;light();}draw(3);}});
  new ResizeObserver(resize).observe(view3);
  window.houseDebug={buildHouse,eye,st,draw,rebuild,look:LOOK,mood,stand,info:()=>({seen,bright,tris:st.house.reduce((a,m)=>a+m.tris,0),scale,W:canvas.width,H:canvas.height,mode:eye.mode})};
}
function fail(text){const m=$('msg'),p=$('still'),l=document.querySelector('.look'),c=$('cap');if(m){m.hidden=false;m.textContent=text;}if(p){p.hidden=false;p.style.opacity=1;}if(l)l.hidden=true;if(c)c.hidden=true;}
main().catch(e=>{console.error(e);window.houseFailed=String(e);fail('This is a still picture. The choices and prices still work.');});
}
})();
