(()=>{'use strict'; // own scope, so nothing here can replace the page's functions
// The 3D round house, drawn with Filament (the renderer behind Gabor Berenyi's chess board).
// 1 unit = 1 foot. The front door is at angle 0 (+z), angles run toward +x (right, seen from outside), the floor is y = 0.
{
const $=id=>document.getElementById(id),canvas=$('house'),view3=$('view');
const PI=Math.PI,TAU=PI*2,PITCH=7/12,OVER=.75,RING=2.1,THICK=.37,GROUND=-1.9;
const RAFTERS={16:20,20:24,24:28,32:36},ACROSS={16:'15 ft 3 in',20:'19 ft 3 in',24:'23 ft 3 in',32:'31 ft 3 in'},AREA={16:183,20:291,24:425,32:767};
const SUN_E=.82,sunAt=t=>[Math.sin(t)*Math.cos(SUN_E),Math.sin(SUN_E),Math.cos(t)*Math.cos(SUN_E)];
const SUN_IN=2.42,SUN_OUT=1.35,SUN=sunAt(SUN_IN);                   // 47 degrees up: behind the house for the room, beside it for the outside
const lin=s=>[1,3,5].map(i=>{const v=parseInt(s.slice(i,i+2),16)/255;return v<=.04045?v/12.92:((v+.055)/1.055)**2.4;});
const TEX=['maple','birch','floor','cedar','sapele','panel','deck','steel','ground','rug'],MATS=['room','out','glass','sky','land','blob'];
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
  const eave=IN,y=r=>H+(IN-r)*PITCH,ny=1/Math.hypot(1,PITCH),liner=s.ceiling==='liner',top=y(RING),rh=s.rafter?.5:.38;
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
    if(s.evening){const ly=s.fan?fy-.42:s.disk?lo-.28:fy-.1;if(!s.fan&&!s.disk){b.box('hoopC',[0,lo+.12,0],[RING-.12,0,0],[0,.1,0],[0,0,.1],col(CEIL,1));b.tube('blackIn',[0,0,0],.02,.02,ly+.25,lo+.1,col(CEIL));}
      b.lathe('lamp',[0,ly,0],[[0,-.3],[.2,-.24],[.3,-.06],[.27,.12],[.14,.24],[0,.26]],[1,0,.5,1],20);}
  }
  for(const k of [.32,.68]){const i=Math.min(1,open.length-1),nx=open[(i+1)%open.length],g=open.length>2?(open[i].t+nx.t)/2+(k-.5)*.9:1.6+k;      // wall sockets
    if(open.some(o=>Math.abs(((g-o.t)%TAU+TAU*1.5)%TAU-PI)<o.h+.5/R))continue;
    const D=pol(g,1,0),T=norm(pol(g+PI/2,1,0));b.box('blackIn',[D[0]*(IN-.02),1.25,D[2]*(IN-.02)],T.map(x=>x*.115),[0,.19,0],D.map(x=>x*.03),col(SIDE));}
  // Floor.
  {const n=72,rr=[0,.25,.5,.75,.88,.95,1].map(x=>x*(IN+.02));for(let j=0;j<6;j++)for(let i=0;i<n;i++){const a=i/n*TAU,e=(i+1)/n*TAU,q=[[a,rr[j+1]],[e,rr[j+1]],[e,rr[j]],[a,rr[j]]],P=q.map(([t,r])=>pol(t,r,0));
    b.quad('floor',P,[0,1,0],P.map(p=>[p[0],p[2]]),q.map(([t,r])=>col(FLOOR,.62+.38*Math.min(1,(IN-r)/1.3)**.7)));}}

  let queen=false;if(s.furnished)queen=furnish(b,open,R,IN);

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
  const D=s.furnished?R+3:R;
  if(s.furnished){
    for(let x=-D;x<D;x+=.5){const z=Math.sqrt(Math.max(0,(D-.25)**2-(x+.25)**2)),q=Math.sqrt(Math.max(0,(R-.2)**2-(x+.25)**2)),k=(Math.abs(Math.round(x*2))*13%7)/7;
      const run=(z0,z1)=>{if(z1-z0>.05)b.box('deck',[x+.25,-.42,(z0+z1)/2],[.235,0,0],[0,.06,0],[0,0,(z1-z0)/2],(k=>[1,0,.35+k*.3,1])(k));};
      if(q>.1){run(q,z);run(-z,-q);}else run(-z,z);}
    b.bend('deck',D-.52,D+.04,0,TAU,-.98,-.34,[.9,0,.4,1]);
    for(let i=0;i<16;i++){const t=(i+.5)/16*TAU;b.box('deck',pol(t,D-.5,-1.4),[.18,0,0],[0,.6,0],[0,0,.18],[.7,0,.3,1]);}
    for(let i=0;i<2;i++)b.box('deck',[0,-.86-i*.48,D+.45+i*.95],[3,0,0],[0,.07,0],[0,0,.5],[1,0,.5,1]);
    for(const q of [-2.8,2.8])b.box('deck',[q,-1.35,D+.9],[.08,0,0],[0,.45,0],[0,0,1],[.8,0,.4,1]);
  }
  if(!inside)grass(b,D,s.furnished);
  return{batch:b,open,R,IN,N,top,H,queen};
}
function grass(b,D,steps){                                         // real blades close to the house, the picture takes over farther out
  const rs=(s=>()=>(s=(s*16807)%2147483647)/2147483647)(4242),up=[0,1,0];
  for(let i=0;i<1500;i++){const t=rs()*TAU,r=D+.5+34*rs()**1.5,x=Math.sin(t)*r,z=Math.cos(t)*r;if(steps&&Math.abs(x)<4&&z>0&&r<D+4)continue;
    const g=.55+rs()*.6,tone=.2+rs()*.6,m=rs()<.16?'blade2':'blade1';
    for(let j=0;j<5;j++){const a=rs()*TAU,d=rs()*.5,h=(.3+rs()*.55)*g,p=[x+Math.sin(a)*d,GROUND-.03,z+Math.cos(a)*d],q=[Math.sin(a*3+j)*.028,0,Math.cos(a*3+j)*.028],lean=[(rs()-.5)*.5*h,h,(rs()-.5)*.5*h];
      b.tri(m,[[p[0]-q[0],p[1],p[2]-q[2]],[p[0]+q[0],p[1],p[2]+q[2]],[p[0]+lean[0],p[1]+h,p[2]+lean[2]]],[up,up,up],[[0,0],[1,0],[.5,1]],[[.55,0,tone,1],[.55,0,tone,1],[1,0,tone+.15,1]]);}}
}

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

/* ---------- Filament ---------- */
function half(f){const o=new Uint16Array(f.length),v=new Float32Array(1),i=new Int32Array(v.buffer);
  for(let k=0;k<f.length;k++){v[0]=Math.min(60000,f[k]);const x=i[0],e=(x>>23&255)-112;o[k]=e<=0?0:e>30?0x7bff:(x>>16&0x8000)|e<<10|x>>13&0x3ff;}return o;}
class Stage{
  async load(progress){
    if(!window.Filament)throw new Error('3D engine is missing');if(!document.createElement('canvas').getContext('webgl2'))throw new Error('no WebGL 2');
    const files=[...MATS.map(m=>`mat/${m}.filamat`),'tex/sky.ktx'],names=[...TEX,'far'],part={};let engine=0,done=0;
    const tell=()=>progress(Math.min(.99,engine*.45+done/names.length*.55));
    const init=new Promise((ok,no)=>{const bad=e=>{const t=String(e.reason?.message||e.reason||e.message||'');if(/abort|wasm|webgl/i.test(t))no(new Error(t.slice(0,120)));};   // the engine only complains to the page when it can't start
      addEventListener('unhandledrejection',bad);addEventListener('error',bad);setTimeout(()=>no(new Error('3D engine did not load')),60000);Filament.init(files,()=>{engine=1;tell();ok();});});
    const pics={};await Promise.all([init,...names.map(async n=>{pics[n]=await this.picture(n);done++;tell();})]);
    this.pics=pics;
  }
  async picture(n){const im=new Image();im.src=`tex/${n}.jpg`;await im.decode();if(n==='far'||n==='pano')(this.kept??={})[n]=im;return im;}
  start(){
    const F=Filament,opts={antialias:false,powerPreference:'high-performance'};
    const e=this.engine=F.Engine.create(canvas,opts);this.gl=canvas.getContext('webgl2');
    this.scene=e.createScene();this.view=e.createView();this.renderer=e.createRenderer();this.swap=e.createSwapChain();
    this.cam=e.createCamera(F.EntityManager.get().create());this.view.setCamera(this.cam);this.view.setScene(this.scene);
    this.cam.setExposureDirect?this.cam.setExposureDirect(1):this.cam.setExposure(1,1.2,100);
    this.small=Math.min(screen.width,screen.height)<700;
    this.sam=(rep=true,mip=true)=>{const s=new F.TextureSampler(mip?F.MinFilter.LINEAR_MIPMAP_LINEAR:F.MinFilter.LINEAR,F.MagFilter.LINEAR,rep?F.WrapMode.REPEAT:F.WrapMode.CLAMP_TO_EDGE);s.setAnisotropy(8);return s;};
    this.tex={};this.mean={};
    for(const [n,im] of Object.entries(this.pics))this.upload(n,im);
    this.tex.plain=this.image(new Uint8Array(16).fill(255),2,2,F.Texture$InternalFormat.SRGB8_A8,F.PixelDataType.UBYTE,true);this.mean.plain=[1,1,1];this.pics=null;
    this.mat=Object.fromEntries(MATS.map(m=>[m,e.createMaterial(`mat/${m}.filamat`)]));
    this.ibl=e.createIblFromKtx1('tex/sky.ktx');this.scene.setIndirectLight(this.ibl);
    this.sun=F.EntityManager.get().create();
    F.LightManager.Builder(F.LightManager$Type.DIRECTIONAL).color([1,.93,.82]).intensity(4).direction(sunAt(SUN_OUT).map(x=>-x)).castShadows(true).build(e,this.sun);this.scene.addEntity(this.sun);
    this.view.setMultiSampleAntiAliasingOptions({enabled:true,sampleCount:4});this.view.setAntiAliasing(F.View$AntiAliasing.FXAA);
    this.view.setShadowType?.(F.View$ShadowType.DPCF);
    this.instances();this.surroundings();this.house=[];
  }
  upload(n,im){
    let w=im.naturalWidth,h=im.naturalHeight;if(this.small&&w>=2048&&(this.gl.getParameter(this.gl.MAX_TEXTURE_SIZE)<4096||navigator.deviceMemory<4)){w/=2;h/=2;}
    const c=document.createElement('canvas');c.width=w;c.height=h;const x=c.getContext('2d',{willReadFrequently:true});x.drawImage(im,0,0,w,h);const d=x.getImageData(0,0,w,h).data;c.width=c.height=0;
    let r=0,g=0,b=0,k=0;const L=v=>(v/255)**2.2;for(let i=0;i<d.length;i+=4*997){r+=L(d[i]);g+=L(d[i+1]);b+=L(d[i+2]);k++;}this.mean[n]=[r/k,g/k,b/k];
    this.tex[n]=this.image(new Uint8Array(d.buffer),w,h,Filament.Texture$InternalFormat.SRGB8_A8,Filament.PixelDataType.UBYTE,true);
  }
  // The far forest stands behind the house, the near one is what you see through the windows. The near one loads on the first step inside.
  async backdrop(n){
    this.want=n;if(!this.tex[n]){const im=this.kept?.[n]||await this.picture(n).catch(()=>null);if(!im)return;if(!this.tex[n])this.upload(n,im);}
    if(this.want!==n)return;
    for(const m of this.mirrors)m.setTextureParameter('pano',this.tex[n],this.wrap);
    const other=n==='far'?'pano':'far';if(this.small&&this.tex[other]){this.engine.destroyTexture(this.tex[other]);delete this.tex[other];}
  }
  image(data,w,h,fmt,type,mips){const F=Filament,e=this.engine,levels=mips?Math.floor(Math.log2(Math.max(w,h)))+1:1;
    const t=F.Texture.Builder().width(w).height(h).levels(levels).sampler(F.Texture$Sampler.SAMPLER_2D).format(fmt).build(e);
    t.setImage(e,0,F.PixelBuffer(data,F.PixelDataFormat.RGBA,type));if(mips)t.generateMipmaps(e);return t;}
  instances(){
    const wrap=this.wrap=this.sam(),I=this.inst={};this.mirrors=[];
    const room=(n,tex,tile,look,tint=[1,1,1])=>{const m=I[n]=this.mat.room.createInstance();m.setTextureParameter('wood',this.tex[tex],wrap);m.setFloat2Parameter('tile',tile);m.setFloat4Parameter('look',look);m.setFloat3Parameter('tint',tint);m.kind='room';return m;};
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
    for(const n of ['pane','dome','disk','mesh']){const m=I[n]=this.mat.glass.createInstance();m.setFloat4Parameter('tint',[.5,.6,.6,.05]);m.setFloat4Parameter('look',[1,0,0,0]);m.setFloatParameter('spin',.5+SUN_OUT/TAU);this.mirrors.push(m);}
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
    this.scene.addEntity(ent);return{ent,vb,ib,tris:n/3};
  }
  surroundings(){
    const b=new Batch(),C=[0,4.1,0],Rs=150,w=[1,0,.5,1],pt=(t,f)=>{const d=[Math.sin(t)*Math.sin(f),Math.cos(f),Math.cos(t)*Math.sin(f)],g=95/Math.max(1e-3,Math.sin(f)),s=d[1]<-1e-3?Math.min(g,(GROUND-.03-C[1])/d[1]):Math.min(g,Rs);return d.map((x,i)=>C[i]+x*s);};
    const fs=[];for(let i=0;i<=20;i++)fs.push(i/20*PI/2);for(let i=1;i<=28;i++)fs.push(PI/2+(i/28)**1.7*PI/2);
    for(let j=0;j<fs.length-1;j++)for(let i=0;i<72;i++){const a=i/72*TAU,e=(i+1)/72*TAU;b.quad('sky',[pt(a,fs[j]),pt(e,fs[j]),pt(e,fs[j+1]),pt(a,fs[j+1])],[0,1,0],[[0,0],[1,0],[1,1],[0,1]],w);}
    const m=this.inst.sky=this.mat.sky.createInstance();this.mirrors.push(m);m.setFloatParameter('spin',.5+SUN_OUT/TAU);for(const q of this.mirrors)q.setTextureParameter('pano',this.tex.far,this.wrap);
    this.skyMesh=this.mesh(b.by.get('sky'),m,{cast:false,receive:false,cull:false,priority:7});
    const g=new Batch();for(let j=0;j<9;j++)for(let i=0;i<48;i++){const a=i/48*TAU,e=(i+1)/48*TAU,r0=j*14,r1=r0+14,P=[pol(a,r1,GROUND),pol(e,r1,GROUND),pol(e,r0,GROUND),pol(a,r0,GROUND)];g.quad('l',P,[0,1,0],P.map(p=>[p[0],p[2]]),w);}
    const l=this.inst.land=this.mat.land.createInstance();l.setTextureParameter('wood',this.tex.ground,this.sam());l.setFloat3Parameter('tint',[.62,.62,.62]);l.setFloat2Parameter('fade',[24,46]);
    this.landMesh=this.mesh(g.by.get('l'),l,{cast:false});
  }
  drop(list){const e=this.engine;for(const o of list){this.scene.remove(o.ent);e.destroyEntity(o.ent);e.destroyVertexBuffer(o.vb);e.destroyIndexBuffer(o.ib);}}
  setHouse(h){const old=this.house;this.house=[];const clear=new Set(['pane','dome','blob','disk','mesh','lamp']),flat=new Set(['seam','blade1','blade2','rug']);
    for(const [m,b] of h.batch.by){this.house.push(this.mesh(b,this.inst[m],{cast:!clear.has(m)&&!flat.has(m),receive:!clear.has(m),priority:m==='blob'?4:clear.has(m)?5:4}));}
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
  // beginFrame says no while the graphics chip is still busy with the last picture. Then nothing is drawn and the caller has to ask again.
  render(force){const ok=this.renderer.beginFrame(this.swap)||force;if(ok){this.renderer.renderView(this.view);this.renderer.endFrame();}this.engine.execute();return ok;}
}

/* ---------- looks ---------- */
const IN_TONE={map:'FILMIC',exposure:.2,contrast:1.03,saturation:1.04,warm:.03,bloom:.10},OUT_TONE={map:'FILMIC',exposure:.2,contrast:1.05,saturation:1.04,warm:.02,bloom:.06};
const LOOK={
  day:{in:{gain:3.05,view:4.2,sun:4.2,ibl:1.4,tone:IN_TONE},out:{gain:.55,view:1.5,sun:2.9,ibl:1.0,tone:OUT_TONE},above:{gain:1.9,view:1.5,sun:2.6,ibl:1.2,tone:OUT_TONE}},
  evening:{in:{gain:1.25,view:.13,sun:0,ibl:.10,tone:{map:'FILMIC',exposure:.25,contrast:1.02,saturation:1.02,warm:.02,bloom:.12}},
       out:{gain:1.7,view:.55,sun:0,ibl:.62,tone:{map:'FILMIC',exposure:.35,contrast:1.03,saturation:1.04,warm:0,bloom:.2}},
       above:{gain:1.15,view:.4,sun:0,ibl:.4,tone:{map:'FILMIC',exposure:.35,contrast:1.03,saturation:1.04,warm:0,bloom:.12}}}};

/* ---------- camera ---------- */
const FIRST=.45;
const eye={mode:'out',yaw:0,pitch:0,fov:0,x:0,z:0,orbit:FIRST,lift:.17,dist:1,vy:0,vp:0,get inside(){return this.mode==='in';}};
async function main(){
  const say=(t,show=true)=>{const m=$('msg');if(m&&!window.houseFailed){m.textContent=t;m.hidden=!show;}};
  say('Loading the 3D view');
  const st=new Stage();await st.load(f=>say(`Loading the 3D view, ${Math.round(f*100)}%`));
  await new Promise(r=>window.onHouseChange?r():addEventListener('house-state',r,{once:true}));
  st.start();
  let cur=null,house=null,job=0,worker=null,W=1,H=1,scale=1,asked=false,owed=0,last=0,slow=0,quick=0,moving=false,skipped=0,lit=false,shown=false,ready=false,ease=null,bright=1,seen=0,run=false,drawn=0;const BASE=.35;
  const evening=()=>!!cur.evening,look=()=>LOOK[evening()?'evening':'day'][eye.mode];
  // Like a camera, open up a little in a dim room and close down in a bright one.
  const expose=()=>{const g=look().gain*(eye.inside&&!evening()?bright:1);for(const m of Object.values(st.inst))if(m.kind==='room')m.setFloatParameter('gain',g);};
  const newLight=r=>{let a=0,n=0;for(let i=0;i<r.light.length*.5;i+=52){a+=r.light[i]*.3+r.light[i+1]*.6+r.light[i+2]*.1;n++;}seen=a/n;bright=Math.min(1.9,Math.max(.7,(BASE/seen)**.75));expose();st.setLight(r);lit=true;ready=true;draw(4);};
  try{worker=new Worker('light.js');worker.onmessage=e=>{if(e.data.id===job)newLight(e.data);};worker.onerror=()=>{worker=null;light();};}catch{worker=null;}
  const rafterTint=()=>cur.ceiling==='maple'?[1.9,3.7,2.9]:[3.0,3.8,3.9];
  function lightInput(){
    const L=look(),mul=(a,b)=>a.map((x,i)=>x*b[i]),m=Object.fromEntries(Object.entries(st.mean).map(([k,c])=>{const g=c[0]*.3+c[1]*.6+c[2]*.1;return[k,c.map(x=>x*.55+g*.45)];})),wall=m[cur.interior==='maple'?'maple':'birch'],ceil=cur.ceiling==='liner'?[.66,.63,.57]:m[cur.ceiling];
    return{R:house.IN,H:house.H,Rr:RING,P:PITCH,ribs:house.N,sun:SUN,sunPower:LOOK.day.in.sun*.62,view:(evening()?.21:2.9)/L.gain,glint:evening()?1:2.6,open:house.open.map(({t,w,y0,y1,glass,door})=>({t,w:door&&(t||!eye.inside)?w-.8:w-.3,y0:y0+.15,y1:y1-.15,glass})),
      alb:{floor:m.floor,wall,ceil,ring:m.birch,rafter:mul(m.sapele,rafterTint())}};}
  function light(){const id=++job,msg={id,house:lightInput(),mode:evening()?'evening':'day'};
    if(worker)worker.postMessage(msg);else newLight(roomLight(msg.house,msg.mode));}
  function mood(){
    const L=look(),I=st.inst,ev=evening();expose();
    const spin=.5+(eye.mode==='out'?SUN_OUT:eye.mode==='in'?SUN_IN-2.3:SUN_IN)/TAU;                                       // lit trees in front of the windows
    for(const m of st.mirrors){m.setFloat4Parameter('tone',[L.view,L.view,L.view,1]);m.setFloat4Parameter('dusk',[ev?1:0,0,0,0]);m.setFloatParameter('spin',spin);}
    const lm=st.engine.getLightManager?.();if(lm){const i=lm.getInstance(st.sun);lm.setIntensity(i,L.sun);lm.setDirection(i,sunAt(eye.mode==='out'?SUN_OUT:SUN_IN).map(x=>-x));}
    st.ibl.setIntensity(L.ibl);st.tone(L.tone);glass();
    st.backdrop(eye.inside?'pano':'far').then(()=>draw(3));
  }
  function glass(){                                                // clear from inside, dark and mirroring from outside by day
    const I=st.inst,ev=evening(),out=!eye.inside,g=(m,t,l)=>{m.setFloat4Parameter('tint',t);m.setFloat4Parameter('look',l);};
    if(out)g(I.pane,ev?[.02,.022,.022,.12]:[.018,.024,.022,.86],[ev?.8:2.6,0,0,0]);else g(I.pane,[.5,.6,.55,.03],[ev?1.4:.3,0,0,0]);
    const t=cur.tint?[.10,.085,.07,.62]:[.62,.68,.70,out?.42:.10];if(ev)for(const i of [0,1,2])t[i]*=out?.22:.05;
    g(I.dome,t,ev&&out?[.4,.10,.065,.03]:[out?1.2:.3,0,0,0]);
    g(I.disk,[.55,.68,.64,.12],[.8,0,0,0]);g(I.mesh,[.05,.05,.05,.38],[0,0,0,0]);
  }
  function finishes(){
    const s=cur,I=st.inst;
    st.roomLook('wallIn',s.interior==='maple'?'maple':'birch',s.interior==='maple'?[1.10,1.03,1.0]:[1.02,1,.97]);
    if(s.ceiling==='liner')st.roomLook('ceil','plain',[.66,.63,.57],[.7,.35,0,house.N]);else st.roomLook('ceil',s.ceiling,s.ceiling==='maple'?[1.36,1.24,1.16]:[1.2,1.14,1.06],[.5,.1,.2,house.N]);
    I.rafter.setFloat3Parameter('tint',rafterTint());I.floor.setFloat4Parameter('look',[.2,eye.mode==='above'?.06:.55,.3,0]);
    I.vinyl.setFloat3Parameter('tint',lin((s.wall==='duro'?ROOF_COLORS[s.duroColor]:WALL_COLORS[s.wallColor])||'#f0efe9').map((x,i,c)=>x*.78+.2*(c[0]*.3+c[1]*.6+c[2]*.1)));I.membrane.setFloat3Parameter('tint',lin(ROOF_COLORS[s.roofColor]||'#565b5e').map((x,i)=>x**1.27*[1.07,1,.93][i]));
    I.soffit.setFloat3Parameter('tint',s.soffit&&s.roof==='metal'?[.5,.5,.5]:[.8,.75,.7]);
    for(const m of Object.values(I))if(m.kind==='room')m.setFloat4Parameter('room',[house.IN,house.H,RING,PITCH]);
    glass();
  }
  function rebuild(){window.houseReady=false;ready=false;house=buildHouse(cur,eye.mode);st.setHouse(house);finishes();light();st.inst.land.setFloat2Parameter('fade',eye.inside?[house.R+3,house.R+13]:[56,92]);caption();draw(3);}
  function caption(){const c=$('cap');if(!c)return;const on=eye.mode==='above';c.hidden=!on;
    c.textContent=on?`About ${ACROSS[cur.size]} across inside, ${AREA[cur.size]} sq ft.`+(house.queen?' The bed is a queen, 5 ft by 6 ft 8 in.':''):'';}

  /* camera */
  const clamp=(x,a,b)=>Math.min(b,Math.max(a,x));
  const vfov=(h,a,cap)=>Math.min(cap,2*Math.atan(Math.tan(h*PI/360)/a)*180/PI);
  const top=()=>eye.mode==='above'?1.5:1.2;
  function aim(){
    const a=W/H,R=house.R,up=house.H-8;let p,t,f;
    if(eye.inside){
      f=vfov(eye.fov,a,82);p=[eye.x*house.IN,4.75,eye.z*house.IN];
      const c=Math.cos(eye.pitch);t=[p[0]+Math.sin(eye.yaw)*c,p[1]+Math.sin(eye.pitch),p[2]+Math.cos(eye.yaw)*c];
    }else{
      f=a>=1?30:Math.min(58,vfov(34,a,58));const v=f*PI/360,h=Math.atan(Math.tan(v)*a),c=Math.cos(eye.lift),over=eye.mode==='above';
      const fit=over?Math.max((R+1.6)/Math.sin(h),(R+1.2)/Math.sin(v))*1.03:Math.max((R+(cur.furnished?3.1:1.4))/Math.sin(h),(R*.55+5.8+up*.6)/Math.sin(v))*1.02,d=Math.min(88,fit*eye.dist);
      t=over?[0,2,0]:[0,2.7+R*.16+up*.6,0];p=[Math.sin(eye.orbit)*c*d,Math.max(GROUND+1.2,t[1]+Math.sin(eye.lift)*d),Math.cos(eye.orbit)*c*d];
    }
    st.cam.setProjectionFov(f,a,eye.inside?.08:1,500,Filament.Camera$Fov.VERTICAL);st.cam.lookAt(p,t,[0,1,0]);
  }
  function stand(){
    ease=null;eye.vy=eye.vp=0;eye.dist=1;
    if(eye.mode==='in'){eye.x=-.25/(cur.size/2-THICK);eye.z=1+.3/(cur.size/2-THICK);eye.yaw=PI+.02;eye.pitch=.13;eye.fov=W/H>1?98:70;}
    else if(eye.mode==='above'){eye.orbit=0;eye.lift=1.2;}else{eye.orbit=FIRST;eye.lift=.17;}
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
    aim();
    if(st.render(skipped>=6)){
      if(live&&run){const gap=now-drawn;gap>34?slow+=gap>90?2:1:quick++;if(slow>12&&slow>quick&&scale>.5){scale=Math.max(.5,scale*.8);slow=quick=0;resize();}if(quick>90)slow=quick=0;}   // slow device: draw fewer pixels
      run=!!live;drawn=now;skipped=0;owed--;window.houseFrames=(window.houseFrames|0)+1;
      if(lit&&!shown&&ready){shown=true;reveal();}
      if(ready&&owed<=1)window.houseReady=true;
    }else skipped++;
    if(owed>0)draw(owed);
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
  const bIn=$('inside'),bUp=$('above'),bEv=$('evening');
  function go(mode){eye.mode=mode;
    if(bIn){bIn.textContent=mode==='in'?'Step outside':'Step inside';bIn.setAttribute('aria-pressed',mode==='in');}
    if(bUp){bUp.textContent=mode==='above'?'Roof on':'Roof off';bUp.setAttribute('aria-pressed',mode==='above');}
    stand();}
  if(bIn)bIn.onclick=()=>go(eye.mode==='in'?'out':'in');
  if(bUp)bUp.onclick=()=>go(eye.mode==='above'?'out':'above');
  if(bEv)bEv.onclick=()=>window.setHouse?.({evening:!cur.evening});

  window.houseView={
    look(i,n){if(!house)return;const t=i/n*TAU;
      if(eye.mode==='out')glide({orbit:near(eye.orbit,t+.12),lift:.17},900);
      else if(eye.mode==='in'){                                    // stand back from a piece of wall that is right behind you
        let x=eye.x,z=eye.z;if(Math.hypot(Math.sin(t)-x,Math.cos(t)-z)<.95){x=-Math.sin(t)*.55;z=-Math.cos(t)*.55;}
        glide({x,z,yaw:near(eye.yaw,Math.atan2(Math.sin(t)-x,Math.cos(t)-z)),pitch:.02},900);}},
    picture(w=1200){try{if(!shown)return'';aim();st.render(true);const c=document.createElement('canvas'),k=Math.min(1,w/canvas.width);c.width=Math.round(canvas.width*k);c.height=Math.round(canvas.height*k);
      const x=c.getContext('2d');x.imageSmoothingQuality='high';x.drawImage(canvas,0,0,c.width,c.height);const d=x.getImageData(c.width>>1,c.height>>1,1,1).data;return d[3]?c.toDataURL('image/jpeg',.86):'';}catch{return'';}}};

  resize();
  window.onHouseChange(s=>{const was=cur;cur={...s};if(bEv){bEv.textContent=s.evening?'Daylight':'Evening';bEv.setAttribute('aria-pressed',!!s.evening);}
    if(!was){stand();return;}
    const shape=['size','height','roof','wall','finish','open','crank','ceiling','fan','screen','disk','soffit','rafter','furnished','evening'].some(k=>was[k]!==s[k]);
    if(was.evening!==s.evening)mood();
    
    if(shape)rebuild();else{finishes();if(was.interior!==s.interior){window.houseReady=ready=false;light();}draw(3);}});
  new ResizeObserver(resize).observe(view3);
  window.houseDebug={eye,st,draw,rebuild,look:LOOK,mood,stand,info:()=>({seen,bright,tris:st.house.reduce((a,m)=>a+m.tris,0),scale,W:canvas.width,H:canvas.height,mode:eye.mode})};
}
function fail(text){const m=$('msg'),p=$('still'),l=document.querySelector('.look'),c=$('cap');if(m){m.hidden=false;m.textContent=text;}if(p){p.hidden=false;p.style.opacity=1;}if(l)l.hidden=true;if(c)c.hidden=true;}
main().catch(e=>{console.error(e);window.houseFailed=String(e);fail('This is a still picture. The choices and prices still work.');});
}
})();
