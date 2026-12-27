// Daylight for a round room, worked out in the page for whatever house is picked.
// The room (floor, wall, cone ceiling, skylight ring) has no inner corners, so every spot sees every
// other one. Light from each window, the door and the skylight is added directly, then bounced six times.
function roomLight(h){
  const TAU=Math.PI*2;
  // h: R inner radius, H wall height, Rr ring radius, P pitch, open:[{t,w,y0,y1,door}], alb:{floor,wall,ceil,ring}, sun:[x,y,z]
  const {R,H,Rr,P}=h,top=H+(R-Rr)*P,cn=Math.hypot(1,P);
  const at=(k,t,a)=>{const s=Math.sin(a),c=Math.cos(a);
    if(k===0)return[s*t*R,0,c*t*R,0,1,0];
    if(k===1)return[s*R,t*H,c*R,-s,0,-c];
    const r=R-(R-Rr)*t;return[s*r,H+(R-r)*P,c*r,-s*P/cn,-1/cn,-c*P/cn];};
  // What comes in through the glass: a table with 48 directions around and 6 heights, taken from the scenery itself.
  const EL=[-27,-9,-.5,7.5,20,44].map(d=>d*Math.PI/180),low=h.sun[1]<.3;
  const sky=(t,e)=>{let k=0;while(k<4&&e>EL[k+1])k++;const f=Math.max(0,Math.min(1,(e-EL[k])/(EL[k+1]-EL[k]))),x=(((t/TAU*48-.5)%48)+48)%48,i=Math.floor(x),g=x-i,j=(i+1)%48,A=h.env[k],B=h.env[k+1];
    return[0,1,2].map(c=>(A[i][c]*(1-g)+A[j][c]*g)*(1-f)+(B[i][c]*(1-g)+B[j][c]*g)*f);};
  // Averaged over the third of the horizon one opening can see.
  const facing=t=>EL.map(e=>{const s=[0,0,0];let w=0;for(let k=-4;k<=4;k++){const c=Math.cos(k*.26),v=sky(t+k*.26,e);w+=c;for(let q=0;q<3;q++)s[q]+=v[q]*c;}return s.map(x=>x/w);});
  const dome=h.top.map(x=>x*1.15);

  // One opening at angle 0, one skylight: light on every spot, then turned and added per opening.
  const W=384,V=48;
  const patchLight=(w,y0,y1,glass,t)=>{
    const F=facing(t),out=e=>{let k=0;while(k<4&&e>EL[k+1])k++;const f=Math.max(0,Math.min(1,(e-EL[k])/(EL[k+1]-EL[k])));return[F[k][0]*(1-f)+F[k+1][0]*f,F[k][1]*(1-f)+F[k+1][1]*f,F[k][2]*(1-f)+F[k+1][2]*f];};
    const m=new Float32Array(W*V*3*3),nx=5,ny=Math.max(3,Math.round((y1-y0)/.7)),dA=w*(y1-y0)/nx/ny,q=[];
    for(let i=0;i<nx;i++)for(let j=0;j<ny;j++)q.push([((i+.5)/nx-.5)*w,y0+(j+.5)/ny*(y1-y0)]);
    const z0=Math.sqrt(R*R-w*w/4);let o=0;
    for(let k=0;k<3;k++)for(let v=0;v<V;v++)for(let u=0;u<W;u++,o+=3){
      const p=at(k,(v+.5)/V,(u+.5)/W*TAU);let r=0,g=0,b=0;
      for(const [x,y] of q){const dx=x-p[0],dy=y-p[1],dz=z0-p[2],d2=dx*dx+dy*dy+dz*dz+.02,d=Math.sqrt(d2);
        const c1=(dx*p[3]+dy*p[4]+dz*p[5])/d,c2=dz/d;if(c1<=0||c2<=0)continue;
        const f=c1*c2*dA/(d2+dA*.32)*glass,L=out(dy/d);r+=L[0]*f;g+=L[1]*f;b+=L[2]*f;}
      m[o]=r;m[o+1]=g;m[o+2]=b;}
    return m;};
  const direct=new Float32Array(W*V*3*3);
  for(const s of h.open){const m=patchLight(s.w,s.y0,s.y1,s.glass,s.t),sh=Math.round(s.t/TAU*W);
    for(let r=0;r<V*3;r++)for(let u=0;u<W;u++){const a=(r*W+u)*3,b=(r*W+((u-sh)%W+W)%W)*3;direct[a]+=m[b];direct[a+1]+=m[b+1];direct[a+2]+=m[b+2];}}
  {const n1=4,n2=14,q=[];for(let i=0;i<n1;i++)for(let j=0;j<n2;j++){const r=Rr*Math.sqrt((i+.5)/n1),a=(j+i*.5)/n2*TAU;q.push([Math.sin(a)*r,Math.cos(a)*r]);}
   const dA=Math.PI*Rr*Rr/q.length;
   for(let k=0;k<3;k++)for(let v=0;v<V;v++){const p=at(k,(v+.5)/V,0);let f=0;
     for(const [x,z] of q){const dx=x-p[0],dy=top-p[1],dz=z-p[2],d2=dx*dx+dy*dy+dz*dz+.02,d=Math.sqrt(d2),c1=(dx*p[3]+dy*p[4]+dz*p[5])/d,c2=dy/d;if(c1>0&&c2>0)f+=c1*c2*dA/(d2+dA*.32);}
     let lamp=[0,0,0];
     if(h.lamp){let L=0;const N=[p[3],p[4],p[5]];
       if(h.cans)for(const f of R>14?[.74,.44]:[.66])for(let q=0;q<14;q++){const r=R*f,a=(q+.5)/14*TAU,y=H+(R-r)*P-.05,dx=Math.sin(a)*r-p[0],dy=y-p[1],dz=Math.cos(a)*r-p[2],d2=dx*dx+dy*dy+dz*dz,d=Math.sqrt(d2),c=Math.max(0,(dx*N[0]+dy*N[1]+dz*N[2])/d);L+=R*R*(R>14?.62:1.0)/14*c*Math.max(0,dy/d)**1.2/(d2+1);}
       else{const y=top-1.7,dy=y-p[1],d2=p[0]*p[0]+dy*dy+p[2]*p[2],d=Math.sqrt(d2);L=R*R*.42*Math.max(0,(-p[0]*N[0]+dy*N[1]-p[2]*N[2])/d)/(d2+1);}
       lamp=(h.cans?[1,.80,.58]:[1,.70,.42]).map(x=>x*L*h.lamp);}
     for(let u=0;u<W;u++){const a=((k*V+v)*W+u)*3;for(let c=0;c<3;c++)direct[a+c]+=f*dome[c]+lamp[c];}}}

  // Coarse patches for the bounces. The room is round, so one row of links serves all the way around.
  const M=48,B=8,n=3*B,E=new Float32Array(n*M*3),alb=new Float32Array(n*M*3),area=[];
  const names=['floor','wall','ceil'];
  const inside=(a,y)=>h.open.find(s=>{let d=((a-s.t)%TAU+TAU*1.5)%TAU-Math.PI;return Math.abs(d*R)<s.w/2&&y>s.y0&&y<s.y1;});
  for(let k=0;k<3;k++)for(let v=0;v<B;v++){
    const a=k*B+v;
    area[a]=k===0?Math.PI*R*R*((v+1)**2-v**2)/B/B/M:k===1?TAU*R*H/B/M:Math.PI*((R-(R-Rr)*v/B)**2-(R-(R-Rr)*(v+1)/B)**2)*cn/M;
    for(let i=0;i<M;i++){const o=(a*M+i)*3;let c=[0,0,0];
      for(let y=0;y<V/B;y++)for(let x=0;x<W/M;x++){const q=((k*V+v*V/B+y)*W+i*W/M+x)*3;for(let j=0;j<3;j++)c[j]+=direct[q+j];}
      const mean=(V/B)*(W/M),al=k===1&&inside((i+.5)/M*TAU,(v+.5)/B*H)?[.1,.1,.1]:h.alb[names[k]];
      let lit=0;
      if(h.sunPower)for(let y=0;y<3;y++)for(let x=0;x<3;x++){
        const p=at(k,(v+(y+.5)/3)/B,(i+(x+.5)/3)/M*TAU),S=h.sun,cs=p[3]*S[0]+p[4]*S[1]+p[5]*S[2];if(cs<=0)continue;
        const A=S[0]**2+S[2]**2,b=p[0]*S[0]+p[2]*S[2],cc=p[0]**2+p[2]**2-R*R,s=(-b+Math.sqrt(Math.max(0,b*b-A*cc)))/A,yy=p[1]+S[1]*s;
        if(yy<H){if(inside(Math.atan2(p[0]+S[0]*s,p[2]+S[2]*s),yy))lit+=cs/9;}
        else{const s2=(top-p[1])/S[1];if(Math.hypot(p[0]+S[0]*s2,p[2]+S[2]*s2)<Rr)lit+=cs*.8/9;}}
      for(let j=0;j<3;j++){alb[o+j]=al[j];E[o+j]=c[j]/mean+lit*h.sunPower*h.sunColor[j];}}}
  const K=new Float32Array(n*n*M);
  for(let a=0;a<n;a++)for(let b=0;b<n;b++){const p=at(a/B|0,(a%B+.5)/B,0);
    for(let j=0;j<M;j++){const q=at(b/B|0,(b%B+.5)/B,j/M*TAU),dx=q[0]-p[0],dy=q[1]-p[1],dz=q[2]-p[2],d2=dx*dx+dy*dy+dz*dz;if(d2<1e-6)continue;
      const d=Math.sqrt(d2),c1=(dx*p[3]+dy*p[4]+dz*p[5])/d,c2=-(dx*q[3]+dy*q[4]+dz*q[5])/d;if(c1>0&&c2>0)K[(a*n+b)*M+j]=c1*c2*area[b]/(Math.PI*d2+area[b]);}}
  const G=new Float32Array(E.length);let B0=E.map((e,i)=>e*alb[i]);
  for(let it=0;it<6;it++){
    const g=new Float32Array(E.length);
    for(let a=0;a<n;a++)for(let b=0;b<n;b++){const kk=(a*n+b)*M;
      for(let j=0;j<M;j++){const f=K[kk+j];if(f===0)continue;
        for(let i=0;i<M;i++){const s=(b*M+(i+j)%M)*3,o=(a*M+i)*3;g[o]+=B0[s]*f;g[o+1]+=B0[s+1]*f;g[o+2]+=B0[s+2]*f;}}}
    B0=g.map((e,i)=>e*alb[i]);for(let i=0;i<g.length;i++)G[i]+=g[i];}
  // Fine direct light plus smooth bounced light.
  const light=new Float32Array(W*V*4*4);
  for(let k=0;k<3;k++)for(let v=0;v<V;v++){const y=Math.max(0,Math.min(B-1,(v+.5)/V*B-.5)),y0=Math.floor(y),y1=Math.min(B-1,y0+1),fy=y-y0;
    for(let u=0;u<W;u++){const x=(u+.5)/W*M-.5,x0=(Math.floor(x)+M)%M,x1=(x0+1)%M,fx=x-Math.floor(x),o=((k*V+v)*W+u)*4,d=((k*V+v)*W+u)*3;
      for(let c=0;c<3;c++){const g=(yy,xx)=>G[((k*B+yy)*M+xx)*3+c];
        light[o+c]=direct[d+c]+(g(y0,x0)*(1-fx)+g(y0,x1)*fx)*(1-fy)+(g(y1,x0)*(1-fx)+g(y1,x1)*fx)*fy;}
      light[o+3]=1;}}
  let up=[0,0,0];for(let u=0;u<W;u++)for(let c=0;c<3;c++)up[c]+=light[(((3*V-1)*W)+u)*4+c]/W;
  for(let v=0;v<V;v++)for(let u=0;u<W;u++){const o=((3*V+v)*W+u)*4;for(let c=0;c<3;c++)light[o+c]=dome[c]*1.5+up[c];light[o+3]=1;}

  // What a glossy surface sees: the same room as a picture around the axis, windows included.
  const SW=512,SV=64,shine=new Float32Array(SW*SV*4*4);
  for(let k=0;k<4;k++)for(let v=0;v<SV;v++)for(let u=0;u<SW;u++){
    const o=((k*SV+v)*SW+u)*4,t=(v+.5)/SV,a=(u+.5)/SW*TAU,l=((k*V+Math.min(V-1,t*V|0))*W+(u/SW*W|0))*4;let c;
    if(k===3)c=t>.45?dome:[0,1,2].map(i=>h.alb.ring[i]*light[l+i]/Math.PI);
    else{
      let al=h.alb[names[k]];
      if(k===2){const r=R-(R-Rr)*t,g=Math.abs(((a/TAU*h.ribs+.5)%1)-.5)*TAU/h.ribs*r;if(g<.14)al=h.alb.rafter;}
      c=[0,1,2].map(i=>al[i]*light[l+i]/Math.PI);
      if(k===1){const y=t*H,s=h.open.find(s=>{const d=((a-s.t)%TAU+TAU*1.5)%TAU-Math.PI;return Math.abs(d*R)<s.w/2+.36;});
        if(s){const d=((a-s.t)%TAU+TAU*1.5)%TAU-Math.PI;
          if(Math.abs(d*R)<s.w/2-.1&&y>s.y0+.1&&y<s.y1-.1&&!s.shut){const L=sky(a,Math.atan((y-4)/R));c=L.map(x=>x*h.view*(h.glint||1));}
          else c=[0,1,2].map(i=>h.alb.rafter[i]*light[l+i]/Math.PI);}}}
    shine[o]=c[0];shine[o+1]=c[1];shine[o+2]=c[2];shine[o+3]=1;}
  return{light,W,V:V*4,shine,SW,SV:SV*4};
}
if(typeof document==='undefined'&&typeof self!=='undefined')self.onmessage=e=>{const r=roomLight(e.data.house);r.id=e.data.id;self.postMessage(r,[r.light.buffer,r.shine.buffer]);};
