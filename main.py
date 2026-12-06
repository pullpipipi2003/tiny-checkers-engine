import http.client as H,json as J,os
C=H.HTTPConnection(os.getenv("MAKEFUN_ENV_URL")[7:])
def P(p,**b):C.request("POST",p,J.dumps(b));return J.load(C.getresponse())
WB,WK=[],[]
for s in range(32):r,f=s>>2,(s&3)*2+(s>>2&1);WB+=100+(0,2,4,7,11,16,24,0)[r]+4*(1<r<6 and 1<f<6)+2*(0<f<7),;WK+=145+(min(f,7-f)+min(r,7-r))*3,
N6=1<<16;Z=N6-1;BL,BH,WL,WH,KL,KH=([0]*N6 for _ in[0]*6)
for i in range(1,N6):
 b=i&-i;j=i^b;s=b.bit_length()-1
 BL[i]=BL[j]+WB[s];BH[i]=BH[j]+WB[s+16];WL[i]=WL[j]+WB[31-s];WH[i]=WH[j]+WB[15-s];KL[i]=KL[j]+WK[s];KH[i]=KH[j]+WK[s+16]
ul=lambda x:(x&0xE0E0E0E)<<3|(x&0xF0F0F0)<<4;ur=lambda x:(x&0xF0F0F0F)<<4|(x&0x707070)<<5
dl=lambda x:(x&0xF0F0F0F0)>>4|(x&0xE0E0E00)>>5;dr=lambda x:(x&0x70707070)>>3|(x&0xF0F0F00)>>4
st=lambda x:ul(x)|ur(x)|dl(x)|dr(x);DR=(ul,ur),(dl,dr),(ul,ur,dl,dr);bc=int.bit_count;M=2**32-1
def G(B,W,K,s,l=0):
 u,t=(W,B)if s else(B,W);E=~(B|W)&M;p,n=(u&K,u)if s else(u,u&K);cr=15 if s else 15<<28
 u1,u2,d1,d2=ul(p),ur(p),dl(n),dr(n);j=(ul(u1&t)&E)>>7|(ur(u2&t)&E)>>9|(dl(d1&t)&E)<<9|(dr(d2&t)&E)<<7;o=[]
 if j:
  while j:
   fb=j&-j;j^=fb;ik=fb&K>0
   def F(c,t,x,e):
    h=0
    for d in DR[2 if ik else s]:
     m=d(c)&t;l=d(m)&e
     if l:h=1;y=x|m;o.append((fb,l,y,l))if l&cr and not ik else F(l,t^m,y,e|m)
    if not h:o.append((fb,c,x,0))
   F(fb,t,0,E|fb)
  return[*dict.fromkeys(o)],1
 if not(z:=(u1|u2|d1|d2)&E)or l:return z,0
 for x,iv in(u1&E,dr),(u2&E,dl),(d1&E,ur),(d2&E,ul):
  while x:b=x&-x;x^=b;f=iv(b);o.append((f,b,0,0 if f&K else b&cr))
 return o,0
def ev(B,W,K,s,q):
 bm,bk,wm,wk=B&~K,B&K,W&~K,W&K;E=~(B|W)&M;tt=bc(B|W)
 mt=BL[bm&Z]+BH[bm>>16]-WL[wm&Z]-WH[wm>>16]+KL[bk&Z]+KH[bk>>16]-KL[wk&Z]-KH[wk>>16]
 v=mt+mt*(24-tt)//64+(wm>0)*(bc(bm&14)*5+9*(not~bm&10))-(bm>0)*(bc(wm&7<<28)*5+9*(not~wm&5<<28))
 u1,u2,d1,d2=ul(B),ur(B),dl(W),dr(W)
 v+=3*(bc(u1&E)+bc(u2&E)-bc(d1&E)-bc(d2&E)+bc(dl(bk)&E)+bc(dr(bk)&E)-bc(ul(wk)&E)-bc(ur(wk)&E))+2*(bc(B&(u1|u2))-bc(W&(d1|d2)))+9*(bc((ul(bm)|ur(bm))&E&15<<28)-bc((dl(wm)|dr(wm))&E&15))+(bm|wm>0)*(3-6*s)
 if tt<8 and abs(mt)>99:r=bk if mt>0 else wk;r|=st(r);d=W if mt>0 else B;v+=(6*bc(r&d)+4*bc((r|st(r))&d))*(mt>0 or-1)
 if s:v=-v
 return v*(48-q)//30 if q>18 else v
TT={};cg=-1
def ch(g):
 global cg;L=g["legal_moves"];gi=g["game"]
 if len(L)<2:return L[0]
 if gi!=cg:TT.clear();cg=gi
 sq,sc,qs=g["position"].split();B=W=K=0
 for i,c in enumerate(sq):b=1<<i;B|=b*(c in"bB");W|=b*(c in"wW");K|=b*(c in"BW")
 s0=+(sc>"b");q0,gp,mp=int(qs),g["plies"],g["max_plies"];rm={}
 for m in L:
  p=[ord(m[i+1])*4+(ord(m[i])-1>>1)-244 for i in range(0,len(m),2)]
  rm[1<<p[0],1<<p[-1],sum(1<<(a+b+(a>>2&1)>>1)for a,b in zip(p,p[1:])if abs(a-b)>5)]=m
 sf=6800>>(gp>125)+(gp>210);N=ab=ans=d=0;KL=[0]*64;HH={};hg=HH.get
 def S(b,w,k,s,q,d,A,Z,p):
  nonlocal N,ab,ans;N+=1;ab|=N>=sf*3;d*=d>0
  if ab or q>39:return 0
  ky=b,w,k,s,q*(q>18);td,tf,ts,tm=TT.get(ky,(-1,)*4);v=ts-p*(ts>9999)+p*(ts<-9999)
  if td>=d and p and gp+p<mp and(tf<1 or tf<2 and v>=Z or tf>1 and v<=A):return v
  lf=p>55 or d<1;mv,cp=G(b,w,k,s,lf)
  if not mv or gp+p>=mp:return(-5**6+p)*(not mv)
  if lf and not cp:return ev(b,w,k,s,q)
  k0=KL[p];n=len(mv)
  if n>1:mv.sort(key=lambda m:-(9**9*(m==tm)+(bc(m[2])*99+bc(m[2]&k)*50 if cp else 9**7*(m[3]>0)+9**6*(m==k0)+hg((s,m),0))))
  a0,bv,bm=A,-6**6,mv[0];nd=d if n<2 and p<40 else d-1
  for i,m in enumerate(mv):
   f,t,x,cb=m;nb,nw=(b&~x,(w^f)|t)if s else((b^f)|t,w&~x);nk=k&~(f|x)|cb|(f&k>0)*t;nq=(q+1)*(x<1)
   rd=d>2 and i>2 and cp|cb<1 and m!=k0
   sc=-S(nb,nw,nk,s^1,nq,nd-rd,-A-1,-A,p+1)if i else A+1
   if sc>A and(not i or rd or sc<Z)and not ab:sc=-S(nb,nw,nk,s^1,nq,nd,-Z,-A,p+1)
   if ab:return 0
   if sc>bv:bv=sc;bm=m
   if sc>A:
    A=sc
    if not p and i:ans=m
    if A>=Z:
     if x|cb<1:KL[p]=m;HH[s,m]=hg((s,m),0)+d*d+1
     break
  if not p:ans=bm
  TT[ky]=d,2 if bv<=a0 else 1 if bv>=Z else 0,bv+p*(bv>9999)-p*(bv<-9999),bm;return bv
 while(d:=d+1)<48 and(d<2 or N<sf)and S(B,W,K,s0,q0,d,-6**6,6**6,0)<9999 and not ab:0
 return ans and rm.get(ans[:3])or L[0]
while(g:=P("/game"))["status"]>"e":
 while g["status"]>"p":g=P("/move",game=g["game"],move=ch(g))
