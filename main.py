import json,os,urllib.request as u
F0=0x101010101010101;F7=F0<<7;FU=(1<<64)-1;KV=150;MT=10**5;BD=20e3;SH=(9,7,-7,-9)
def sf(x,d):
 s=SH[d];x&=~F0 if d&1 else~F7;return x<<s if s>0 else x>>-s
def up(x):return sf(x,0)|sf(x,1)
def dn(x):return sf(x,2)|sf(x,3)
def bt(p):
 while p:b=p&-p;yield b.bit_length()-1;p^=b
bc=int.bit_count
PM=[(s>>3)**2*4//3+(4-abs(2*(s&7)-7))*2+7*(s<8)for s in range(64)]
x=1;ZP=[(x:=(x*0x9E3779B1)&FU)^(x>>29)for _ in range(256)];ZS=ZP[0]^ZP[255]
TT={};ND=0;AB=0;GP=0
def vl(s,kg,sd):return KV+(min(s&7,7-(s&7))+min(s>>3,7-(s>>3)))*3-8 if kg else 100+PM[s if sd==0 else s^56]
def cd(frm,sq,kg,sd,en,oc,cap,out):
 an=0
 for d in range(4)if kg else range(sd*2,sd*2+2):
  mid=sf(1<<sq,d)&en;land=sf(mid,d)&~oc&FU if mid else 0
  if not land:continue
  an=1;ls=land.bit_length()-1;nc=cap|mid
  if not kg and ls>>3==7-7*sd:out.append((frm,ls,nc))
  else:cd(frm,ls,kg,sd,en&~mid,oc&~mid&~(1<<sq)|land,nc,out)
 if not an and cap:out.append((frm,sq,cap))
def gn(B,W,K,sd):
 us,en=(B,W)if sd==0 else(W,B);oc=B|W;out=[];E=~oc&FU;j=0;qt=[]
 for d in range(4):
  src=us if(d<2)==(sd==0)else us&K
  mid=sf(src,d)&en;j|=sf(sf(sf(mid,d)&E,d^3)&en,d^3)&src;qt.append(sf(src,d)&E)
 for s in bt(j):cd(s,s,K>>s&1,sd,en,oc,0,out)
 if out:return out
 for d in range(4):
  t=qt[d]
  while t:b=t&-t;ts=b.bit_length()-1;out.append((ts-SH[d],ts,0));t^=b
 return out
def ap(st,mv):
 B,W,K,sd,q,Z,S=st;f,t,c=mv;fb=1<<f;tb=1<<t;kg=K>>f&1;cr=not kg and t>>3==7-7*sd;nk=kg or cr;cv=0
 zb=sd*128
 for s in bt(c):
  ek=K>>s&1;cv+=vl(s,ek,1-sd);Z^=ZP[128-zb+ek*64+s]
 Z^=ZP[zb+kg*64+f]^ZP[zb+nk*64+t]^ZS;dv=vl(t,nk,sd)-vl(f,kg,sd)+cv;S+=dv if sd==0 else-dv
 if sd==0:B=B&~fb|tb;W&=~c
 else:W=W&~fb|tb;B&=~c
 K&=~c;K=K&~fb|tb if kg else K|tb if cr else K
 return B,W,K,1-sd,0 if c else q+1,Z,S
def ev(st):
 B,W,K,sd,q,Z,S=st;oc=B|W;E=~oc&FU;bm=B&~K;wm=W&~K;bk=B&K;wk=W&K
 e=S+(100*(bc(bm)-bc(wm))+KV*(bc(bk)-bc(wk)))*(24-bc(oc))//40+2*(bc((up(B)|dn(bk))&E)-bc((dn(W)|up(wk))&E))+3*(bc(up(bm)&bm)-bc(dn(wm)&wm))
 return e if sd==0 else-e
def sc(st,d,a,be,ply):
 global ND,AB
 ND+=1
 if AB or ND>=BD:AB=1;return 0
 B,W,K,sd,q,Z,S=st
 if q>=40:return 0
 key=Z^q;e=TT.get(key);tm=0
 if e:
  ed,fl,sv,tm=e
  if ed>=d and(fl==1 or fl==2 and sv>=be or fl==3 and sv<=a):return sv
 ms=gn(B,W,K,sd)
 if not ms:return-MT+ply
 if d<=0 and not ms[0][2]:return ev(st)
 def ky(mv):
  f,t,c=mv;return(mv==tm,bc(c)*60+bc(c&K)*70,t>>3==7-7*sd and not K>>f&1)
 ms.sort(key=ky,reverse=True);a0=a;bs=-MT-1
 for i,mv in enumerate(ms):
  f,t,c=mv;cr=t>>3==7-7*sd and not K>>f&1;st2=ap(st,mv)
  red=(i>2 and not c and not cr)*(1+(i>6))
  s=-sc(st2,d-1,-be,-a,ply+1)if i==0 else-sc(st2,d-1-red,-a-1,-a,ply+1)
  if i and not AB and a<s<be:s=-sc(st2,d-1,-be,-a,ply+1)
  if AB:return 0
  if s>bs:bs=s;bm=mv;a=max(a,s)
  if a>=be:break
 TT[key]=(max(d,0),(bs>=be)*2+(bs<=a0)*3 or 1,bs,bm);return bs
def ch(pos,legal,gp):
 global ND,AB,GP,BD
 GP=gp;f=pos.split();B=W=K=Z=S=0
 for i,c in enumerate(f[0]):
  if c!='.':
   sq=i*2+(i>>2&1);x=1<<sq;isb=c in'bB';kg=c.isupper();B|=x*isb;W|=x*(1-isb);K|=x*kg;Z^=ZP[(1-isb)*128+kg*64+sq];v=vl(sq,kg,1-isb);S+=v if isb else-v
 sd=f[1]!='b';q=int(f[2]);Z^=ZS*sd;st=(B,W,K,sd,q,Z,S);BD=8000+(24-bc(B|W))*650;root=[]
 for mv in legal:
  sqs=[(int(mv[i+1])-1)*8+ord(mv[i])-97 for i in range(0,len(mv),2)];c=sum(1<<((x+y)//2)for x,y in zip(sqs,sqs[1:])if abs(x-y)>9);root.append([(sqs[0],sqs[-1],c),mv,-MT-1])
 if len(root)==1:return root[0][1]
 if len(TT)>4e5:TT.clear()
 ND=0;best=root[0]
 for dep in range(41):
  AB=0;root.sort(key=lambda r:-r[2]);a=bs=-MT-1;bm=None
  for r in root:
   s=-sc(ap(st,r[0]),dep-1,-MT-1,-a,1)
   if AB:break
   r[2]=s;a=max(a,s);bm=r if s>bs else bm;bs=max(bs,s)
  if AB:break
  if bm:best=bm
  if bs>=MT-1000:break
 return best[1]
if __name__=="__main__":
 U=os.environ["MAKEFUN_ENV_URL"]
 def ps(p,b):return json.load(u.urlopen(U+p,json.dumps(b).encode()))
 g=ps("/game",{})
 while g["status"]!="done":
  while g["status"]=="your_move":g=ps("/move",{"game":g["game"],"move":ch(g["position"],g["legal_moves"],g["plies"])})
  g=ps("/game",{})
