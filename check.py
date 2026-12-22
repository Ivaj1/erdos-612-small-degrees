#!/usr/bin/env python3
"""Checker for the blocks in blocks.json (standard library only, exact integers).
A) checks the finite conditions of the theorem on every row of every table;
B) builds actual graphs edge by edge and measures min degree, connectivity, diameter and
   clique number, without using the formulas of the proof."""
import json, os, sys
from collections import deque
here=os.path.dirname(os.path.abspath(__file__))
B=json.load(open(os.path.join(here,'blocks.json')))
covered={}
for f in B:
    r,g=f['r'],f['g']; p=len(g); k=2*r-1; d0=(r-1)*(3*r+2); M=2*r*r-1
    assert all(x>0 for x in g) and all(g[i]+g[(i+1)%p]<=k for i in range(p))
    assert g[0]+2<=k and g[-1]+2<=k
    for t,A in f['rows'].items():
        t=int(t); d=t*d0; q=[-(-a//c) for a,c in zip(A,g)]
        assert len(A)==p and min(A)>0
        for i in range(p): assert A[i-1]+A[i]+A[(i+1)%p]-q[i]>=d
        assert A[0]<d and A[0]+q[0]<=d+A[1]
        assert 2*sum(A)<M*p*t
        print(f'r={r} t={t} d={d} period={p} sum={sum(A)}  mean {sum(A)}/{p} < {M*t}/2')
    ts=sorted(map(int,f['rows'])); b=f['base']
    assert ts==([f['only']] if f['only'] else list(range(b,2*b)))
    covered.setdefault(r,[]).append('t=%d'%f['only'] if f['only'] else 't>=%d'%b)
print('covered:',covered)
assert covered=={2:['t>=3'],3:['t>=3'],4:['t=3','t>=4'],5:['t=3','t>=4'],6:['t>=3']}

def build(f,t,m):
    r=f['r']; g=f['g']; d=t*(r-1)*(3*r+2); b=f['base']
    if f['only']: A=f['rows'][str(t)]
    else:
        c=t//b-1; A=[c*x+y for x,y in zip(f['rows'][str(b)],f['rows'][str(b+t%b)])]
    S=[2*(d-A[0])]+A*m+[2*d]; G=[2]+g*m+[2]
    V=[(i,j%G[i]) for i in range(len(S)) for j in range(S[i])]
    idx=[[] for _ in S]
    for v,(i,_) in enumerate(V): idx[i].append(v)
    adj=[set() for _ in V]
    for v,(i,c) in enumerate(V):
        for ii in (i-1,i,i+1):
            if 0<=ii<len(S):
                for w in idx[ii]:
                    if ii!=i or V[w][1]!=c: adj[v].add(w)
    return d,V,adj,len(S)
def bfs(adj,s):
    D=[-1]*len(adj); D[s]=0; Q=deque([s])
    while Q:
        v=Q.popleft()
        for w in adj[v]:
            if D[w]<0: D[w]=D[v]+1; Q.append(w)
    return D
def omega(adj):
    """clique number; twins (equal neighbourhoods) are merged first, then plain branching"""
    rep={}
    for v in range(len(adj)): rep.setdefault(frozenset(adj[v]),v)
    R=sorted(rep.values()); RS=set(R); N={v:adj[v]&RS for v in R}
    best=0
    def ext(size,cand):
        nonlocal best
        best=max(best,size)
        cand=set(cand)
        while cand and size+len(cand)>best:
            v=cand.pop(); ext(size+1,cand&N[v])
    done=set()
    for v in R: ext(1,{w for w in N[v] if w>v})
    return best
for f in B:
    r=f['r']
    if r>4: continue
    for t in ([f['only']] if f['only'] else ([f['base'],2*f['base']+1] if r==2 else [f['base']])):
        for m in ((1,2) if r<4 else (1,)):
            d,V,adj,L=build(f,t,m); n=len(V)
            assert all(v not in adj[v] for v in range(n)) and all(v in adj[w] for v in range(n) for w in adj[v])
            D=bfs(adj,0); assert min(D)>=0
            assert max(D)==L-1==m*len(f['g'])+1 and min(map(len,adj))==d and omega(adj)<=2*r-1
            print(f'graph r={r} t={t} m={m}: n={n} min degree={d} dist(first,last)={max(D)} clique number={omega(adj)}',flush=True)
print('ALL CHECKS PASSED')
