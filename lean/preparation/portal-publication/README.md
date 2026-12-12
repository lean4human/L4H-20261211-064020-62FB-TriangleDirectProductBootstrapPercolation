# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Two-neighbor bootstrap percolation in direct products with a triangle

## Original statement

    Determine the two-neighbor bootstrap percolation number $m(G\times K_3,2)$ for every finite connected simple graph $G$ on at least three vertices, where $K_3$ is the complete graph on three vertices.
    
    The exact-value formula to prove is
    
    $$
    m(G\times K_3,2) = \begin{cases}
    2 & \text{if }G\text{ contains a cycle of length three or four},\\
    3 & \text{otherwise}.
    \end{cases}
    $$
    
    A cycle here may have chords.

## Source or original work

    Boštjan Brešar, Jaka Hedžet and Rebekah Herrman, arXiv preprint 2403.10957, first version, 2024. Section Six, page nineteen, final sentence of the paragraph on direct products with complete graphs after Problem Five.

## Definitions and assumptions

    The direct product has vertex set $V(G)\times V(K_3)$. Two vertices $(u,i)$ and $(v,j)$ are adjacent precisely when $uv\in E(G)$ and $i\ne j$.
    
    For a finite nonempty graph $H$, start from a nonempty infected set $A_0\subseteq V(H)$. Write $N_H(v)$ for the set of neighbors of $v$. In round $t+1$ the infected set is
    
    $$
    A_{t+1}=A_t\cup\{v\in V(H)\mid \lvert N_H(v)\cap A_t\rvert\ge 2\}.
    $$
    
    The number $m(H,2)$ is the least size of an initial set that infects all of $V(H)$ after finitely many rounds.

## Source attribution

Authors: Boštjan Brešar, Jaka Hedžet, Rebekah Herrman

Location: Section Six, page nineteen, final sentence of the paragraph on direct products with complete graphs after Problem Five

The authors posed the exact-value question. The short-cycle criterion was derived in preparing this formalization. Their layer argument in Proposition Three dot Three gives the upper bound of three after exchanging the two factors.

Previous manuscript commit: `85bfd983df8869fd626957e50bb91afab5aada7f`

## 中文题面

设 $G$ 为任意至少有三个顶点的有限连通简单图，$K_3$ 为三顶点完全图。确定直积 $G\times K_3$ 的二邻居自助渗流数 $m(G\times K_3,2)$。

待证明的精确公式为

$$
m(G\times K_3,2) = \begin{cases}
2 & \text{若 }G\text{ 含长度为三或四的圈},\\
3 & \text{其余情形}.
\end{cases}
$$

所说的圈允许有弦。
