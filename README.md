# Canonical atoms and reconstruction of minimally weakly saturated graphs

## Original statement

A decomposition exists. Every decomposition gives the same $n-r+2$ distinct atoms, each once. Each vertex $v$ lies in $\deg_G(v)-r+3$ atoms. Their family uniquely determines $G$ for fixed $r$ on the given vertex set.

## Source or original work

Oren Dubin and Yuval Peled, arXiv 2612.01128v1, Theorem 1.3.

## Definitions and assumptions

Fix $r\ge4$ and a simple graph $G$ on $n\ge r-1$ vertices. Call a graph minimal here if it has $(r-2)n-\binom{r-1}2$ edges and can be completed by adding one edge at a time, each completing a new $K_r$. Assume $G$ is minimal. Recursively split along separators of size $r-2$ into two proper sides intersecting exactly there with no cross edges outside the separator. Partition the missing separator edges between the induced sides so both augmented graphs remain minimal. Stop at $r-1$ vertices and call each leaf vertex set an atom.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On the structure of minimally weakly saturated graphs for cliques

https://arxiv.org/pdf/2612.01128v1

File SHA-256: 51c21ee4707a66bd6eb135613aa00a86d2664fbfb0854def745dc75ebb2b794b

p. 3, Theorem 1.3

Theorem1.3. Fix r≥4 and let Gbe a minimally Kr-weakly saturated graph on n≥r−1
vertices. Then A(G) is independent of the choices made throughout the decomposition.
The family A(G) consists of n−r+2 atoms, each occurring exactly once in every decom-
position, and every vertex v∈V(G) belongs to exactly degG(v)−r+ 3 atoms. Moreover,
the map G→A(G) is injective.
