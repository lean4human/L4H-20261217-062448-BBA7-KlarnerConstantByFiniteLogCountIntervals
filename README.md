# Determining Klarner’s constant by finite intervals

## Original statement

Prove that $E_k\to0$ and there exists a real $L$ such that the $n$th roots of all three counts converge to $\lambda=e^L$ and $B_k\le L\le B_k+E_k$ for every $k\ge1$.

## Source or original work

TOPP credits Klarner with the limit and asks for its precise value. This interval specification uses Bui’s splitting estimate. The decimal 4.0626 in TOPP is empirical.

## Definitions and assumptions

Use $n\ge1$ distinct unit square cells of the integer lattice, connected across full edges. Holes are allowed. Count up to translation, up to translation and rotation, or up to all lattice isometries, respectively. Write $t(n),c(n),f(n)$ for these fixed, one-sided and free counts. For each integer $k\ge1$ put $B_k=\max_{k\le m\le4k}\log(t(m))/m$ over integers and $E_k=3\log(28k)/k$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Counting Polyominoes

https://raw.githubusercontent.com/edemaine/topp/a60f0f12450cbb508a86c6608fe88c4dc8774553/Problems/P.000037

File SHA-256: 2adc145af6f3aa6d52bb409ae407edd5dd87185fa923755bccac5a376225549a

Problem 37, Partial and Related Results, value of the growth constant

Asymptotically,
Klarner~\cite[Thm.~12.3.1]{k-p-97} showed
that the number $t(n)$ of fixed $n$-ominoes (factoring out just translations)
satisfies $t(n) = \lambda^{n + o(n)}$, i.e.,
$$\lim_{n \to \infty} [t(n)]^{1/n} = \lambda$$
for ``Klarner's constant'' $\lambda$.
Currently it is known that $4.0025 < \lambda \le 4.5238$,
while the precise value of $\lambda$ remains open
(empirically $\lambda \approx 4.0626$).
