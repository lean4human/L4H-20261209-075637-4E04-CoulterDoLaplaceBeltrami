# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Coulter–Do Conjecture 5.8 on the Laplace–Beltrami operator

## Original statement

    For every positive integer $k$ and every partition $\lambda\vdash k$, let $\mathbf p_\lambda$ be the sum of the pair partitions of coset-type $\lambda$. Put $S_k=\mathcal J_1+\cdots+\mathcal J_k$, with the $b$-deformed Jucys–Murphy operators of Definition 5.1. Show that $S_k\mathbf p_\lambda$ has coefficients constant on coset-type and satisfies
    
    $$\mathrm{ch}^{(b)}(S_k\mathbf p_\lambda)=D^{(b)}\bigl(\mathrm{ch}^{(b)}(\mathbf p_\lambda)\bigr).$$
    
    Equivalently, there is one function $c$ from the partitions of $k$ to $\mathbb C(b)$ such that both the coefficient identity and the polynomial identity below hold. Here $[q]$ takes the coefficient of the basis matching $q$.
    
    $$[q](S_k\mathbf p_\lambda)=c(\operatorname{ct}(q))\quad(q\in\mathcal P_k),\qquad\sum_{\mu\vdash k}\frac{c(\mu)}{A_\mu}p_\mu=D^{(b)}\bigl(A_\lambda^{-1}p_\lambda\bigr).$$

## Source or original work

    Xavier Coulter and Norman Do, From Weingarten calculus for real Grassmannians to deformations of monotone Hurwitz numbers and Jucys–Murphy elements, arXiv:2506.04002v1 (4 June 2025), DOI 10.48550/arXiv.2506.04002. Section 5.2, p. 37, Conjecture 5.8, following the characteristic map in equation (19).

## Definitions and assumptions

    Work over $\mathbb C(b)$ with $b$ an indeterminate. The basis $\mathcal P_k$ consists of all pair partitions of $\{1,\ldots,2k\}$. The coset-type $\operatorname{ct}(q)$ records half the length of each cycle in the two-coloured union of $q$ with the identity matching $e_k=(1\,2\mid 3\,4\mid\cdots\mid 2k-1\,\,2k)$. A doubled edge gives a part of size one. Transpositions act by relabelling.
    
    In the definition below, set $q=(a\,\,2i-1)\cdot m$. In each component of the union for $q$, the largest label has positive charge and each edge connects opposite charges. Then $\omega^{(b)}(q,m)$ is $1$ when the transposed vertices have the same charge in $q$, and $b$ otherwise.
    
    $$\mathcal J_i(m)=\sum_{a=1}^{2i-2}\omega^{(b)}\bigl((a\,\,2i-1)\cdot m,m\bigr)\,(a\,\,2i-1)\cdot m.$$
    
    In particular $\mathcal J_1=0$. The characteristic map on class vectors sends $\mathbf p_\mu$ to $A_\mu^{-1}p_\mu$, where $A_\mu=(1+b)^{\ell(\mu)}z_\mu$, $z_\mu=\prod_{r\ge1} r^{m_r(\mu)}m_r(\mu)!$, $m_r(\mu)$ is the multiplicity of $r$, $\ell(\mu)$ is the number of parts, and $p_\mu=\prod_a p_{\mu_a}$ in $\mathbb C(b)[p_1,p_2,\ldots]$. Use the following differential operator with both double sums over ordered pairs.
    
    $$D^{(b)}=\tfrac12\left((1+b)\sum_{i,j\ge1}ij\,p_{i+j}\partial_i\partial_j+\sum_{i,j\ge1}(i+j)p_i p_j\partial_{i+j}+b\sum_{i\ge1}i(i-1)p_i\partial_i\right),\qquad \partial_i=\frac{\partial}{\partial p_i}.$$
