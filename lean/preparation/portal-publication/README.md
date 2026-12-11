# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Uniqueness of the massless Fermi point in the four-band Hofstadter model

## Original statement

    For $\mathbf{k}=(k_1,k_2)\in\mathbb R^2$ and $m\in\mathbb R$, put $d=2+m$ and consider the Bloch Hamiltonian of the $\pi/2$-flux Hofstadter model with staggered potential
    $$
    H(\mathbf{k};m)=-\begin{pmatrix}
    d & 1-i e^{2ik_1} & 1-i e^{2ik_2} & 0\\
    1+i e^{-2ik_1} & 0 & 0 & -i+e^{2ik_2}\\
    1+i e^{-2ik_2} & 0 & 0 & 1+i e^{2ik_1}\\
    0 & i+e^{-2ik_2} & 1-i e^{-2ik_1} & -d
    \end{pmatrix}.
    $$
    Let $\lambda_1(\mathbf{k};m)\le\lambda_2(\mathbf{k};m)\le\lambda_3(\mathbf{k};m)\le\lambda_4(\mathbf{k};m)$ be its real eigenvalues, counted with multiplicity, and put $\mu=\lambda_3((\pi/4,\pi/4);0)$. Prove that, for every $\mathbf{k}\in\mathbb R^2$,
    $$
    \lambda_3(\mathbf{k};0)=\mu\Longleftrightarrow
    \exists n_1,n_2\in\mathbb Z:\ 
    k_1=\frac{\pi}{4}+\pi n_1\ \land\ 
    k_2=\frac{\pi}{4}+\pi n_2,
    $$
    and
    $$
    \lambda_4(\mathbf{k};0)=\mu\Longleftrightarrow
    \exists n_1,n_2\in\mathbb Z:\ 
    k_1=\frac{\pi}{4}+\pi n_1\ \land\ 
    k_2=\frac{\pi}{4}+\pi n_2.
    $$
    Equivalently, on the Brillouin torus with period $\pi$ in each momentum coordinate, the third and fourth bands meet the Fermi energy at the unique point $(\pi/4,\pi/4)$.

## Source or original work

    Simone Fabbri, Giovanna Marcelli, and Alessandro Giuliani, The conductivity matrix at the topological phase transition, arXiv:2609.03832v1 (2026), DOI 10.48550/arXiv.2609.03832. Section Three, subsection One, pages thirteen and fourteen. Equation Three dot Three, the first band-crossing bullet for the critical staggered potential, the Fermi energy definition, and the numerical-evidence paragraph. Section Two, pages six and seven. The Brillouin zone in Equation Two dot Five, the ordering of the bands, and the Fermi-point clause in item one of Assumption Two.

## Definitions and assumptions

    All momenta are represented on the periodic lift of the Brillouin torus, whose period is $\pi$ in each coordinate. The eigenvalues are real because the displayed matrix is Hermitian, and they are counted with multiplicity in increasing order. The massless case is $m=0$, so $d=2$. The requested statement concerns the zero-mass Fermi-point classification only.
