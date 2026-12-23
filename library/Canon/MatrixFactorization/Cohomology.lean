import Canon.MatrixFactorization.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Cohomology of graded matrix factorizations

The cohomology of a factorization `M` is that of the 2-periodic complex `M / 𝔪M` of rational
vector spaces, `𝔪` the ideal of the variables. In the homogeneous basis of `M` the quotient
`M / 𝔪M` has the basis elements of `M` for a basis, and a linear map induces the map whose matrix
consists of the constant terms.

The maps that homomorphisms induce on cohomology, and the cohomology functors on the homotopy
category, are in `Canon.MatrixFactorization.CohomologyFunctor`.
-/

namespace MatrixFactorization

variable {ι : Type}

section reduce

variable {M N : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M] [AddCommGroup N]
  [Module (MvPolynomial ι ℚ) N] {G H : Type}

/-- The map that a linear map `f` between free modules with bases `b` and `c` induces between
their quotients by the ideal of the variables, in the bases induced by `b` and `c`: its matrix
consists of the constant terms of the matrix of `f`. -/
noncomputable def reduce (b : Module.Basis G (MvPolynomial ι ℚ) M)
    (c : Module.Basis H (MvPolynomial ι ℚ) N) (f : M →ₗ[MvPolynomial ι ℚ] N) :
    (G →₀ ℚ) →ₗ[ℚ] (H →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun g =>
    (c.repr (f (b g))).mapRange MvPolynomial.constantCoeff (map_zero _)

end reduce

namespace GradedFactorization

variable {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The differential that `d` induces on `M / 𝔪M`, the rational vector space with the basis
elements of `M` for a basis. -/
noncomputable def dBar (M : GradedFactorization ι n w) : (M.Gen →₀ ℚ) →ₗ[ℚ] (M.Gen →₀ ℚ) :=
  reduce M.basis M.basis M.d

/-- The part of `M / 𝔪M` of parity `ε` and degree `j`: the span of the basis elements of that
parity and degree. -/
def homogeneousPart (M : GradedFactorization ι n w) (ε : ZMod 2) (j : ℤ) :
    Submodule ℚ (M.Gen →₀ ℚ) :=
  Finsupp.supported ℚ ℚ {g | M.parity g = ε ∧ M.deg g = j}

/-- The cohomology `Hᵋʲ(M)` of a graded factorization in parity `ε` and degree `j`: the cocycles
of `M / 𝔪M` of that parity and degree, modulo the coboundaries among them.

See more: khovanov-rozansky-matrix-factorizations-i p.46
See more: khovanov-rozansky-matrix-factorizations-i p.23 -/
abbrev cohomology (M : GradedFactorization ι n w) (ε : ZMod 2) (j : ℤ) : Type :=
  ↥(LinearMap.ker M.dBar ⊓ M.homogeneousPart ε j) ⧸ (LinearMap.range M.dBar).submoduleOf _

end GradedFactorization

end MatrixFactorization
