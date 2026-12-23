import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The A-polynomial of a group with a peripheral pair

For a group with two elements `μ` (meridian) and `lam` (longitude), the A-polynomial cuts out the
curves in the Zariski closure of the pairs of eigenvalues that `lam` and `μ` have on a common
eigenvector in representations into `SL(2, ℂ)`.

Polynomials in two variables are elements of `ℂ[X][X]`: the outer variable is `L`, the eigenvalue
of the longitude, and the inner variable is `M`, the eigenvalue of the meridian. So the value of
`p` at `(l, m)` is `Polynomial.evalEval m l p`.
-/

noncomputable section

open scoped MatrixGroups
open Polynomial Matrix

namespace Canon.CharacterVariety

variable {G : Type*} [Group G]

/-- The pairs `(l, m)` of eigenvalues that `lam` and `μ` take on a common eigenvector in some
representation of the group into `SL(2, ℂ)`.

-/
def eigenvalueSet (μ lam : G) : Set (ℂ × ℂ) :=
  {x | ∃ (ρ : G →* SL(2, ℂ)) (v : Fin 2 → ℂ), v ≠ 0 ∧
    (ρ lam).1 *ᵥ v = x.1 • v ∧ (ρ μ).1 *ᵥ v = x.2 • v}

/-- The Zariski closure of a set of pairs of complex numbers: the common zeros of the polynomials
that vanish on the set.
-/
def planeZariskiClosure (S : Set (ℂ × ℂ)) : Set (ℂ × ℂ) :=
  {x | ∀ p : ℂ[X][X], (∀ y ∈ S, p.evalEval y.2 y.1 = 0) → p.evalEval x.2 x.1 = 0}

/-- The zeros `(l, m)` of a polynomial in `L` and `M` with both coordinates non-zero.
-/
def torusZeroLocus (p : ℂ[X][X]) : Set (ℂ × ℂ) :=
  {x | x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ p.evalEval x.2 x.1 = 0}

/-- For elements `μ` and `lam` of a group, `A` has no repeated factor, is divisible by neither `L`
nor `M`, has as its other irreducible factors exactly those whose curve lies in the Zariski
closure of the eigenvalue pairs, and has coprime integer coefficients. So it is fixed up to sign
and cuts out the one-dimensional components of that closure; there is none if the pairs are
Zariski dense. This is the algebraic part of the definition of the A-polynomial of a knot.

-/
def IsAPolynomialOf {G : Type*} [Group G] (μ lam : G) (A : ℂ[X][X]) : Prop :=
  Squarefree A ∧
  ¬ X ∣ A ∧
  ¬ C X ∣ A ∧
  (∀ p : ℂ[X][X], Irreducible p → ¬ p ∣ X * C X →
    (p ∣ A ↔ torusZeroLocus p ⊆ planeZariskiClosure (eigenvalueSet μ lam))) ∧
  ∃ B : ℤ[X][X], B.map (mapRingHom (Int.castRingHom ℂ)) = A ∧ ∀ n : ℤ, C (C n) ∣ B → IsUnit n

end Canon.CharacterVariety
