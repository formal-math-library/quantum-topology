import Mathlib

/-!
# Roth's lemma: the definitions

Roth's lemma bounds the index of a polynomial `P` in several variables with integer coefficients
at a rational point with large denominators. This file holds the notions in which the lemma and
the steps of its proof (files of this folder) are stated.

## Main definitions

* `MvPolynomial.hasseDeriv I`: the Hasse derivative of multi-index `I`, the operator
  `(1 / I!) ∂^I`, defined over every commutative semiring: `X ^ J ↦ ∏ h, (J h).choose (I h) • X ^ (J - I)`.
* `MvPolynomial.translate ξ`: the translation `P(X) ↦ P(X + ξ)`.
* `MvPolynomial.WeightedOrderGE w P a`: every monomial of `P` has weight at least `a` for the
  weights `w` of the variables. For `P(X + ξ)` and the weights `1 / r h` this says that the index
  of `P` at `ξ` with respect to `r` is at least `a`.
-/

open Finsupp

namespace MvPolynomial

variable {σ : Type*} {R : Type*} [CommSemiring R]

/-- The Hasse derivative of multi-index `I` of polynomials in several variables: the linear map
sending the monomial `X ^ J` to `∏ h, (J h).choose (I h) • X ^ (J - I)`, which is zero unless
`I ≤ J`. Over a field of characteristic zero it is `(1 / I!) ∂^I`. -/
noncomputable def hasseDeriv (I : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (basisMonomials σ R).constr R fun J =>
    monomial (J - I) ((I.prod fun h i => (J h).choose i : ℕ) : R)

/-- The translation of the variables by `ξ`: the algebra homomorphism `P(X) ↦ P(X + ξ)`. -/
noncomputable def translate (ξ : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun h => X h + C (ξ h)

/-- Every monomial of `P` has weight at least `a`, where the variable `h` has weight `w h`: the
weighted order of `P` at the origin is at least `a`. -/
def WeightedOrderGE (w : σ → ℝ) (P : MvPolynomial σ R) (a : ℝ) : Prop :=
  ∀ I ∈ P.support, a ≤ weight w I

end MvPolynomial
