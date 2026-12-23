/-
Non-vanishing of sesquilinear products over monoids embedded in free commutative monoids.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Positivity over free commutative monoids

Let `op` be an operation on a type `α` which an injective map `e : α → β →₀ ℕ` turns into
addition of exponent vectors, and let `r : α → α` be injective.  For a non-zero finitely supported
function `x : α →₀ ℂ` the sum of all `x a * conj (x b)` at `op a (r b)` is non-zero: its image in
the polynomial ring in the variables `β` is the product of the two non-zero images of `x` and of
its conjugate moved by `r`, and polynomial rings over a field have no zero divisors.

This is the algebra behind the positivity of pairings with unique decomposition into indecomposable
pieces.

## Main results

* `UniversalPairing.sum_sum_single_ne_zero`: the non-vanishing.
-/

open scoped ComplexConjugate
open MvPolynomial

noncomputable section

namespace UniversalPairing

variable {α β : Type*}

/-- The linear map sending the basis element `a` to the monomial with exponent vector `e a`. -/
def toPolynomial (e : α → β →₀ ℕ) : (α →₀ ℂ) →ₗ[ℂ] MvPolynomial β ℂ :=
  Finsupp.lsum ℂ fun a => monomial (e a)

/-- The value of `toPolynomial` on a basis vector. -/
theorem toPolynomial_single (e : α → β →₀ ℕ) (a : α) (c : ℂ) :
    toPolynomial e (Finsupp.single a c) = monomial (e a) c := by
  simp [toPolynomial]

/-- For an injective exponent map, the coefficient at `e a` of the polynomial of `x` is `x a`. -/
theorem coeff_toPolynomial {e : α → β →₀ ℕ} (he : Function.Injective e) (x : α →₀ ℂ) (a : α) :
    coeff (e a) (toPolynomial e x) = x a := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single b c =>
    rw [toPolynomial_single, coeff_monomial, Finsupp.single_apply]
    simp only [he.eq_iff]

/-- For an injective exponent map, only zero has the zero polynomial. -/
theorem toPolynomial_ne_zero {e : α → β →₀ ℕ} (he : Function.Injective e) {x : α →₀ ℂ}
    (hx : x ≠ 0) : toPolynomial e x ≠ 0 := by
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hx
  intro h
  apply ha
  rw [← coeff_toPolynomial he x a, h, coeff_zero, Finsupp.zero_apply]

/-- If `op` becomes addition under an injective map to exponent vectors and `r` is injective, the
sesquilinear square `∑ x a * conj (x b) • [op a (r b)]` of a non-zero `x` is non-zero. -/
theorem sum_sum_single_ne_zero (op : α → α → α) (r : α → α) (e : α → β →₀ ℕ)
    (he : Function.Injective e) (hr : Function.Injective r)
    (hop : ∀ a b, e (op a b) = e a + e b) {x : α →₀ ℂ} (hx : x ≠ 0) :
    (x.sum fun a c => x.sum fun b d => Finsupp.single (op a (r b)) (c * conj d)) ≠ 0 := by
  intro h
  let y : α →₀ ℂ := x.mapRange (starRingEnd ℂ) (map_zero _)
  have hy : y ≠ 0 := fun hy0 => hx <| Finsupp.mapRange_injective _ (map_zero _)
    (star_injective : Function.Injective (star : ℂ → ℂ)) (hy0.trans (Finsupp.mapRange_zero).symm)
  have hprod : toPolynomial e x * toPolynomial (e ∘ r) y =
      toPolynomial e (x.sum fun a c => x.sum fun b d => Finsupp.single (op a (r b)) (c * conj d)) := by
    simp only [map_finsuppSum, toPolynomial_single]
    have h1 : toPolynomial e x = x.sum fun a c => monomial (e a) c := by
      simp [toPolynomial]
    have h2 : toPolynomial (e ∘ r) y = x.sum fun b d => monomial (e (r b)) (conj d) := by
      simp [toPolynomial, y, Finsupp.sum_mapRange_index]
    rw [h1, h2, Finsupp.sum_mul]
    simp only [Finsupp.mul_sum, monomial_mul, hop]
  rw [h, map_zero] at hprod
  exact mul_ne_zero (toPolynomial_ne_zero he hx) (toPolynomial_ne_zero (he.comp hr) hy) hprod

end UniversalPairing
