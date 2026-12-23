/-
Exponential series multiplied by powers of `q̃`.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exponential series multiplied by powers of `q̃`

Let `q̃ = exp (-2 π i / τ)`.  Multiplying `exp (v / (2 π i τ)) φ(τ)` by `q̃ ^ m` adds `4 π² m` to the
exponent `v`.  The points `(v - w) / (2 π i) + 2 π i k` of two exponents are then renumbered, and
sums over the points on a ray are the same sums in another order.

## Main results

* `Supplements.TwistedExponents.point_eq`: the points of two changed exponents.
* `Supplements.TwistedExponents.hasSum_iff`: the sums over renumbered points.
-/

open Complex

open scoped Real

namespace Supplements.TwistedExponents

/-- Multiplication by `q̃ ^ m` adds `4 π² m` to the exponent. -/
theorem exp_eq {τ : ℂ} (hτ : τ ≠ 0) (v : ℂ) (m : ℤ) :
    exp ((v + 4 * π ^ 2 * m) / (2 * π * I * τ)) =
      exp (-2 * π * I / τ) ^ m * exp (v / (2 * π * I * τ)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [← exp_int_mul, ← exp_add]
  congr 1
  field_simp
  linear_combination (4 * π ^ 2 * m : ℂ) * I_sq

/-- The points of two exponents that are changed by `4 π² m` and by `4 π² n` are those of the
exponents themselves, with the number `k - m + n` in place of `k`. -/
theorem point_eq (v w : ℂ) (m n k : ℤ) :
    (v + 4 * π ^ 2 * m - (w + 4 * π ^ 2 * n)) / (2 * π * I) + 2 * π * I * k =
      (v - w) / (2 * π * I) + 2 * π * I * (k - m + n : ℤ) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  linear_combination (4 * π ^ 2 * (m - n) : ℂ) * I_sq

/-- A sum over a set of pairs `(j, k)` is the sum over the pairs that lie in the set after `k` is
replaced by `k - c + m j`. -/
theorem hasSum_iff {J : Type*} (m : J → ℤ) (c : ℤ) {A B : Set (J × ℤ)}
    (h : ∀ p, p ∈ A ↔ (p.1, p.2 - c + m p.1) ∈ B) (f : J × ℤ → ℂ) (s : ℂ) :
    HasSum (fun p : A => f (p.1.1, p.1.2 - c + m p.1.1)) s ↔ HasSum (fun p : B => f p.1) s := by
  let e : J × ℤ ≃ J × ℤ :=
    { toFun := fun p => (p.1, p.2 - c + m p.1)
      invFun := fun p => (p.1, p.2 - m p.1 + c)
      left_inv := fun p => Prod.ext rfl (by dsimp only; omega)
      right_inv := fun p => Prod.ext rfl (by dsimp only; omega) }
  exact (e.subtypeEquiv h).hasSum_iff (f := fun p : B => f p.1)

end Supplements.TwistedExponents
