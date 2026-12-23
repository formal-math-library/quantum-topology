/-
The parameters `s`, `v` of the field of rational functions in two variables.
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Two indeterminates in a field of rational functions

In a field `K` which contains `ℚ[X₀, X₁]`, in particular in a field of fractions of this ring, the
units `s = X₀` and `v = X₁` satisfy no monomial relation: `s ^ a * v ^ b = 1` only for `a = b = 0`,
and the characteristic is zero.

## Main results

* `SkeinStructure.zpow_mul_zpow_eq_one_iff`: there is no monomial relation between `s` and `v`.
* `SkeinStructure.zpow_parameter_ne_one`: the unit `s` has infinite order.
* `SkeinStructure.charZero_of_algebra_mvPolynomial`: the characteristic of `K` is zero.
-/

noncomputable section

namespace SkeinStructure

open MvPolynomial

variable {K : Type*} [Field K] [Algebra (MvPolynomial (Fin 2) ℚ) K]
  [FaithfulSMul (MvPolynomial (Fin 2) ℚ) K]

variable (K) in
omit [FaithfulSMul (MvPolynomial (Fin 2) ℚ) K] in
/-- A field over `ℚ[X₀, X₁]`, in particular its field of fractions, has characteristic zero. -/
theorem charZero_of_algebra_mvPolynomial : CharZero K :=
  charZero_of_injective_ringHom
    (f := (algebraMap (MvPolynomial (Fin 2) ℚ) K).comp (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)))
    (RingHom.injective _)

variable {s v : Kˣ} (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0))
  (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1))
include hs hv

/-- The indeterminates `s` and `v` satisfy no monomial relation. -/
theorem zpow_mul_zpow_eq_one_iff {a b : ℤ} : s ^ a * v ^ b = 1 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have h' : s ^ a.toNat * v ^ b.toNat = s ^ (-a).toNat * v ^ (-b).toNat := by
    have h2 := congrArg (fun u => u * (s ^ ((-a).toNat : ℤ) * v ^ ((-b).toNat : ℤ))) h
    rw [one_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add] at h2
    rw [show a + ((-a).toNat : ℤ) = a.toNat by omega,
      show b + ((-b).toNat : ℤ) = b.toNat by omega] at h2
    simpa only [zpow_natCast] using h2
  have h3 := congrArg (fun u : Kˣ => (u : K)) h'
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, hs, hv, ← map_pow, ← map_mul] at h3
  have h4 := FaithfulSMul.algebraMap_injective (MvPolynomial (Fin 2) ℚ) K h3
  simp only [X_pow_eq_monomial, monomial_mul, one_mul] at h4
  have h5 := monomial_left_injective (R := ℚ) one_ne_zero h4
  have e0 := congrArg (fun f => f (0 : Fin 2)) h5
  have e1 := congrArg (fun f => f (1 : Fin 2)) h5
  simp at e0 e1
  omega

omit hv in
/-- The indeterminate `s` has infinite order. -/
theorem zpow_parameter_ne_one {n : ℤ} (hn : n ≠ 0) : s ^ n ≠ 1 := by
  have hX : algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 (X_ne_zero 1)
  intro h
  exact hn ((zpow_mul_zpow_eq_one_iff (v := Units.mk0 _ hX) hs rfl (a := n) (b := 0)).1
    (by simp [h])).1

end SkeinStructure
