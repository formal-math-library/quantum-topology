import Canon.Lemmas.QuantumGroup.IntegrableRootFormBar
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.QuantumGroup.Restricted
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Denominators of the rational form of the negative part

Let `A = ℤ[q, q⁻¹]` and `A' = ℚ[q, q⁻¹]`.  The form of the negative part of the quantum group
over `A'` is Lusztig's form over `A` up to denominators that are non-zero integers.

* `QuantumGroup.exists_int_mul_mem_laurentSubalgebra`: a Laurent polynomial with rational
  coefficients has a non-zero integer multiple with integer coefficients.
* `QuantumGroup.LusztigAlgebraB.exists_int_smul_mem_integralForm`: an element of the form of
  the negative part over `A'` has a non-zero integer multiple in Lusztig's form over `A`.
-/

open scoped TensorProduct

namespace QuantumGroup

/-- A Laurent polynomial with rational coefficients has a non-zero integer multiple with integer
coefficients. -/
theorem exists_int_mul_mem_laurentSubalgebra {a : RatFunc ℚ} (ha : a ∈ laurentSubalgebra ℚ ℚ) :
    ∃ m : ℤ, m ≠ 0 ∧ (m : RatFunc ℚ) * a ∈ laurentSubalgebra ℤ ℚ := by
  unfold laurentSubalgebra at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    exact ⟨1, one_ne_zero, by
      rw [Int.cast_one, one_mul]
      exact Algebra.subset_adjoin hx⟩
  | algebraMap r =>
    refine ⟨r.den, by exact_mod_cast r.den_ne_zero, ?_⟩
    have h : ((r.den : ℤ) : RatFunc ℚ) * (r : RatFunc ℚ) = ((r.num : ℤ) : RatFunc ℚ) := by
      have h1 := congrArg (fun x : ℚ => (x : RatFunc ℚ)) (Rat.den_mul_eq_num r)
      push_cast at h1
      exact_mod_cast h1
    rw [eq_ratCast, h]
    exact intCast_mem _ _
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, hmx⟩ := hx
    obtain ⟨k, hk, hky⟩ := hy
    refine ⟨m * k, mul_ne_zero hm hk, ?_⟩
    have h : ((m * k : ℤ) : RatFunc ℚ) * (x + y) =
        (k : RatFunc ℚ) * ((m : RatFunc ℚ) * x) + (m : RatFunc ℚ) * ((k : RatFunc ℚ) * y) := by
      push_cast
      ring
    rw [h]
    exact add_mem (mul_mem (intCast_mem _ _) hmx) (mul_mem (intCast_mem _ _) hky)
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm, hmx⟩ := hx
    obtain ⟨k, hk, hky⟩ := hy
    refine ⟨m * k, mul_ne_zero hm hk, ?_⟩
    have h : ((m * k : ℤ) : RatFunc ℚ) * (x * y) =
        ((m : RatFunc ℚ) * x) * ((k : RatFunc ℚ) * y) := by
      push_cast
      ring
    rw [h]
    exact mul_mem hmx hky

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- An element of the form of the negative part over `ℚ[q, q⁻¹]` has a non-zero integer multiple
in Lusztig's form over `ℤ[q, q⁻¹]`. -/
theorem exists_int_smul_mem_integralForm {P : LusztigAlgebraB C} (hP : P ∈ rationalForm C) :
    ∃ m : ℤ, m ≠ 0 ∧ (m : RatFunc ℚ) • P ∈ integralForm C := by
  have hint : ∀ (k : ℤ) {Q : LusztigAlgebraB C}, Q ∈ integralForm C →
      (k : RatFunc ℚ) • Q ∈ integralForm C := fun k Q hQ =>
    (integralForm C).smul_mem hQ (⟨(k : RatFunc ℚ), intCast_mem _ k⟩ : laurentSubalgebra ℤ ℚ)
  unfold rationalForm dividedPowerSubalgebra at hP
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    exact ⟨1, one_ne_zero, by
      rw [Int.cast_one, one_smul]
      exact Algebra.subset_adjoin hx⟩
  | algebraMap a =>
    obtain ⟨m, hm, hma⟩ := exists_int_mul_mem_laurentSubalgebra a.2
    refine ⟨m, hm, ?_⟩
    have h : (m : RatFunc ℚ) • algebraMap (laurentSubalgebra ℚ ℚ) (LusztigAlgebraB C) a =
        algebraMap (laurentSubalgebra ℤ ℚ) (LusztigAlgebraB C)
          ⟨(m : RatFunc ℚ) * (a : RatFunc ℚ), hma⟩ := by
      show (m : RatFunc ℚ) • algebraMap (RatFunc ℚ) (LusztigAlgebraB C) (a : RatFunc ℚ) =
        algebraMap (RatFunc ℚ) (LusztigAlgebraB C) ((m : RatFunc ℚ) * (a : RatFunc ℚ))
      rw [map_mul, Algebra.smul_def]
    rw [h]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, hmx⟩ := hx
    obtain ⟨k, hk, hky⟩ := hy
    refine ⟨m * k, mul_ne_zero hm hk, ?_⟩
    have h : ((m * k : ℤ) : RatFunc ℚ) • (x + y) =
        (k : RatFunc ℚ) • ((m : RatFunc ℚ) • x) + (m : RatFunc ℚ) • ((k : RatFunc ℚ) • y) := by
      rw [smul_smul, smul_smul, smul_add]
      push_cast
      rw [mul_comm (k : RatFunc ℚ) (m : RatFunc ℚ)]
    rw [h]
    exact add_mem (hint k hmx) (hint m hky)
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm, hmx⟩ := hx
    obtain ⟨k, hk, hky⟩ := hy
    refine ⟨m * k, mul_ne_zero hm hk, ?_⟩
    have h : ((m * k : ℤ) : RatFunc ℚ) • (x * y) =
        ((m : RatFunc ℚ) • x) * ((k : RatFunc ℚ) • y) := by
      rw [smul_mul_smul_comm]
      push_cast
      rfl
    rw [h]
    exact mul_mem hmx hky

end LusztigAlgebraB

end QuantumGroup
