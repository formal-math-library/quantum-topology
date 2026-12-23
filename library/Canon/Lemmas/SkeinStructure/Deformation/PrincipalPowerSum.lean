/-
The principal specialisation of the power sums.
-/
import Canon.Lemmas.SkeinStructure.Interface.Macdonald
import Canon.Lemmas.SymmetricFunction.PowerSumPlethysm
import Canon.SymmetricFunction.Macdonald
import Mathlib.Tactic.LinearCombination

/-!
# The principal specialisation of the power sums

With `f_m = ∏_(i < m) (1 - a t^i) / (1 - t^(i + 1))` one has the recursion
`m f_m = ∑_(i = 1)^m (1 - a^i) / (1 - t^i) f_(m - i)`, so the principal specialisation takes
`p_k` to `(1 - a^k) / (1 - t^k)`.

## Main results

* `SkeinStructure.Deformation.principalSpecialization_powerSum`: the value at `p_k`.
-/

noncomputable section

namespace SkeinStructure.Deformation

open Finset SymmetricFunction

variable {K : Type*} [Field K] (t a : K)

/-- The value of the principal specialisation at a complete function. -/
theorem principalSpecialization_complete (m : ℕ) :
    principalSpecialization t a (complete K (m : ℤ)) =
      ∏ i ∈ range m, (1 - a * t ^ i) * (1 - t ^ (i + 1))⁻¹ := by
  cases m with
  | zero => rw [SymmetricFunction.complete_zero, map_one, prod_range_zero]
  | succ m =>
    rw [SymmetricFunction.complete_succ, principalSpecialization_X]
    rfl

/-- A sequence with the recursion of the complete functions at a principal point obeys the Newton
identities with the power sums `(1 - a^i) / (1 - t^i)`. -/
theorem natCast_mul_eq_sum_principal (ht : ∀ k, 0 < k → t ^ k ≠ 1) {f : ℕ → K}
    (h : ∀ m, (1 - t ^ (m + 1)) * f (m + 1) = (1 - a * t ^ m) * f m) (m : ℕ) :
    (m : K) * f m =
      ∑ i ∈ range m, (1 - a ^ (i + 1)) / (1 - t ^ (i + 1)) * f (m - (i + 1)) := by
  have hne : ∀ k : ℕ, 1 - t ^ (k + 1) ≠ 0 := fun k => sub_ne_zero.2 (ht _ k.succ_pos).symm
  set G : ℕ → K := fun m => ∑ j ∈ range (m + 1), a ^ (m - j) * f j with hG
  have hGsucc : ∀ m, G (m + 1) = a * G m + f (m + 1) := fun m => by
    simp only [hG]
    rw [sum_range_succ _ (m + 1), Nat.sub_self, pow_zero, one_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_assoc, ← pow_succ', Nat.succ_sub (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  have hGval : ∀ m, (1 - a) * G m = (1 - a * t ^ m) * f m := fun m => by
    induction m with
    | zero => simp [hG]
    | succ m ih =>
      rw [hGsucc]
      linear_combination a * ih - a * h m
  set E : ℕ → K := fun m => ∑ i ∈ range m, (1 - a ^ (i + 1)) * f (m - (i + 1)) with hE
  have hEsucc : ∀ m, E (m + 1) - E m = (1 - a) * G m := fun m => by
    simp only [hE, hG]
    rw [sum_range_succ' _ m, ← sum_range_reflect (fun j => a ^ (m - j) * f j) (m + 1),
      sum_range_succ' _ m, mul_add, add_sub_right_comm, ← sum_sub_distrib, mul_sum]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.1 hi
      rw [show m + 1 - 1 - (i + 1) = m - (i + 1) by omega,
        show m - (m - (i + 1)) = i + 1 by omega, show m + 1 - (i + 1 + 1) = m - (i + 1) by omega]
      ring
    · simp
  induction m with
  | zero => simp
  | succ m ih =>
    refine mul_left_cancel₀ (hne m) ?_
    set D := ∑ i ∈ range m, (1 - a ^ (i + 1)) / (1 - t ^ (i + 1)) * f (m - (i + 1)) with hD
    have key : (1 - t ^ (m + 1)) *
          ∑ i ∈ range (m + 1), (1 - a ^ (i + 1)) / (1 - t ^ (i + 1)) * f (m + 1 - (i + 1)) =
        (1 - a * t ^ m) * D + (E (m + 1) - E m) := by
      have hlast : (1 - t ^ (m + 1)) * ((1 - a ^ (m + 1)) / (1 - t ^ (m + 1)) *
          f (m + 1 - (m + 1))) = (1 - a ^ (m + 1)) * f (m + 1 - (m + 1)) := by
        rw [← mul_assoc, mul_div_cancel₀ _ (hne m)]
      rw [hD, mul_sum, sum_range_succ _ m, hlast]
      simp only [hE]
      rw [sum_range_succ _ m, mul_sum, add_sub_right_comm, ← sum_sub_distrib, ← add_assoc,
        ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨j, rfl⟩ : ∃ j, m = i + 1 + j := ⟨m - (i + 1), by
        have := mem_range.1 hi
        omega⟩
      rw [show i + 1 + j + 1 - (i + 1) = j + 1 by omega, show i + 1 + j - (i + 1) = j by omega]
      have hP := div_mul_cancel₀ (1 - a ^ (i + 1)) (hne i)
      simp only [pow_add, pow_one] at hP ⊢
      linear_combination (f (j + 1) - f j) * hP +
        (1 - a ^ i * a) / (1 - t ^ i * t) * (t ^ i * t) * h j
    rw [key, hEsucc, hGval, ← ih, Nat.cast_succ]
    linear_combination ((m : K) + 1) * h m

/-- **The principal specialisation of the power sums.** -/
theorem principalSpecialization_powerSum (ht : ∀ k, 0 < k → t ^ k ≠ 1) (k : ℕ) (hk : 0 < k) :
    principalSpecialization t a (powerSum K k) = (1 - a ^ k) / (1 - t ^ k) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    set f : ℕ → K := fun m => principalSpecialization t a (complete K (m : ℤ)) with hf
    have hrec : ∀ m, (1 - t ^ (m + 1)) * f (m + 1) = (1 - a * t ^ m) * f m := fun m => by
      have h1 : 1 - t ^ (m + 1) ≠ 0 := sub_ne_zero.2 (ht _ m.succ_pos).symm
      simp only [hf, principalSpecialization_complete, prod_range_succ]
      field_simp
    have h := natCast_mul_eq_sum_principal t a ht (f := f) hrec (k + 1)
    have hN := congrArg (principalSpecialization t a) (succ_mul_complete K k)
    rw [map_mul, map_natCast, map_sum] at hN
    simp only [map_mul] at hN
    simp only [hf] at h
    rw [h, sum_range_succ, sum_range_succ, Nat.sub_self, Nat.sub_self,
      SymmetricFunction.complete_zero, map_one, mul_one, mul_one] at hN
    refine (add_left_cancel (hN.trans (congrArg (· + _) ?_))).symm
    refine sum_congr rfl fun i hi => ?_
    rw [ih i (mem_range.1 hi) i.succ_pos, show k + 1 - (i + 1) = k - i by omega]

end SkeinStructure.Deformation

end
