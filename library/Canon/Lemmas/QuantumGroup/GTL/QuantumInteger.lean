/-
A quantum integer times v - v⁻¹.
-/
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# A quantum integer times v - v⁻¹
-/

noncomputable section

open Finset
namespace QuantumGroup.GTL

/-- `[n]_v (v - v⁻¹) = v^n - v^{-n}`. -/
theorem qInt_mul_sub {R : Type*} [CommRing R] (v : Rˣ) (n : ℤ) :
    qInt v n * ((v : R) - ((v⁻¹ : Rˣ) : R)) =
      ((v ^ n : Rˣ) : R) - ((v ^ (-n) : Rˣ) : R) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  all_goals
    have key : (∑ k ∈ range m, ((v ^ ((m : ℤ) - 1 - 2 * (k : ℤ)) : Rˣ) : R)) *
        ((v : R) - ((v⁻¹ : Rˣ) : R)) = ((v ^ (m : ℤ) : Rˣ) : R) - ((v ^ (-(m : ℤ)) : Rˣ) : R) := by
      rw [sum_mul, show ((v ^ (m : ℤ) : Rˣ) : R) - ((v ^ (-(m : ℤ)) : Rˣ) : R) =
        ((v ^ ((m : ℤ) - 2 * ((0 : ℕ) : ℤ)) : Rˣ) : R) - ((v ^ ((m : ℤ) - 2 * (m : ℤ)) : Rˣ) : R)
        by ring_nf, ← sum_range_sub' (fun k : ℕ => ((v ^ ((m : ℤ) - 2 * (k : ℤ)) : Rˣ) : R))]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sub, ← Units.val_mul, ← Units.val_mul, ← zpow_add_one, ← zpow_sub_one]
      push_cast
      ring_nf
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [qInt]
    rw [qInt]
  · rw [Int.natAbs_natCast, Int.sign_natCast_of_ne_zero hm.ne', Int.cast_one, one_mul, key]
  · rw [Int.natAbs_neg, Int.natAbs_natCast, Int.sign_neg,
      Int.sign_natCast_of_ne_zero hm.ne', Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul, key,
      neg_sub, neg_neg]

end QuantumGroup.GTL
