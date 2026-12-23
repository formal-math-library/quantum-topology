import Canon.Other.Proofs.Braid.Basic
import Mathlib.Algebra.Group.Commute.Basic

/-!
# Composites of inclusions and shifts of braids

Straight strands added in several steps are added at once.

## Main results

* `Canon.BraidGroup.shift_one_shift`
* `Canon.BraidGroup.shift_one_inclusion`
* `Canon.BraidGroup.shift_shift_one`
* `Canon.BraidGroup.inclusion_shift_eq`
* `Canon.BraidGroup.commute_inclusion_shift`
-/

namespace Canon.BraidGroup

variable {l m n : ℕ}

/-- One strand on the left of shifted strands shifts them once more. -/
theorem shift_one_shift {k : ℕ} (h : k + l ≤ m) (h' : 1 + m ≤ n) (b : BraidGroup l) :
    shift 1 h' (shift k h b) = shift (k + 1) (by omega) b := by
  induction b using induction_on with
  | one => simp
  | σ_mul i b ih => simp [ih, Nat.add_comm 1, Nat.add_right_comm]
  | inv_σ_mul i b ih => simp [ih, Nat.add_comm 1, Nat.add_right_comm]

/-- One strand on the left of straight strands added on the right. -/
theorem shift_one_inclusion (h : l ≤ m) (h' : 1 + m ≤ n) (b : BraidGroup l) :
    shift 1 h' (inclusion h b) =
      inclusion (show l + 1 ≤ n by omega) (shift 1 (show 1 + l ≤ l + 1 by omega) b) := by
  induction b using induction_on with
  | one => simp
  | σ_mul i b ih => simp [ih]
  | inv_σ_mul i b ih => simp [ih]

/-- A shift after a shift by one place. -/
theorem shift_shift_one {k : ℕ} (h : 1 + l ≤ m) (h' : k + m ≤ n) (b : BraidGroup l) :
    shift k h' (shift 1 h b) = shift (k + 1) (by omega) b := by
  induction b using induction_on with
  | one => simp
  | σ_mul i b ih => simp [ih, Nat.add_assoc]
  | inv_σ_mul i b ih => simp [ih, Nat.add_assoc]

/-- Straight strands added on the right of shifted strands. -/
theorem inclusion_shift_eq {k : ℕ} (h : k + l ≤ m) (h' : m ≤ n) (b : BraidGroup l) :
    inclusion h' (shift k h b) = shift k (h.trans h') b := by
  induction b using induction_on with
  | one => simp
  | σ_mul i b ih => simp [ih]
  | inv_σ_mul i b ih => simp [ih]

/-- A shift after a shift. -/
theorem shift_shift {i j : ℕ} (h : j + l ≤ m) (h' : i + m ≤ n) (b : BraidGroup l) :
    shift i h' (shift j h b) = shift (i + j) (by omega) b := by
  induction b using induction_on with
  | one => simp
  | σ_mul a b ih => simp [ih, Nat.add_assoc]
  | inv_σ_mul a b ih => simp [ih, Nat.add_assoc]

/-- A shift of strands with straight strands on their right. -/
theorem shift_inclusion {i : ℕ} (h : l ≤ m) (h' : i + m ≤ n) (b : BraidGroup l) :
    shift i h' (inclusion h b) = shift i (by omega) b := by
  induction b using induction_on with
  | one => simp
  | σ_mul a b ih => simp [ih]
  | inv_σ_mul a b ih => simp [ih]

/-- Braids on separate blocks of strands commute. -/
theorem commute_inclusion_shift {k : ℕ} (hl : l ≤ k) (h : l ≤ n) (h' : k + m ≤ n)
    (a : BraidGroup l) (b : BraidGroup m) : Commute (inclusion h a) (shift k h' b) := by
  have key : ∀ (i : Fin (l - 1)) (b : BraidGroup m),
      Commute (inclusion h (σ i)) (shift k h' b) := fun i b => by
    induction b using induction_on with
    | one => simp
    | σ_mul j b ih =>
      rw [map_mul]
      refine Commute.mul_right ?_ ih
      rw [inclusion_σ, shift_σ]
      exact commute_σ (Or.inl (by have := i.isLt; simp; omega))
    | inv_σ_mul j b ih =>
      rw [map_mul, map_inv]
      refine Commute.mul_right ?_ ih
      rw [inclusion_σ, shift_σ]
      exact Commute.inv_right (commute_σ (Or.inl (by have := i.isLt; simp; omega)))
  induction a using induction_on with
  | one => simp
  | σ_mul i a ih => rw [map_mul]; exact (key i b).mul_left ih
  | inv_σ_mul i a ih =>
    rw [map_mul, map_inv]
    exact Commute.mul_left (Commute.inv_left (key i b)) ih

end Canon.BraidGroup
