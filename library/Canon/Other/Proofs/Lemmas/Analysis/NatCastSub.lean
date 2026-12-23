import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Distinct indices are one apart
-/

namespace Canon

/-- Two different elements of `Fin n` are at least one apart as real numbers. -/
theorem one_le_abs_natCast_sub {n : ℕ} {p q : Fin n} (h : p ≠ q) :
    (1 : ℝ) ≤ |((p : ℕ) : ℝ) - (q : ℕ)| := by
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h' | h'
  · have : ((p : ℕ) : ℝ) + 1 ≤ (q : ℕ) := by exact_mod_cast h'
    exact le_abs.2 (Or.inr (by linarith))
  · have : ((q : ℕ) : ℝ) + 1 ≤ (p : ℕ) := by exact_mod_cast h'
    exact le_abs.2 (Or.inl (by linarith))

end Canon
