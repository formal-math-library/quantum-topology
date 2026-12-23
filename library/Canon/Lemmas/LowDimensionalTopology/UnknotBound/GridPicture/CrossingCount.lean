/-
The number of crossings of the picture of a grid diagram.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Counting crossings of a grid picture

In the picture of a grid diagram a crossing is a vertical segment strictly between the two columns
of a horizontal segment.  If `σ` sends a column to the column at the other end of the horizontal
segment leaving it, the pairs (column, segment) of this kind number at most `(n - 1) ^ 2 / 2`: at
most twice the number of columns on either side spans a given column.

## Main results

* `LowDimensionalTopology.two_mul_card_spanning_le`.
-/

open Finset

namespace LowDimensionalTopology

variable {n : ℕ}

/-- The sum over the columns of four times the distance to the nearer side is at most
`(n - 1) ^ 2`. -/
theorem sum_four_mul_min_le (n : ℕ) :
    ∑ j ∈ range n, 4 * min j (n - 1 - j) ≤ (n - 1) ^ 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih _ =>
    rw [sum_range_succ' _ (m + 1), sum_range_succ]
    have e : ∀ j ∈ range m, 4 * min (j + 1) (m + 2 - 1 - (j + 1)) =
        4 * min j (m - 1 - j) + 4 := fun j hj => by
      have := mem_range.1 hj
      omega
    rw [sum_congr rfl e, sum_add_distrib, sum_const, card_range, smul_eq_mul]
    rcases m with _ | p
    · simp
    · simp only [Nat.add_sub_cancel, show p + 1 + 2 - 1 = p + 2 by omega] at ih ⊢
      have e' : (p + 2) ^ 2 = p ^ 2 + (p + 1) * 4 := by ring
      simp
      omega

/-- The columns in a set have at most as many members as the set of their values. -/
theorem card_filter_val_le (σ : Equiv.Perm (Fin n)) (p : ℕ → Prop) [DecidablePred p] {B : ℕ}
    {S : Finset ℕ} (hS : S.card ≤ B) (hp : ∀ v < n, p v → v ∈ S) :
    (univ.filter fun k : Fin n => p (σ k).val).card ≤ B := by
  refine le_trans ?_ hS
  exact card_le_card_of_injOn (fun k => (σ k).val)
    (fun k hk => hp _ (σ k).isLt (mem_filter.1 hk).2)
    fun a _ b _ h => σ.injective (Fin.ext h)

/-- **The crossing count.**  For a permutation `σ` of `n` columns, twice the number of pairs of a
column `j` and a column `k` with `j` strictly between `k` and `σ k` is at most `(n - 1) ^ 2`. -/
theorem two_mul_card_spanning_le (σ : Equiv.Perm (Fin n)) :
    2 * (univ.filter fun jk : Fin n × Fin n =>
      jk.2 < jk.1 ∧ jk.1 < σ jk.2 ∨ σ jk.2 < jk.1 ∧ jk.1 < jk.2).card ≤ (n - 1) ^ 2 := by
  have hfib : ∀ j : Fin n, (univ.filter fun k : Fin n =>
      k < j ∧ j < σ k ∨ σ k < j ∧ j < k).card ≤ 2 * min j.val (n - 1 - j.val) := by
    intro j
    rw [← Nat.mul_min_mul_left, le_min_iff]
    constructor
    · have h₁ := card_filter_val_le (Equiv.refl (Fin n)) (· < j.val) (card_range j.val).le
        fun v _ hv => mem_range.2 hv
      have h₂ := card_filter_val_le σ (· < j.val) (card_range j.val).le
        fun v _ hv => mem_range.2 hv
      refine le_trans ((card_le_card ?_).trans (card_union_le _ _)) (by omega :
        (univ.filter fun k : Fin n => (Equiv.refl (Fin n) k).val < j.val).card +
          (univ.filter fun k : Fin n => (σ k).val < j.val).card ≤ 2 * j.val)
      intro k hk
      simp only [mem_filter, mem_union, mem_univ, true_and, Equiv.refl_apply,
        Fin.val_fin_lt] at hk ⊢
      rcases hk with h | h
      exacts [Or.inl h.1, Or.inr h.1]
    · have hS : (Finset.Ioo j.val n).card ≤ n - 1 - j.val := by rw [Nat.card_Ioo]; omega
      have h₁ := card_filter_val_le (Equiv.refl (Fin n)) (j.val < ·) hS fun v hv hv' =>
          mem_Ioo.2 ⟨hv', hv⟩
      have h₂ := card_filter_val_le σ (j.val < ·) hS fun v hv hv' => mem_Ioo.2 ⟨hv', hv⟩
      refine le_trans ((card_le_card ?_).trans (card_union_le _ _)) (by omega :
        (univ.filter fun k : Fin n => j.val < (Equiv.refl (Fin n) k).val).card +
          (univ.filter fun k : Fin n => j.val < (σ k).val).card ≤ 2 * (n - 1 - j.val))
      intro k hk
      simp only [mem_filter, mem_union, mem_univ, true_and, Equiv.refl_apply,
        Fin.val_fin_lt] at hk ⊢
      rcases hk with h | h
      exacts [Or.inr h.2, Or.inl h.2]
  calc 2 * (univ.filter fun jk : Fin n × Fin n =>
        jk.2 < jk.1 ∧ jk.1 < σ jk.2 ∨ σ jk.2 < jk.1 ∧ jk.1 < jk.2).card
      = 2 * ∑ j : Fin n, (univ.filter fun k : Fin n =>
          k < j ∧ j < σ k ∨ σ k < j ∧ j < k).card := by
        simp only [card_filter, Fintype.sum_prod_type]
    _ ≤ 2 * ∑ j : Fin n, 2 * min j.val (n - 1 - j.val) := by gcongr with j; exact hfib j
    _ = ∑ j ∈ range n, 4 * min j (n - 1 - j) := by
        rw [mul_sum, Fin.sum_univ_eq_sum_range (fun j => 2 * (2 * min j (n - 1 - j))) n]
        exact sum_congr rfl fun j _ => by ring
    _ ≤ (n - 1) ^ 2 := sum_four_mul_min_le n

end LowDimensionalTopology
