import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Defs

/-!
# Scalars on the edges of a cube

Non-zero scalars on the edges of a cube that agree around every square come from non-zero scalars
on the vertices.
-/

namespace Canon.LinkHomology

open Finset

/-- Edge scalars with commuting squares are ratios of vertex scalars. -/
theorem exists_vertex_scalars {α K : Type*} [LinearOrder α] [CommGroupWithZero K]
    (a : α → Finset α → K) (hne : ∀ c B, c ∉ B → a c B ≠ 0)
    (hface : ∀ c d B, c ≠ d → c ∉ B → d ∉ B →
      a c B * a d (insert c B) = a d B * a c (insert d B)) :
    ∃ μ : Finset α → K, (∀ B, μ B ≠ 0) ∧ ∀ c B, c ∉ B → μ (insert c B) = a c B * μ B := by
  refine ⟨fun B => ∏ c ∈ B, a c (B.filter (· < c)),
    fun B => prod_ne_zero_iff.2 fun c _ => hne c _ (by simp), fun c B => ?_⟩
  induction B using Finset.induction_on_max with
  | empty => simp [filter_singleton]
  | insert m B hm ih =>
    intro hc
    dsimp only at ih ⊢
    simp only [mem_insert, not_or] at hc
    have hmB : m ∉ B := fun h => lt_irrefl m (hm m h)
    have hfm : (insert m B).filter (· < m) = B := by
      ext x
      simp only [mem_filter, mem_insert]
      exact ⟨fun h => h.1.resolve_left h.2.ne, fun h => ⟨Or.inr h, hm x h⟩⟩
    have hrest : ∀ x ∈ B, (insert m B).filter (· < x) = B.filter (· < x) := fun x hx => by
      rw [filter_insert, if_neg (hm x hx).not_gt]
    rcases lt_or_gt_of_ne hc.1 with hlt | hgt
    · have hout : m ∉ insert c B := by simp [hlt.ne', hmB]
      have hfm' : (insert c (insert m B)).filter (· < m) = insert c B := by
        rw [filter_insert, if_pos hlt, hfm]
      have hfc : ∀ x ∈ insert c B,
          (insert c (insert m B)).filter (· < x) = (insert c B).filter (· < x) := fun x hx => by
        have hxm : x < m := by
          rcases mem_insert.1 hx with rfl | hx
          · exact hlt
          · exact hm x hx
        rw [insert_comm, filter_insert, if_neg hxm.not_gt]
      rw [show (∏ x ∈ insert c (insert m B), a x ((insert c (insert m B)).filter (· < x))) =
          a m (insert c B) * ∏ x ∈ insert c B, a x ((insert c B).filter (· < x)) by
        rw [Finset.prod_congr (insert_comm c m B) fun _ _ => rfl, prod_insert hout, hfm']
        exact congrArg _ (prod_congr rfl fun x hx => by rw [hfc x hx])]
      rw [ih hc.2, prod_insert hmB, hfm,
        Finset.prod_congr rfl fun x hx => congrArg (a x) (hrest x hx), ← mul_assoc, ← mul_assoc,
        mul_comm (a m (insert c B)), hface c m B hc.1 hc.2 hmB, mul_comm (a m B)]
    · rw [prod_insert (a := c) (s := insert m B) (by simp [hc.1, hc.2]), filter_insert,
        if_neg (lt_irrefl c),
        filter_true_of_mem fun x hx => ?_]
      · refine congrArg _ (prod_congr rfl fun x hx => ?_)
        have hxc : x < c := by
          rcases mem_insert.1 hx with rfl | hx
          · exact hgt
          · exact (hm x hx).trans hgt
        rw [filter_insert, if_neg hxc.not_gt]
      · rcases mem_insert.1 hx with rfl | hx
        · exact hgt
        · exact (hm x hx).trans hgt

end Canon.LinkHomology
