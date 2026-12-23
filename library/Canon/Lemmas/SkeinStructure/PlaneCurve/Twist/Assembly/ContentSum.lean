/-
A bound for the sum of the contents of a Young diagram.
-/
import Canon.Combinatorics.Young.ContentSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The content sum of a diagram of `n` cells

Each cell to the left of a cell in its row gives one pair of cells, so the sum of the column
indices, and with it the content sum, is at most the number of pairs.

## Main statement

* `SkeinStructure.PlaneCurve.contentSum_le`: the content sum is at most `n.choose 2`.
-/

open Finset

namespace SkeinStructure.PlaneCurve

/-- The content sum of a diagram is at most the number of pairs of its cells. -/
theorem contentSum_le (μ : YoungDiagram) :
    μ.contentSum ≤ (μ.cells.card.choose 2 : ℕ) := by
  have key : ∑ c ∈ μ.cells, c.2 ≤ μ.cells.card.choose 2 := by
    calc ∑ c ∈ μ.cells, c.2 = (μ.cells.sigma fun c => range c.2).card := by simp [card_sigma]
      _ ≤ (μ.cells.powersetCard 2).card := by
          refine card_le_card_of_injOn (fun x => {(x.1.1, x.2), x.1}) ?_ ?_
          · rintro ⟨c, k⟩ h
            simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range] at h
            obtain ⟨hc, hk⟩ := h
            simp only [mem_coe, mem_powersetCard, insert_subset_iff, singleton_subset_iff]
            refine ⟨⟨?_, hc⟩, card_pair fun e => ?_⟩
            · rw [YoungDiagram.mem_cells] at hc ⊢
              exact μ.up_left_mem le_rfl hk.le hc
            · have : k = c.2 := congrArg Prod.snd e
              omega
          · rintro ⟨c, k⟩ h ⟨d, m⟩ h' e
            simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range] at h h'
            obtain ⟨-, hk⟩ := h
            obtain ⟨-, hm⟩ := h'
            have hd : d = (c.1, k) ∨ d = c := by
              simpa using (Finset.ext_iff.1 e d).2 (by simp)
            have hc : c = (d.1, m) ∨ c = d := by
              simpa using (Finset.ext_iff.1 e c).1 (by simp)
            have hk' : (c.1, k) = (d.1, m) ∨ (c.1, k) = d := by
              simpa using (Finset.ext_iff.1 e (c.1, k)).1 (by simp)
            simp only [Prod.ext_iff] at hd hc hk'
            obtain rfl : c = d := Prod.ext (by omega) (by omega)
            obtain rfl : k = m := by omega
            rfl
      _ = μ.cells.card.choose 2 := card_powersetCard _ _
  calc μ.contentSum ≤ ∑ c ∈ μ.cells, (c.2 : ℤ) :=
        sum_le_sum fun c _ => by omega
    _ ≤ _ := by exact_mod_cast key

end SkeinStructure.PlaneCurve
