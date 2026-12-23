/-
Every non-empty Young diagram is an upper cover.
-/
import Canon.Lemmas.Young.Covers

/-!
# Diagrams as upper covers

Removing a maximal cell of a non-empty Young diagram leaves a diagram that it covers.

## Main statement

* `SkeinStructure.exists_mem_upperCovers`: a non-empty diagram is an upper cover.
-/

namespace SkeinStructure

/-- A non-empty diagram covers a diagram. -/
theorem exists_mem_upperCovers {ν : YoungDiagram} (h : ν.card ≠ 0) :
    ∃ μ : YoungDiagram, ν ∈ μ.upperCovers ∧ μ.card + 1 = ν.card := by
  obtain ⟨c, hc, hmax⟩ := ν.cells.exists_maximal (Finset.card_pos.1 (Nat.pos_of_ne_zero h))
  have hout : ∀ b, c ≤ b → b ≠ c → b ∉ ν := fun b h1 h2 hm =>
    h2 (le_antisymm (hmax ((YoungDiagram.mem_cells _).2 hm) h1) h1)
  set μ := ν.eraseCell c (hout _ ⟨Nat.le_succ _, le_rfl⟩ (by simp [Prod.ext_iff]))
    (hout _ ⟨le_rfl, Nat.le_succ _⟩ (by simp [Prod.ext_iff]))
  have hμ : μ.card + 1 = ν.card := by
    show (ν.cells.erase c).card + 1 = ν.cells.card
    exact Finset.card_erase_add_one hc
  exact ⟨μ, YoungDiagram.mem_upperCovers.2
    ⟨YoungDiagram.cells_subset_iff.1 (Finset.erase_subset _ _), hμ.symm⟩, hμ⟩

end SkeinStructure
