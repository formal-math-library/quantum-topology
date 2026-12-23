import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Klein.FieldSecondRight
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Klein.Tabulations

/-!
# A flat field from `α ᾱ` times `shiftSecond` to the square

The table of the field passes the test of the intertwining equations, by evaluation on residues.

## Main results

* `FarTopology.Subfactor.Klein.exists_flat_shiftSecond_right`
-/

open SmallIndexSubfactors Subfactor

namespace FarTopology.Subfactor.Klein

/-- The rows of the source. -/
noncomputable def shiftSecondRightTab :=
  algebraTab.comp
    (GraphTable.Automorphism.tabulation upper_check shiftSecond_check)
    num_injective (GraphTable.upperGauge_pos upper_check)
    (GraphTable.upperGauge_pos upper_check)

/-- The intertwining equations of `shiftSecondFieldRight`, decided on residues. -/
theorem equations_shiftSecondFieldRight :
    ∀ f ∈ squareTab.edges, ∀ j, SparseRow.entry (GoldenCell.coding 1).val
      (SparseRow.fieldRow shiftSecondRightTab.rows squareTab.rows shiftSecondFieldRight.get
        squareTab.κ (-shiftSecondRightTab.κ) f) j = 0 := by
  refine GoldenResidue.entry_fieldRow_eq_zero
    ((GoldenResidue.evaluated_table (B := 2 ^ 12) (T := algebraRows) (by decide +kernel)).comp
      (GoldenResidue.evaluated_tabulation upper_check shiftSecond_check) _ _ _)
    evaluated_squareTab (Bc := 2 ^ 8) (H := 2 ^ 40) (by decide +kernel)
    (Nat.le_of_ble_eq_true (by decide +kernel)) (Nat.le_of_ble_eq_true (by decide +kernel)) ?_
  decide +kernel

/-- **A non-zero flat field from `α ᾱ` times `shiftSecond` to the square.** -/
theorem exists_flat_shiftSecond_right :
    ∃ x, x ∈ Connection.Flat
      ((conn.comp conn.dual).comp (GraphTable.Automorphism.conn upper_check shiftSecond_check))
      ((conn.comp conn.dual).comp (conn.comp conn.dual)) ∧ x ≠ 0 :=
  shiftSecondRightTab.exists_mem_flat_ne_zero squareTab num_injective num_injective
    (c := shiftSecondFieldRight.get) (f₀ := 32431) (e₀ := 652) (by decide +kernel)
    equations_shiftSecondFieldRight

end FarTopology.Subfactor.Klein
