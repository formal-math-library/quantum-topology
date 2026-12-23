import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Cyclic.FieldTwoRight
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Cyclic.Tabulations

/-!
# A flat field from `α ᾱ` times `shiftTwo` to the square

The table of the field passes the test of the intertwining equations, by evaluation on residues.

## Main results

* `FarTopology.Subfactor.Cyclic.exists_flat_shiftTwo_right`
-/

open SmallIndexSubfactors Subfactor

namespace FarTopology.Subfactor.Cyclic

/-- The rows of the source. -/
noncomputable def shiftTwoRightTab :=
  algebraTab.comp
    (GraphTable.Automorphism.tabulation upper_check shiftTwo_check)
    num_injective (GraphTable.upperGauge_pos upper_check)
    (GraphTable.upperGauge_pos upper_check)

/-- The intertwining equations of `shiftTwoFieldRight`, decided on residues. -/
theorem equations_shiftTwoFieldRight :
    ∀ f ∈ squareTab.edges, ∀ j, SparseRow.entry (GoldenCell.coding 1).val
      (SparseRow.fieldRow shiftTwoRightTab.rows squareTab.rows shiftTwoFieldRight.get squareTab.κ
        (-shiftTwoRightTab.κ) f) j = 0 := by
  refine GoldenResidue.entry_fieldRow_eq_zero
    ((GoldenResidue.evaluated_table (B := 2 ^ 12) (T := algebraRows) (by decide +kernel)).comp
      (GoldenResidue.evaluated_tabulation upper_check shiftTwo_check) _ _ _)
    evaluated_squareTab (Bc := 2 ^ 8) (H := 2 ^ 40) (by decide +kernel)
    (Nat.le_of_ble_eq_true (by decide +kernel)) (Nat.le_of_ble_eq_true (by decide +kernel)) ?_
  decide +kernel

/-- **A non-zero flat field from `α ᾱ` times `shiftTwo` to the square.** -/
theorem exists_flat_shiftTwo_right :
    ∃ x, x ∈ Connection.Flat
      ((conn.comp conn.dual).comp (GraphTable.Automorphism.conn upper_check shiftTwo_check))
      ((conn.comp conn.dual).comp (conn.comp conn.dual)) ∧ x ≠ 0 :=
  shiftTwoRightTab.exists_mem_flat_ne_zero squareTab num_injective num_injective
    (c := shiftTwoFieldRight.get) (f₀ := 198260) (e₀ := 6291) (by decide +kernel)
    equations_shiftTwoFieldRight

end FarTopology.Subfactor.Cyclic
