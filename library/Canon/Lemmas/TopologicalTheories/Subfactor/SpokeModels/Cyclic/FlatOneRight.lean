import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Cyclic.FieldOneRight
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Cyclic.Tabulations

/-!
# A flat field from `α ᾱ` times `shiftOne` to the square

The table of the field passes the test of the intertwining equations, by evaluation on residues.

## Main results

* `FarTopology.Subfactor.Cyclic.exists_flat_shiftOne_right`
-/

open SmallIndexSubfactors Subfactor

namespace FarTopology.Subfactor.Cyclic

/-- The rows of the source. -/
noncomputable def shiftOneRightTab :=
  algebraTab.comp
    (GraphTable.Automorphism.tabulation upper_check shiftOne_check)
    num_injective (GraphTable.upperGauge_pos upper_check)
    (GraphTable.upperGauge_pos upper_check)

/-- The intertwining equations of `shiftOneFieldRight`, decided on residues. -/
theorem equations_shiftOneFieldRight :
    ∀ f ∈ squareTab.edges, ∀ j, SparseRow.entry (GoldenCell.coding 1).val
      (SparseRow.fieldRow shiftOneRightTab.rows squareTab.rows shiftOneFieldRight.get squareTab.κ
        (-shiftOneRightTab.κ) f) j = 0 := by
  refine GoldenResidue.entry_fieldRow_eq_zero
    ((GoldenResidue.evaluated_table (B := 2 ^ 12) (T := algebraRows) (by decide +kernel)).comp
      (GoldenResidue.evaluated_tabulation upper_check shiftOne_check) _ _ _)
    evaluated_squareTab (Bc := 2 ^ 8) (H := 2 ^ 40) (by decide +kernel)
    (Nat.le_of_ble_eq_true (by decide +kernel)) (Nat.le_of_ble_eq_true (by decide +kernel)) ?_
  decide +kernel

/-- **A non-zero flat field from `α ᾱ` times `shiftOne` to the square.** -/
theorem exists_flat_shiftOne_right :
    ∃ x, x ∈ Connection.Flat
      ((conn.comp conn.dual).comp (GraphTable.Automorphism.conn upper_check shiftOne_check))
      ((conn.comp conn.dual).comp (conn.comp conn.dual)) ∧ x ≠ 0 :=
  shiftOneRightTab.exists_mem_flat_ne_zero squareTab num_injective num_injective
    (c := shiftOneFieldRight.get) (f₀ := 234232) (e₀ := 5693) (by decide +kernel)
    equations_shiftOneFieldRight

end FarTopology.Subfactor.Cyclic
