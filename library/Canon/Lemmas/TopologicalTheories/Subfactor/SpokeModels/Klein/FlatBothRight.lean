import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Klein.FieldBothRight
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Klein.Tabulations

/-!
# A flat field from `α ᾱ` times `shiftBoth` to the square

The table of the field passes the test of the intertwining equations, by evaluation on residues.

## Main results

* `FarTopology.Subfactor.Klein.exists_flat_shiftBoth_right`
-/

open SmallIndexSubfactors Subfactor

namespace FarTopology.Subfactor.Klein

/-- The rows of the source. -/
noncomputable def shiftBothRightTab :=
  algebraTab.comp
    (GraphTable.Automorphism.tabulation upper_check shiftBoth_check)
    num_injective (GraphTable.upperGauge_pos upper_check)
    (GraphTable.upperGauge_pos upper_check)

/-- The intertwining equations of `shiftBothFieldRight`, decided on residues. -/
theorem equations_shiftBothFieldRight :
    ∀ f ∈ squareTab.edges, ∀ j, SparseRow.entry (GoldenCell.coding 1).val
      (SparseRow.fieldRow shiftBothRightTab.rows squareTab.rows shiftBothFieldRight.get squareTab.κ
        (-shiftBothRightTab.κ) f) j = 0 := by
  refine GoldenResidue.entry_fieldRow_eq_zero
    ((GoldenResidue.evaluated_table (B := 2 ^ 12) (T := algebraRows) (by decide +kernel)).comp
      (GoldenResidue.evaluated_tabulation upper_check shiftBoth_check) _ _ _)
    evaluated_squareTab (Bc := 2 ^ 8) (H := 2 ^ 40) (by decide +kernel)
    (Nat.le_of_ble_eq_true (by decide +kernel)) (Nat.le_of_ble_eq_true (by decide +kernel)) ?_
  decide +kernel

/-- **A non-zero flat field from `α ᾱ` times `shiftBoth` to the square.** -/
theorem exists_flat_shiftBoth_right :
    ∃ x, x ∈ Connection.Flat
      ((conn.comp conn.dual).comp (GraphTable.Automorphism.conn upper_check shiftBoth_check))
      ((conn.comp conn.dual).comp (conn.comp conn.dual)) ∧ x ≠ 0 :=
  shiftBothRightTab.exists_mem_flat_ne_zero squareTab num_injective num_injective
    (c := shiftBothFieldRight.get) (f₀ := 30659) (e₀ := 327) (by decide +kernel)
    equations_shiftBothFieldRight

end FarTopology.Subfactor.Klein
