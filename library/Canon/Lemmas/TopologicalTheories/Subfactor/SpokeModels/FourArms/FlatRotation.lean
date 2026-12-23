import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.FourArms.FieldRotation
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.FourArms.Tabulations
import Mathlib.Tactic.IntervalCases

/-!
# A flat field from `rotation` times `(α ᾱ)(α ᾱ)` to the square

The table of the field passes the test of the intertwining equations, by evaluation on residues
on pieces of the list of edges.

## Main results

* `FarTopology.Subfactor.FourArms.exists_flat_rotation_left`
-/

open SmallIndexSubfactors Subfactor

namespace FarTopology.Subfactor.FourArms

/-- The rows of the source. -/
noncomputable def rotationLeftTab :=
  (GraphTable.Automorphism.tabulation upper_check rotation_check).comp
    squareTab num_injective (GraphTable.upperGauge_pos upper_check)
    (GraphTable.upperGauge_pos upper_check)

-- The kernel checks take about eighty seconds in all.
set_option maxHeartbeats 4000000 in
/-- The intertwining equations of `rotationField`, decided on residues. -/
theorem equations_rotationField :
    ∀ f ∈ squareTab.edges, ∀ j, SparseRow.entry (GoldenCell.coding 3).val
      (SparseRow.fieldRow rotationLeftTab.rows squareTab.rows rotationField.get squareTab.κ
        (-rotationLeftTab.κ) f) j = 0 := by
  refine GoldenResidue.entry_fieldRow_eq_zero
    ((GoldenResidue.evaluated_tabulation upper_check rotation_check).comp evaluated_squareTab
      _ _ _)
    evaluated_squareTab (Bc := 2 ^ 25) (H := 2 ^ 40) (by decide +kernel)
    (Nat.le_of_ble_eq_true (by decide +kernel)) (Nat.le_of_ble_eq_true (by decide +kernel)) ?_
  refine GoldenResidue.equationCheck_of_pieces (n := 72) (k := 4)
    (Nat.le_of_ble_eq_true (by decide +kernel)) fun i hi => ?_
  interval_cases i <;> decide +kernel

/-- **A non-zero flat field from `rotation` times `(α ᾱ)(α ᾱ)` to the square.** -/
theorem exists_flat_rotation_left :
    ∃ x, x ∈ Connection.Flat
      ((GraphTable.Automorphism.conn upper_check rotation_check).comp
        ((conn.comp conn.dual).comp (conn.comp conn.dual)))
      ((conn.comp conn.dual).comp (conn.comp conn.dual)) ∧ x ≠ 0 :=
  rotationLeftTab.exists_mem_flat_ne_zero squareTab num_injective num_injective
    (c := rotationField.get) (f₀ := 394351) (e₀ := 2318790) (by decide +kernel)
    equations_rotationField

end FarTopology.Subfactor.FourArms
