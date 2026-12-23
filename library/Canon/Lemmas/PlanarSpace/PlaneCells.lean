/-
The Jordan curves of the plane form a system of cells.
-/
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Jordan.Schoenflies
import Canon.Lemmas.PlanarSpace.CellSystem

/-!
# The cells of the plane

The Jordan curves of the plane, with their insides, form a cell system
(`Jordan.isCellSystem_plane`), and their cells can be cut into small cells
(`Jordan.divisibleOf_plane`).
-/

open Set

namespace Jordan

/-- The Jordan curves of the plane form a cell system. -/
theorem isCellSystem_plane : IsCellSystem (IsJordanCurve (X := ℂ)) inside where
  isJordanCurve hJ := hJ
  isOpen hJ := hJ.isOpen_inside
  disjoint {J} _ := disjoint_inside J
  isCompact hJ := hJ.isCompact_cell
  subset_of_isOpen hJ hS h := hJ.subset_inside_of_isOpen hS h
  exists_crosscut hJ := hJ.exists_crosscut
  cut hJ h := inside_eq_union_of_crosscut hJ h.left h.right h.union_eq h.inter_eq h.arc h.subset

/-- The cell of a Jordan curve in the plane can be cut into small cells. -/
theorem divisibleOf_plane {K : Set ℂ} (hK : IsJordanCurve K) {ε : ℝ} (hε : 0 < ε) :
    DivisibleOf inside
      (fun K' => ∀ x ∈ inside K' ∪ K', ∀ y ∈ inside K' ∪ K', dist x y < ε) K := by
  have h := divisible_dist_lt hK hε
  induction h with
  | leaf _ hΦ => exact DivisibleOf.leaf hΦ
  | cut hc _ _ ih₁ ih₂ =>
    exact DivisibleOf.cut ⟨hc.left, hc.right, hc.union_eq, hc.inter_eq, hc.arc, hc.subset⟩
      (ih₁ hc.isJordanCurve_left) (ih₂ hc.isJordanCurve_right)

end Jordan
