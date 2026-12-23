/-
The boundary of a surface with one boundary circle.
-/
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The boundary of a surface with one boundary circle

## Main results

* `StableMappingClass.BirmanCraggs.isPathConnected_boundary_of_isOfType`: the boundary of a
  space of type `(g, 1, 0)` is path connected.
-/

open Set Metric Surface

namespace StableMappingClass.BirmanCraggs

/-- The boundary of a space of type `(g, 1, 0)` is path connected: it is the image of the unit
circle of the removed disc. -/
theorem isPathConnected_boundary_of_isOfType {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : Surface.IsOfType S g 1 0) : IsPathConnected (TopManifold.boundary 2 S) := by
  rw [h.topManifold_boundary_eq_setOf_not_isPlanarAt]
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
  have hplanar : ∀ x : Surface.standard g, IsPlanarAt x :=
    fun x => Surface.StandardModel.exists_chart g x
  have hrim := Surface.circles_subset_compl_discs D (P : Set (Surface.standard g))
    (fun j => (hD j).injective) hdisj hDP
  have hmem : ∀ s : S, ¬ IsPlanarAt s ↔ (e s : Surface.standard g) ∈ D 0 '' sphere 0 1 := by
    intro s
    rw [← isPlanarAt_homeomorph_iff e,
      Surface.not_isPlanarAt_compl_discs_iff D (P : Set (Surface.standard g)) hplanar
        (fun j => (hD j).continuous) P.finite_toSet]
    simp only [mem_iUnion, Fin.exists_fin_one]
  have hS : {s : S | ¬ IsPlanarAt s} = e.symm '' (Subtype.val ⁻¹' (D 0 '' sphere 0 1)) := by
    ext s
    rw [Set.mem_ofPred_eq, hmem, Homeomorph.image_symm]
    rfl
  rw [hS]
  have hsphere : IsPathConnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one
  have hcircle : IsPathConnected (D 0 '' sphere 0 1) := hsphere.image (hD 0).continuous
  refine IsPathConnected.image ?_ e.symm.continuous
  refine Topology.IsInducing.subtypeVal.isPathConnected_iff.2 ?_
  rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2]
  exact fun x hx => hrim (mem_iUnion.2 ⟨0, hx⟩)

end StableMappingClass.BirmanCraggs
