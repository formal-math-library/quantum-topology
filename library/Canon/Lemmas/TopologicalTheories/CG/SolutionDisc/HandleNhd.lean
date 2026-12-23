/-
A neighbourhood of the solid torus in the handle that deforms into it.
-/
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.HandleBall
import Canon.Lemmas.Knot.Solvable.SpliceGluedHomology
import Canon.Lemmas.TopManifold.SolidTorusGluing

/-!
# The solid torus of the handle with a neighbourhood

For Mayer–Vietoris along the solid torus: it has an open neighbourhood in the handle that deforms
into it, and the handle is contractible.

## Main results

* `FarTopology.CG.exists_handleTorus_nhd`, `FarTopology.CG.contractibleSpace_handle`.
-/

open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing

noncomputable section

namespace FarTopology.CG

/-- The handle is contractible. -/
theorem contractibleSpace_handle : ContractibleSpace Handle :=
  (convex_closedBall (0 : ℂ × ℂ) 1).contractibleSpace ⟨0, by simp⟩

/-- The solid torus of the handle has an open neighbourhood that deforms into it. -/
theorem exists_handleTorus_nhd :
    ∃ U : Set Handle, IsOpen U ∧ range (seam handleTorus) ⊆ U ∧
      U.DeformsInto (range (seam handleTorus)) := by
  let i : C(boundary 4 Handle, Handle) := ⟨Subtype.val, continuous_subtype_val⟩
  let z : C(Circle × ℂ, boundary 4 Handle) :=
    ⟨fun q => ⟨handleTorus q, range_handleTorus_subset (mem_range_self q)⟩, by fun_prop⟩
  have hz : IsEmbedding z := isEmbedding_handleTorus.codRestrict _ _
  have hzo : IsOpenEmbedding z := ⟨hz, (Brouwer.isOpenMap_of_continuous_of_injective rfl
    (ι := id) continuous_id injective_id exists_chart_circle_prod_complex exists_chart_boundary
    hz.continuous hz.injective).isOpen_range⟩
  have hr : range (seam handleTorus) = i '' (z '' {u | ‖u.2‖ ≤ 1}) := by
    rw [← image_comp, range_seam]
    rfl
  obtain ⟨U, hU, hsU, hd⟩ :=
    exists_seamNhd isTopologicalManifold_handle
        (i := i) IsEmbedding.subtypeVal Subtype.range_coe hzo
  exact ⟨U, hU, hr ▸ hsU, hr ▸ hd⟩

end FarTopology.CG
