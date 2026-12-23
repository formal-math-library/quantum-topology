/-
The genus zero trisection of the four-sphere as an example of `IsTrisection`.
-/
import Canon.HandleCalculus.Trisection
import Canon.Lemmas.HandleCalculus.Trisection.SphereMaps

/-!
# The trisection of genus zero of the 4-sphere

The sets `Trisection.SphereTrisection.piece c` of the 4-sphere of `ℝ³ × ℝ²`, cut out by the three
sectors of the last plane, form a trisection of genus zero with all parameters zero.

* `HandleCalculus.SphereExample.isTrisection_piece`: this statement.
-/

open Set Metric Topology Module
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.SphereExample

open Trisection.SphereTrisection

theorem isTrisectionChart_chart (p : S2) : IsTrisectionChart piece (chart p) :=
  ⟨isOpenEmbedding_chart p, isLocalDiffeomorph_chart p, fun c => chart_preimage p c⟩

/-- The three pieces of the 4-sphere are a trisection of genus zero. -/
theorem isTrisection_piece : IsTrisection 0 0 piece where
  iUnion_eq := eq_univ_of_forall fun p => mem_iUnion.2 (exists_mem_sector (planePoint p))
  piece c := by
    rw [Pi.zero_apply, Trisection.TorusDiagram.model_zero]
    refine ⟨ballMap c, continuousOn_ballMap c, (injective_ballMap c).injOn, image_ballMap c,
      fun q => isLocalDiffeomorphOn_ballMap c ⟨q.1, diff_preimage_subset c q.2⟩,
      fun q _ hS => ?_⟩
    obtain ⟨y, rfl⟩ := exists_eq_halfTube_zero hS
    exact ⟨halfChart y, chart y, isOpenEmbedding_halfChart y, isLocalDiffeomorph_halfChart y,
      halfChart_zero y, halfChart_preimage y, isTrisectionChart_chart y,
      fun x hx => ballMap_halfChart c y hx⟩
  inter c := by
    rw [Manifold3.smoothHandlebody_zero]
    refine ⟨face c, univ, isOpen_univ, subset_univ _, (contMDiff_face c).contMDiffOn,
      fun y _ => injective_mfderiv_face c y, fun a _ b _ h => ?_, image_face c,
      image_face_sphere c⟩
    rw [← faceInv_face c a, h, faceInv_face]

end HandleCalculus.SphereExample
