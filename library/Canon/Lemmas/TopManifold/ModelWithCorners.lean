/-
Manifolds with any model with corners are topological manifolds.
-/
import Canon.Lemmas.TopManifold.Basic
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Manifolds with corners as topological manifolds

The range of a model with corners is a closed convex set with inner points, so near each of its
points it is a closed ball.  Hence every point of a manifold with any model has a chart in the
closed half-space.  A compact manifold with any model is a topological manifold, and the boundary of
a manifold with any model is its boundary as a topological manifold.

## Main results

* `TopManifold.isTopologicalManifold_of_model`: compact manifolds with any model.
* `TopManifold.notMem_boundary_iff_isInteriorPoint`: the boundary for any model.
-/

open Metric Set Topology Function

namespace TopManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] {n : ℕ} [NeZero n]

variable {M} in
include I in
/-- A point of a manifold of dimension `n` with any model has a chart in the closed half-space. -/
theorem exists_halfSpace_chart_of_model (hE : Module.finrank ℝ E = n) (x : M) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n), x ∈ Φ.source := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (hE ▸ Nat.pos_of_neZero n)
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  let C : Set (EuclideanSpace ℝ (Fin n)) := range (L ∘ I)
  have hCI : C = L '' range I := range_comp _ _
  have hC : IsClosedEmbedding (L ∘ I) := L.toHomeomorph.isClosedEmbedding.comp I.isClosedEmbedding
  have hcv : Convex ℝ C := hCI ▸ I.convex_range.is_linear_image L.toLinearMap.isLinear
  have hne : (interior C).Nonempty := hCI ▸ (I.nonempty_interior.image L).mono
    (L.toHomeomorph.isOpenMap.image_interior_subset _)
  let c : C := ⟨_, mem_range_self (chartAt H x x)⟩
  -- near the point the range of the model is a ball
  obtain ⟨g, -, hg, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := C ∩ closedBall (c : EuclideanSpace ℝ (Fin n)) 1) (hcv.inter (convex_closedBall _ _))
    (by
      rw [interior_inter, interior_closedBall _ one_ne_zero, inter_comm]
      exact mem_closure_iff_nhds.1 ((hcv.closure_interior_eq_closure_of_nonempty_interior hne).ge
        (subset_closure c.2)) _ (ball_mem_nhds _ one_pos))
    (isBounded_closedBall.subset inter_subset_right)
  rw [(hC.isClosed_range.inter isClosed_closedBall).closure_eq] at hg
  let j : ball c 1 → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := fun y =>
    ⟨g y.1, hg ▸ mem_image_of_mem g ⟨y.1.2, ball_subset_closedBall y.2⟩⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨.of_comp (by fun_prop) continuous_subtype_val
      (g.isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)), ?_⟩
    convert (isOpen_ball (x := (c : EuclideanSpace ℝ (Fin n))) (ε := 1)).preimage
      (g.symm.continuous.comp continuous_subtype_val)
    refine subset_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨y, rfl⟩
      rw [mem_preimage, comp_apply, show (j y : EuclideanSpace ℝ (Fin n)) = g y.1 from rfl,
        g.symm_apply_apply]
      exact y.2
    · obtain ⟨y, hy, hyw⟩ := hg.symm.subset w.2
      rw [mem_preimage, comp_apply, ← hyw, g.symm_apply_apply] at hw
      exact ⟨⟨⟨y, hy.1⟩, hw⟩, Subtype.ext hyw⟩
  obtain ⟨e, he⟩ := isTopologicalManifold_closedBall.exists_halfSpace_chart
    (j ⟨c, mem_ball_self one_pos⟩)
  have : Nonempty (ball c 1) := ⟨c, mem_ball_self one_pos⟩
  have hi := isOpen_ball (x := c) (ε := 1) |>.isOpenEmbedding_subtypeVal
  refine ⟨((chartAt H x).trans hC.isEmbedding.toHomeomorph.toOpenPartialHomeomorph).trans
    ((hi.toOpenPartialHomeomorph _).symm.trans ((hj.toOpenPartialHomeomorph _).trans e)), ?_⟩
  have hc : (hi.toOpenPartialHomeomorph _).symm c = ⟨c, mem_ball_self one_pos⟩ :=
    hi.toOpenPartialHomeomorph_left_inv (x := ⟨c, mem_ball_self one_pos⟩)
  simp [show hC.isEmbedding.toHomeomorph (chartAt H x x) = c from rfl, hc, he]

include I in
/-- A compact manifold of dimension `n` with any model is a topological manifold. -/
theorem isTopologicalManifold_of_model (hE : Module.finrank ℝ E = n) [T2Space M] [CompactSpace M] :
    IsTopologicalManifold n M :=
  isTopologicalManifold_of_compactSpace (exists_halfSpace_chart_of_model I hE)

variable {M} in
/-- The interior points of a manifold of dimension `n` with any model are the points outside its
boundary as a topological manifold. -/
theorem notMem_boundary_iff_isInteriorPoint [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = n)
    (x : M) : x ∉ boundary n M ↔ I.IsInteriorPoint x := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  rw [Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph]
  constructor
  · intro hx
    obtain ⟨Φ, hΦ⟩ := exists_halfSpace_chart_of_model I hE x
    have h0 : 0 < (Φ x).1 0 :=
      lt_of_le_of_ne (Φ x).2 fun h => hx ((mem_boundary_iff_of_mem_source Φ hΦ).2 h.symm)
    exact ⟨(Φ.trans (halfSpaceInteriorChart n)).transHomeomorph L.symm.toHomeomorph, hΦ, h0⟩
  · rintro ⟨e, he⟩
    exact notMem_boundary_of_mem_source (e.transHomeomorph L.toHomeomorph) he

end TopManifold
