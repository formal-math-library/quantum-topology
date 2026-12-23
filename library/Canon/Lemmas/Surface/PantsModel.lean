/-
The standard pair of pants as an oriented surface with a marked point on each boundary circle.
-/
import Canon.Lemmas.Surface.PantsSurface
import Canon.Surface.PieceChart

/-!
# The standard pair of pants

With the lowest points of its circles marked the standard pair of pants is an e-surface, and the
lift of the plane to it is an orientation-preserving chart of its only piece.

## Main results

* `Surface.PantsModel.eSurface`: the e-surface.
* `Surface.PantsModel.isPieceChart_lift`: its chart.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Surface.PantsModel

/-- The pair of pants with the lowest point of each circle marked. -/
def eSurface : ESurface (𝓡∂ 2) Pants where
  orientation := pants.orientation
  finrank_eq_two := finrank_euclideanSpace_fin
  t2Space := inferInstance
  compactSpace := pants.compactSpace (by simp [pants])
  markedPoints := Subtype.val ⁻¹' Planar.vertices 2 Planar.pantsHoles
  markedPoints_subset p hp := by
    rw [boundary_eq]
    exact vertices_subset hp
  existsUnique_markedPoint := existsUnique_vertex

/-- The lift preserves orientation at interior points. -/
theorem preservesOrientationAt_lift {z : ℂ} (hz : z ∈ pants.inner) :
    PreservesOrientationAt eSurface.orientation lift z := by
  set p := lift z with hp
  have hpz : (p : ℂ) = z := val_lift (pants.inner_subset_carrier hz)
  have hpi : (p : ℂ) ∈ pants.inner := hpz ▸ hz
  let L : TangentSpace (𝓡∂ 2) p ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : Pants → ℂ) p).toLinearMap
    (pants.bijective_mfderiv_val p)
  refine ⟨L.symm, ?_, ?_⟩
  · change _ = pants.orientation.toFun p
    rw [CircleDomain.orientation, Manifold.Orientation.comap_toFun]
    simp only [CircleDomain.planeOrientation, Manifold.Orientation.ofModel, L,
      _root_.Orientation.map, _root_.Orientation.reindex]
    rfl
  · have hU : pants.inner ∩ ball z 1 ∈ 𝓝 z :=
      (pants.isOpen_inner.inter isOpen_ball).mem_nhds ⟨hz, mem_ball_self one_pos⟩
    have hchart : ∀ w ∈ pants.inner ∩ ball z 1, extChartAt (𝓡∂ 2) p (lift w) =
        CircleDomain.planeEquiv (w + (1 - z)) := by
      intro w hw
      have hwv := val_lift (pants.inner_subset_carrier hw.1)
      rw [pants.interior_chart p hpi (lift w) (by rw [hwv, hpz]; exact hw.2) (by rw [hwv]; exact hw.1),
        hwv, hpz]
    have hL : ∀ u, L u = CircleDomain.planeEquiv.symm u := by
      intro u
      have hval := (pants.contMDiff_val.mdifferentiable (by simp)) p
      have hd : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : Pants → ℂ) p =
          (CircleDomain.planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) := by
        rw [hval.mfderiv]
        have hc : extChartAt (𝓡∂ 2) p p = CircleDomain.planeEquiv (1 : ℂ) := by
          have h := hchart z ⟨hz, mem_ball_self one_pos⟩
          rwa [add_sub_cancel, ← hp] at h
        have hnhds : {v : EuclideanSpace ℝ (Fin 2) |
            CircleDomain.planeEquiv.symm v - (1 - z) ∈ pants.inner ∩ ball z 1} ∈
              𝓝 (extChartAt (𝓡∂ 2) p p) := by
          refine (CircleDomain.planeEquiv.symm.continuous.sub continuous_const).continuousAt ?_
          rw [hc]; simpa using hU
        have hev : writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℂ) p (Subtype.val : Pants → ℂ)
            =ᶠ[𝓝 (extChartAt (𝓡∂ 2) p p)] fun v => CircleDomain.planeEquiv.symm v - (1 - z) := by
          filter_upwards [hnhds] with v hv
          set w := CircleDomain.planeEquiv.symm v - (1 - z) with hw
          have hwv := val_lift (pants.inner_subset_carrier hv.1)
          have hsrc : lift w ∈ (extChartAt (𝓡∂ 2) p).source := by
            rw [extChartAt_source]
            change (lift w : ℂ) ∈ (pants.charts p).toFlat.source
            rw [CircleDomain.charts, dif_pos hpi]
            exact ⟨trivial, by rw [hwv]; exact hv.1, by rw [hwv, hpz]; exact hv.2⟩
          have hv' : extChartAt (𝓡∂ 2) p (lift w) = v := by
            rw [hchart w hv, hw, sub_add_cancel, ContinuousLinearEquiv.apply_symm_apply]
          have := (extChartAt (𝓡∂ 2) p).left_inv hsrc
          rw [hv'] at this
          simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
            PartialEquiv.refl_coe, id_eq, this]
          exact hwv
        have hint : range (𝓡∂ 2) ∈ 𝓝 (extChartAt (𝓡∂ 2) p p) := by
          rw [range_modelWithCornersEuclideanHalfSpace]
          refine Filter.mem_of_superset ((isOpen_lt continuous_const
            (PiLp.continuous_apply 2 _ 0)).mem_nhds ?_) fun v (hv : 0 < v 0) => hv.le
          rw [mem_ofPred_eq, hc, CircleDomain.planeEquiv_zero, Complex.one_re]
          exact one_pos
        rw [fderivWithin_of_mem_nhds hint, hev.fderiv_eq]
        exact ((CircleDomain.planeEquiv.symm.hasFDerivAt).sub_const (1 - z)).fderiv
      exact congrArg (fun f => f u) hd
    refine (isOrientationPreservingAt_add_right (1 - z) z).congr ?_
    filter_upwards [hU] with w hw
    change w + (1 - z) = L (extChartAt (𝓡∂ 2) p (lift w))
    rw [hchart w hw]
    exact ((hL _).trans (ContinuousLinearEquiv.symm_apply_apply _ _)).symm

/-- Each circle of the pair of pants lifts to a boundary circle. -/
theorem isBoundaryCircle_lift {C : Set ℂ} (hC : C ∈ Planar.circles 2 Planar.pantsHoles) :
    IsBoundaryCircle (𝓡∂ 2) (lift '' C : Set Pants) := by
  rw [circles_eq] at hC
  obtain ⟨k, rfl⟩ := hC
  rw [lift_image (pants.sphere_subset_carrier k)]
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (E := ℂ)).2 (pants.radius_pos k).le
  let p : Pants := ⟨v, pants.sphere_subset_carrier k hv⟩
  refine ⟨p, pants.mem_boundary.2 ⟨k, hv⟩, ?_⟩
  exact (pants.connectedComponentIn_boundary (x := p) hv).symm

theorem sdiff_boundary : ((𝓡∂ 2).boundary Pants ∪ ⋃₀ ∅)ᶜ = Subtype.val ⁻¹' pants.inner := by
  rw [sUnion_empty, union_empty, boundary_eq]
  ext p
  simp

/-- The interior of the pair of pants is its only piece when there are no curves. -/
theorem isCutComponent_lift :
    IsCutComponent (𝓡∂ 2) ∅ (lift '' pants.inner : Set Pants) := by
  have h0 : (0 : ℂ) ∈ pants.inner := by
    simp [CircleDomain.inner, CircleDomain.defining, pants, Fin.forall_fin_succ]
    norm_num
  rw [lift_image pants.inner_subset_carrier]
  refine ⟨⟨0, pants.inner_subset_carrier h0⟩, by rw [sdiff_boundary]; exact h0, ?_⟩
  rw [sdiff_boundary]
  refine (IsPreconnected.connectedComponentIn (F := (Subtype.val ⁻¹' pants.inner : Set Pants))
    (x := (⟨0, pants.inner_subset_carrier h0⟩ : Pants)) ?_ h0).symm
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 pants.inner_subset_carrier]
  exact isPreconnected_inner

/-- The lift is a chart of the pair of pants. -/
theorem isPieceChart_lift : IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2
    Planar.pantsHoles lift := by
  refine ⟨carrier_eq ▸ continuousOn_lift,
    injOn_lift.mono (inner_eq ▸ pants.inner_subset_carrier), inner_eq ▸ isCutComponent_lift,
    fun z hz => preservesOrientationAt_lift (by rw [inner_eq]; exact hz), fun C hC => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨k, rfl⟩ := circles_eq ▸ hC
    exact injOn_lift.mono (pants.sphere_subset_carrier k)
  · exact Or.inr (isBoundaryCircle_lift hC)
  · intro z hz
    refine Or.inr ?_
    change lift z ∈ Subtype.val ⁻¹' Planar.vertices 2 Planar.pantsHoles
    rwa [mem_preimage, val_lift (vertices_subset hz).1]

end Surface.PantsModel
