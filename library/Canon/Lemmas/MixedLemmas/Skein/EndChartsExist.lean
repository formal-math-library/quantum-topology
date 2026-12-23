/-
Half-plane charts at the marked points of an oriented surface exist.
-/
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.Relative.Rails.StandardEnds
import Canon.Lemmas.SurfaceDiagram.BoundaryOrder
import Canon.Lemmas.MixedLemmas.Skein.EndCharts
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# End charts exist

Every finite set of boundary points of an oriented surface has end charts
(`MixedLemmas.Skein.IsEndCharts`): a preferred chart at the point, restricted to a small
neighbourhood of it, is followed by the inverse of a small half disc, and, if the result preserves
the orientation, by the reflection of the half-plane.

## Main results

* `MixedLemmas.Skein.halfDiscChart`: the closed half-plane is diffeomorphic to the half disc.
* `MixedLemmas.Skein.exists_isEndCharts`: end charts exist.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

/-- The closed half-plane squeezed radially onto the half disc of radius `1` about the origin. -/
def halfDiscChart : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) where
  toFun z := ⟨OpenPartialHomeomorph.univUnitBall z.1, by
    rw [OpenPartialHomeomorph.univUnitBall_apply]
    exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) z.2⟩
  invFun w := ⟨OpenPartialHomeomorph.univUnitBall.symm w.1, by
    rw [OpenPartialHomeomorph.univUnitBall_symm_apply]
    exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) w.2⟩
  source := univ
  target := {w | ‖w.1‖ < 1}
  map_source' z _ := mem_ball_zero_iff.1
    (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z.1))
  map_target' _ _ := mem_univ _
  left_inv' z _ := Subtype.ext (OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ z.1))
  right_inv' _ hw := Subtype.ext
    (OpenPartialHomeomorph.univUnitBall.right_inv (mem_ball_zero_iff.2 hw))
  open_source := isOpen_univ
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (OpenPartialHomeomorph.univUnitBall.continuousOn.comp
      continuous_subtype_val.continuousOn fun _ _ => mem_univ _)
  continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (OpenPartialHomeomorph.univUnitBall.symm.continuousOn.comp
      continuous_subtype_val.continuousOn fun _ hw => mem_ball_zero_iff.2 hw)

/-- The squeeze of the half-plane onto the half disc is smooth. -/
theorem contMDiff_halfDiscChart : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ halfDiscChart :=
  contMDiffOn_univ.1 (contMDiffOn_halfSpace_of_coe (S := univ)
    OpenPartialHomeomorph.contDiff_univUnitBall.contDiffOn fun _ _ => rfl)

/-- The inverse of the squeeze of the half-plane onto the half disc is smooth. -/
theorem contMDiffOn_halfDiscChart_symm :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ halfDiscChart.symm halfDiscChart.target :=
  (contMDiffOn_halfSpace_of_coe
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm fun _ _ => rfl).mono
      fun _ hw => mem_ball_zero_iff.2 hw

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Every boundary point of a surface is the origin of a chart onto the half-plane, with domain in
a given neighbourhood of the point and in the domain of a preferred chart. -/
theorem exists_isSmoothChart_target_eq_univ {b : F} (hb : b ∈ (𝓡∂ 2).boundary F) {U : Set F}
    (hU : IsOpen U) (hbU : b ∈ U) :
    ∃ κ : OpenPartialHomeomorph F (EuclideanHalfSpace 2), SurfaceDiagram.IsSmoothChart (𝓡∂ 2) κ ∧
      κ.target = univ ∧ κ.source ⊆ (chartAt (EuclideanHalfSpace 2) b).source ∩ U ∧
      κ.symm (halfPoint 0 0) = b := by
  set c := chartAt (EuclideanHalfSpace 2) b with hc
  have hbc : b ∈ c.source := mem_chart_source _ b
  have hcb0 : (c b).1 0 = 0 :=
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hbc).1 hb
  set e : OpenPartialHomeomorph ℝ ℝ := (Homeomorph.addRight ((c b).1 1)).toOpenPartialHomeomorph
    with he
  have hesm : ContDiffOn ℝ ∞ e e.source := (contDiff_id.add contDiff_const).contDiffOn
  have hesm' : ContDiffOn ℝ ∞ e.symm e.target :=
    (contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun y => y + -(c b).1 1).contDiffOn
  have he0 : e 0 = (c b).1 1 := zero_add _
  have hcb : (c b).1 = !₂[0, e 0] := by
    ext i
    fin_cases i
    · exact hcb0
    · exact he0.symm
  have hV : IsOpen (c.source ∩ U) := c.open_source.inter hU
  have hT : IsOpen (c '' (c.source ∩ U)) := c.isOpen_image_of_subset_source hV inter_subset_left
  obtain ⟨δ, hδ, -, hδT⟩ :=
    exists_stretchChart_mem e (mem_univ 0) hT hcb (mem_image_of_mem c ⟨hbc, hbU⟩)
  set S := halfDiscChart.trans (stretchChart δ δ hδ hδ.ne' e) with hS
  have hSc : SurfaceDiagram.IsSmoothChart (𝓡∂ 2) S := by
    refine SurfaceDiagram.IsSmoothChart.trans
      ⟨contMDiff_halfDiscChart.contMDiffOn, contMDiffOn_halfDiscChart_symm⟩ ?_ ?_
    · exact contMDiffOn_stretchChart hδ hδ.ne' e hesm
    · exact contMDiffOn_stretchChart_symm hδ hδ.ne' e hesm'
  have hSmem : ∀ z, S z ∈ c '' (c.source ∩ U) := fun z =>
    (hδT (halfDiscChart z) ((halfDiscChart.map_source (mem_univ z)).trans one_lt_two)).2
  have hSsrc : S.source = univ := eq_univ_of_forall fun z => ⟨mem_univ z, mem_univ _⟩
  refine ⟨(c.restrOpen U hU).trans S.symm, ?_, ?_, fun x hx => hx.1, ?_⟩
  · exact SurfaceDiagram.IsSmoothChart.trans (SurfaceDiagram.IsSmoothChart.restrOpen
      ⟨contMDiffOn_chart, contMDiffOn_chart_symm⟩ U hU) hSc.2 hSc.1
  · refine eq_univ_of_forall fun z => ⟨hSsrc.ge (mem_univ z), ?_⟩
    obtain ⟨v, hv, hvz⟩ := hSmem z
    show S z ∈ (c.restrOpen U hU).target
    rw [← hvz]
    exact (c.restrOpen U hU).map_source hv
  · show c.symm (S (halfPoint 0 0)) = b
    have h0 : (halfDiscChart (halfPoint 0 0)).1 = 0 := by
      show OpenPartialHomeomorph.univUnitBall (halfPoint 0 0).1 = 0
      rw [show (halfPoint 0 0).1 = 0 by ext i; fin_cases i <;> simp [halfPoint],
        OpenPartialHomeomorph.univUnitBall_apply_zero]
    have : S (halfPoint 0 0) = c b := by
      refine Subtype.ext ?_
      rw [hcb, hS, OpenPartialHomeomorph.coe_trans, Function.comp_apply, coe_stretchChart_apply, h0]
      simp
    rw [this, c.left_inv hbc]

/-- The reflection of the half-plane reverses the orientation. -/
theorem preservesAt_neg_flipChart (z : EuclideanHalfSpace 2) :
    HalfPlaneBand.halfPlaneOrientation.PreservesAt (-HalfPlaneBand.halfPlaneOrientation)
      SurfaceDiagram.flipChart z := by
  have hc : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ SurfaceDiagram.flipChart :=
    contMDiffOn_univ.1 SurfaceDiagram.isSmoothChart_flipChart.1
  refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
    ((Manifold.mfderiv_modelSpace_of_eqOn hc.continuous.continuousAt
      SurfaceDiagram.flipPlane.toContinuousLinearEquiv.differentiableAt ?_).2.trans
        SurfaceDiagram.flipPlane.toContinuousLinearEquiv.fderiv) ?_
  · rintro _ ⟨x, rfl⟩
    rw [(𝓡∂ 2).left_inv]
    exact SurfaceDiagram.coe_boundaryChart_apply
      SurfaceDiagram.flipPlane.toHomeomorph.toOpenPartialHomeomorph
      (fun y _ => SurfaceDiagram.flipPlane_apply_zero y) (mem_univ _)
  · rw [HalfPlaneBoundary.det_eq]
    simp

/-- **End charts exist**: a finite set of boundary points of an oriented surface has end charts. -/
theorem exists_isEndCharts [T2Space F] (o : Manifold.Orientation (𝓡∂ 2) F) {B : Set F}
    (hB : B.Finite) (hBb : B ⊆ (𝓡∂ 2).boundary F) :
    ∃ (r : ℕ) (κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)),
      IsEndCharts o B κ := by
  obtain ⟨U, hU, hUd⟩ := hB.t2_separation
  have key : ∀ b : B, ∃ κ : OpenPartialHomeomorph F (EuclideanHalfSpace 2),
      SurfaceDiagram.IsSmoothChart (𝓡∂ 2) κ ∧ κ.target = univ ∧
      κ.source ⊆ (chartAt (EuclideanHalfSpace 2) b.1).source ∩ U b ∧
      κ.symm (halfPoint 0 0) = b ∧
      ∀ x ∈ κ.source, o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) κ x := by
    rintro ⟨b, hb⟩
    obtain ⟨κ, hκ, hκt, hκs, hκ0⟩ := exists_isSmoothChart_target_eq_univ (hBb hb) (hU b).2 (hU b).1
    have hpc : IsPreconnected κ.source := by
      rw [← κ.symm_image_target_eq_source, hκt]
      refine IsPreconnected.image ?_ _ (hκt ▸ κ.continuousOn_symm)
      exact (𝓡∂ 2).isClosedEmbedding.isInducing.isPreconnected_image.1
        (by rw [image_univ]; exact (𝓡∂ 2).convex_range.isPreconnected)
    rcases o.forall_preservesAt_or_forall_neg HalfPlaneBand.halfPlaneOrientation (n := ∞) (by simp)
      hpc fun x hx => hκ.isLocalDiffeomorphAt hx with h | h
    · refine ⟨κ.trans SurfaceDiagram.flipChart, SurfaceDiagram.IsSmoothChart.trans hκ
        SurfaceDiagram.isSmoothChart_flipChart.1 SurfaceDiagram.isSmoothChart_flipChart.2,
        eq_univ_of_forall fun z => ⟨mem_univ _, hκt.ge (mem_univ _)⟩, fun x hx => hκs hx.1, ?_,
        fun x hx => ?_⟩
      · have h0 : SurfaceDiagram.flipChart.symm (halfPoint 0 0) = halfPoint 0 0 := by
          have h1 := SurfaceDiagram.flipChart_symm_pt 0 0 le_rfl
          rw [neg_zero] at h1
          rw [show halfPoint 0 0 = SurfaceDiagram.Parabolas.pt 0 0 le_rfl from Subtype.ext (by
            ext i; fin_cases i <;> simp [halfPoint, SurfaceDiagram.Parabolas.pt])]
          exact h1
        rw [OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply, h0, hκ0]
      · have h1 : o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation)
            (SurfaceDiagram.flipChart ∘ κ) x :=
          Manifold.Orientation.PreservesAt.comp (preservesAt_neg_flipChart _) (h x hx.1)
            ((SurfaceDiagram.isSmoothChart_flipChart.1.contMDiffAt
              (Filter.univ_mem)).mdifferentiableAt (by simp))
            ((hκ.1.contMDiffAt (κ.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp))
        exact h1
    · exact ⟨κ, hκ, hκt, hκs, hκ0, h⟩
  choose κ hκ hκt hκs hκ0 hκo using key
  have := hB.to_subtype
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin B
  refine ⟨r, fun i => κ (e.symm i), fun i => hκ _, fun i => hκt _, fun i j hij => ?_, ?_,
    fun i => ⟨_, fun x hx => (hκs _ hx).1⟩, fun i => hκo _⟩
  · exact (hUd (e.symm i).2 (e.symm j).2 fun h => hij (e.symm.injective (Subtype.ext h))).mono
      (fun x hx => (hκs _ hx).2) fun x hx => (hκs _ hx).2
  · ext x
    simp only [hκ0, mem_range]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e.symm i).2, fun hx => ⟨e ⟨x, hx⟩, by simp⟩⟩

end MixedLemmas.Skein
