/-
Charts of Riemannian manifolds are Lipschitz near each point.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Charts of a Riemannian manifold are Lipschitz near each point

The derivative of a chart is bounded near a point, and points near it are joined there by paths that
are hardly longer than their distance.  So the chart is Lipschitz near the point.

## Main results

* `Manifold.exists_lipschitzOnWith_extend`: charts are Lipschitz near each point.
-/

open Bundle Set Metric MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
attribute [local instance] normedSpaceTangentSpaceVectorSpace

set_option backward.isDefEq.respectTransparency false in
/-- The preferred chart at a point of a Riemannian manifold is Lipschitz near the point. -/
theorem exists_lipschitzOnWith_extChartAt (x : M) :
    ∃ C : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith C (extChartAt I x) U := by
  obtain ⟨C, -, hC⟩ := eventually_enorm_mfderiv_extChartAt_lt I x
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem hC (extChartAt_source_mem_nhds (I := I) x))
  refine ⟨C, ball x (r / 4), ball_mem_nhds x (by positivity), fun p hp q hq => ?_⟩
  have hpq : edist p q < ENNReal.ofReal (r / 2) := by
    rw [edist_lt_ofReal]
    linarith [dist_triangle_right p q x, mem_ball.1 hp, mem_ball.1 hq]
  have : (𝓝[>] edist p q).NeBot := nhdsGT_neBot_of_exists_gt ⟨_, hpq⟩
  refine ge_of_tendsto (x := 𝓝[>] edist p q)
    ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).tendsto _ |>.mono_left inf_le_left) ?_
  filter_upwards [Ioo_mem_nhdsGT hpq] with e ⟨he, her⟩
  rw [IsRiemannianManifold.out (I := I)] at he
  obtain ⟨γ, h0, h1, hγ, hl⟩ := exists_lt_of_riemannianEDist_lt he
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball x r := fun t ht => by
    have h : edist p (γ t) < ENNReal.ofReal (r / 2) := by
      rw [IsRiemannianManifold.out (I := I), ← h0]
      exact ((riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right ht.2)) rfl rfl
        ht.1).trans (pathELength_mono le_rfl ht.2)).trans_lt (hl.trans her)
    rw [edist_lt_ofReal] at h
    rw [mem_ball]
    linarith [dist_triangle_left (γ t) x p, mem_ball.1 hp]
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (chartAt H x).source := fun t ht =>
    extChartAt_source I x ▸ (hsub (hmem t ht)).2
  have hc : CMDiff[Icc 0 1] 1 (extChartAt I x ∘ γ) :=
    contMDiffOn_extChartAt.comp (I' := I) (t := (chartAt H x).source) hγ hs
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv[Icc 0 1] (extChartAt I x ∘ γ) t =
      (mfderiv% (extChartAt I x) (γ t)) ∘L (mfderiv[Icc 0 1] γ t) := fun t ht =>
    mfderiv_comp_mfderivWithin _ (mdifferentiableAt_extChartAt (hs t ht))
      (hγ.mdifferentiableOn one_ne_zero t ht)
      (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  calc edist (extChartAt I x p) (extChartAt I x q)
      = ‖(extChartAt I x ∘ γ) 1 - (extChartAt I x ∘ γ) 0‖ₑ := by
        rw [edist_comm, edist_eq_enorm_sub, ← h0, ← h1]
        rfl
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin (extChartAt I x ∘ γ) (Icc 0 1) t‖ₑ :=
        enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
          (contMDiffOn_iff_contDiffOn.1 hc) zero_le_one
    _ = ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv[Icc 0 1] (extChartAt I x ∘ γ) t 1‖ₑ := by
        simp_rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
        rfl
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, C * ‖mfderiv[Icc 0 1] γ t 1‖ₑ := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        have h : mfderiv[Icc 0 1] (extChartAt I x ∘ γ) t 1 =
            (mfderiv% (extChartAt I x) (γ t)) (mfderiv[Icc 0 1] γ t 1) := congr($(hd t ht) 1)
        rw [h]
        refine (ContinuousLinearMap.le_opENorm _ _).trans ?_
        gcongr
        exact (hsub (hmem t ht)).1.le
    _ = C * pathELength I γ 0 1 := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, pathELength_eq_lintegral_mfderivWithin_Icc]
    _ ≤ C * e := by gcongr

/-- A chart of the maximal atlas of a Riemannian manifold is Lipschitz near each point of it. -/
theorem exists_lipschitzOnWith_extend {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) {x : M} (hx : x ∈ e.source) :
    ∃ C : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith C (e.extend I) U := by
  obtain ⟨C, U, hU, hC⟩ := exists_lipschitzOnWith_extChartAt I x
  have hc : ContDiffWithinAt ℝ 1 (I.extendCoordChange (chartAt H x) e) (range I)
      ((chartAt H x).extend I x) :=
    I.contDiffWithinAt_extendCoordChange' (IsManifold.chart_mem_maximalAtlas x) he
      (mem_chart_source H x) hx
  obtain ⟨L, t, ht, hL⟩ := hc.exists_lipschitzOnWith I.convex_range
  have hlim : Tendsto (extChartAt I x) (𝓝 x) (𝓝[range I] (extChartAt I x x)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt x, .of_forall fun y => ⟨_, rfl⟩⟩
  refine ⟨L * C, U ∩ extChartAt I x ⁻¹' t ∩ (extChartAt I x).source,
    inter_mem (inter_mem hU (hlim ht)) (extChartAt_source_mem_nhds x), fun p hp q hq => ?_⟩
  have key : ∀ z ∈ (extChartAt I x).source,
      I.extendCoordChange (chartAt H x) e (extChartAt I x z) = e.extend I z := fun z hz =>
    congrArg (e.extend I) ((extChartAt I x).left_inv hz)
  rw [← key p hp.2, ← key q hq.2]
  refine (hL hp.1.2 hq.1.2).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact hC hp.1.1 hq.1.1

end Manifold
