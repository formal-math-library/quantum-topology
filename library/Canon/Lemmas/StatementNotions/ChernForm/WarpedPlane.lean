import Canon.Lemmas.StatementNotions.ChernForm.FubiniStudyMetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A plane with a wrong smooth structure

The homeomorphism `z ↦ |z|² z` of the plane, followed by a chart, is an open embedding of the plane
in the projective line for which the regular functions are smooth.  But their differentials vanish
at the origin.

## Main definitions

* `StatementNotions.warpedChart`: the embedding.
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace StatementNotions

open SchemePoints

/-- The homeomorphism `z ↦ |z|² z` of the plane, which is not a diffeomorphism. -/
def warp (z : ℂ) : ℂ := ‖z‖ ^ 2 • z

/-- The absolute value. -/
theorem norm_warp (z : ℂ) : ‖warp z‖ = ‖z‖ ^ 3 := by
  rw [warp, norm_smul, Real.norm_of_nonneg (by positivity)]
  ring

theorem hasFDerivAt_warp (z : ℂ) : HasFDerivAt warp
    (‖z‖ ^ 2 • ContinuousLinearMap.id ℝ ℂ + (2 • innerSL ℝ z).smulRight z) z :=
  (hasStrictFDerivAt_norm_sq z).hasFDerivAt.smul (hasFDerivAt_id z)

theorem contDiff_warp : ContDiff ℝ ∞ warp := (contDiff_norm_sq ℝ).smul contDiff_id

theorem isHomeomorph_warp : IsHomeomorph warp := by
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨contDiff_warp.continuous, ?_, ?_, ?_⟩
  · refine (isProperMap_iff_tendsto_cocompact.2 ⟨contDiff_warp.continuous, ?_⟩).isClosedMap
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine ((tendsto_pow_atTop three_ne_zero).comp tendsto_norm_cobounded_atTop).congr fun z => ?_
    exact (norm_warp z).symm
  · intro z w h
    have h1 : ‖z‖ = ‖w‖ := by
      have := congrArg norm h
      rw [norm_warp, norm_warp] at this
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) three_ne_zero).1 this
    by_cases hz : z = 0
    · subst hz
      exact (norm_eq_zero.1 (h1.symm.trans norm_zero)).symm
    · have h2 : ‖z‖ ^ 2 ≠ 0 := by positivity
      rw [warp, warp, ← h1] at h
      exact smul_right_injective ℂ h2 h
  · intro w
    by_cases hw : w = 0
    · exact ⟨0, by rw [hw, warp, smul_zero]⟩
    · have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
      refine ⟨(‖w‖ ^ (-2 / 3 : ℝ)) • w, ?_⟩
      rw [warp, norm_smul, Real.norm_of_nonneg (by positivity), smul_smul, mul_pow]
      have : (‖w‖ ^ (-2 / 3 : ℝ)) ^ 3 = ‖w‖ ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hw'.le]
        norm_num
      have h3 : (‖w‖ ^ (-2 / 3 : ℝ)) ^ 2 * ‖w‖ ^ 2 * ‖w‖ ^ (-2 / 3 : ℝ) = 1 := by
        rw [mul_right_comm, ← pow_succ, this, Real.rpow_neg hw'.le, Real.rpow_two,
          inv_mul_cancel₀ (by positivity)]
      rw [h3, one_smul]

/-- There are endomorphisms for which the differential is complex-linear. -/
theorem exists_fderiv_warp_apply (z : ℂ) :
    ∃ A : ℂ →L[ℝ] ℂ, ∀ v, fderiv ℝ warp z (A v) = Complex.I * fderiv ℝ warp z v := by
  by_cases hz : z = 0
  · refine ⟨0, fun v => ?_⟩
    have : fderiv ℝ warp z v = 0 := by
      rw [(hasFDerivAt_warp z).fderiv, hz]
      simp
    rw [this, mul_zero]
    exact map_zero _
  · have hinj : Function.Injective (fderiv ℝ warp z) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h0 : 0 < ‖z‖ ^ 2 := by positivity
      have h1 : ‖z‖ ^ 2 * ‖v‖ ^ 2 + 2 * ⟪z, v⟫ ^ 2 = 0 := by
        have h := congrArg (fun w => ⟪v, w⟫) hv
        rw [(hasFDerivAt_warp z).fderiv] at h
        simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_add_right, inner_smul_right,
          inner_zero_right, real_inner_self_eq_norm_sq, real_inner_comm] at h
        rw [← h]
        ring
      have h2 : ‖v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ⟪z, v⟫, sq_nonneg ‖v‖]
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
    let e := LinearEquiv.ofInjectiveEndo (fderiv ℝ warp z : ℂ →ₗ[ℝ] ℂ) hinj
    refine ⟨LinearMap.toContinuousLinearMap (e.symm.toLinearMap ∘ₗ
      (LinearMap.mulLeft ℝ Complex.I) ∘ₗ (fderiv ℝ warp z : ℂ →ₗ[ℝ] ℂ)), fun v => ?_⟩
    exact e.apply_symm_apply _

attribute [local instance] linePointsChartedSpace isManifold_linePoints

/-- A chart of the projective line composed with the homeomorphism `z ↦ |z|² z`. -/
def warpedChart (z : ℂ) : LinePoints := (linePointsChart 0).symm (warp z)

theorem isOpenEmbedding_warpedChart : Topology.IsOpenEmbedding warpedChart :=
  ((linePointsChart 0).symm.isOpenEmbedding rfl).comp isHomeomorph_warp.isOpenEmbedding

section Regular

variable {V : (projectiveLine ℂ).left.Opens} {z : ℂ} (f : Γ((projectiveLine ℂ).left, V))
  (hz : warpedChart z ∈ pointsIn (X := projectiveLine ℂ) V)

include hz

/-- Regular functions are smooth functions of `|z|² z`. -/
theorem exists_eq_comp_warp : ∃ G : ℂ → ℂ, AnalyticAt ℂ G (warp z) ∧
    (fun y => evalOrZero f (warpedChart y)) =ᶠ[𝓝 z] G ∘ warp := by
  have h0 : ∀ y, warpedChart y ∈ pointsIn (X := projectiveLine ℂ) (lineChart 0) := fun y =>
    (linePointsChart 0).map_target trivial
  have h1 : ∀ y, lineCoord 0 (warpedChart y) = warp y := fun y =>
    (linePointsChart 0).right_inv trivial
  obtain ⟨G, hG, e⟩ := exists_eq_comp_lineCoord 0 (h0 z) f hz
  rw [h1] at hG
  refine ⟨G, hG, ?_⟩
  filter_upwards [isOpenEmbedding_warpedChart.continuous.continuousAt.eventually e] with y hy
  exact hy.trans (congrArg G (h1 y))

/-- Regular functions are smooth. -/
theorem contMDiffAt_evalOrZero_warpedChart :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => evalOrZero f (warpedChart y)) z := by
  obtain ⟨G, hG, e⟩ := exists_eq_comp_warp f hz
  exact ((hG.contDiffAt.restrict_scalars ℝ).comp z
    contDiff_warp.contDiffAt).contMDiffAt.congr_of_eventuallyEq e

/-- The differentials of regular functions are multiples of that of `|z|² z`. -/
theorem mvfderiv_evalOrZero_warpedChart : ∃ c : ℂ, ∀ v : ℂ,
    mvfderiv 𝓘(ℝ, ℂ) (fun y => evalOrZero f (warpedChart y)) z v = c * fderiv ℝ warp z v := by
  obtain ⟨G, hG, e⟩ := exists_eq_comp_warp f hz
  refine ⟨deriv G (warp z), fun v => ?_⟩
  rw [mvfderiv_congr e]
  refine (mvfderiv_comp_apply hG.differentiableAt
    (contDiff_warp.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) v).trans ?_
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => deriv G (warp z) * L v) mfderiv_eq_fderiv

end Regular

/-- If `J` makes the differentials of regular functions complex-linear, then the metric of the
trivial line bundle has no curvature. -/
theorem exists_warped_metric {J : ∀ z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z}
    (hJ : ∀ {W : (projectiveLine ℂ).left.Opens} (f : Γ((projectiveLine ℂ).left, W)) (z : ℂ),
      warpedChart z ∈ pointsIn (X := projectiveLine ℂ) W → ∀ v,
        mvfderiv 𝓘(ℝ, ℂ) (fun y => evalOrZero f (warpedChart y)) z (J z v) =
          Complex.I * mvfderiv 𝓘(ℝ, ℂ) (fun y => evalOrZero f (warpedChart y)) z v) :
    ∃ h : ∀ {W : (projectiveLine ℂ).left.Opens}, Γ(lineTwist 0, W) → ℂ → ℝ,
      (∀ {W W' : (projectiveLine ℂ).left.Opens} (hW : W' ≤ W) (t : Γ(lineTwist 0, W))
        (f : Γ((projectiveLine ℂ).left, W')) (z : ℂ),
          warpedChart z ∈ pointsIn (X := projectiveLine ℂ) W' →
            h (f • (lineTwist 0).res hW t) z = ‖evalOrZero f (warpedChart z)‖ ^ 2 * h t z) ∧
      ∀ {W : (projectiveLine ℂ).left.Opens} (t : Γ(lineTwist 0, W)), IsGenerator (lineTwist 0) t →
        ∀ z, warpedChart z ∈ pointsIn (X := projectiveLine ℂ) W → 0 < h t z ∧
          ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (h t) z ∧
            Manifold.extDeriv 𝓘(ℝ, ℂ) (twistedDifferential J fun y => Real.log (h t y)) z = 0 := by
  have hU : ∀ z : ℂ, ∃ i, warpedChart z ∈ pointsIn (X := projectiveLine ℂ) (lineChart i) :=
    fun z => ⟨0, (linePointsChart 0).map_target trivial⟩
  have hs := isGenerator_coordinatePower 0
  have ha : ∀ i (p : LinePoints), powerLength 0 i p = 1 := fun i p => by
    rw [powerLength, pow_zero, inv_one]
  obtain ⟨h, hh⟩ := exists_metric (X := projectiveLine ℂ) (j := warpedChart) (coordinatePower 0) hs
    hU (fun _ _ => 1) fun i k V hi hk g hg z hz => by
      have := powerLength_eq 0 i k V hi hk g hg _ hz
      rwa [ha, ha] at this
  refine ⟨h, fun hW t f x hx => metric_smul_res hs hh hU hW t f x hx, fun {W} t ht z hz =>
    ⟨metric_pos hs hh hU (fun _ _ _ => one_pos) ht z hz, contMDiffAt_metric hs hh
      isOpenEmbedding_warpedChart.continuous (fun f _ hx => contMDiffAt_evalOrZero_warpedChart f hx)
      hU (fun _ _ _ => contMDiffAt_const) ht z hz, ?_⟩⟩
  obtain ⟨i, hi⟩ := hU z
  obtain ⟨V, f, hV, hf, e⟩ := exists_eq_norm_sq_mul hs hh ht hz hi
  have hev : ∀ᶠ y in 𝓝 z, warpedChart y ∈ pointsIn (X := projectiveLine ℂ) V :=
    isOpenEmbedding_warpedChart.continuous.continuousAt.eventually_mem
      ((isOpen_pointsIn V).mem_nhds hV)
  rw [extDeriv_twistedDifferential_congr J (hev.mono fun y hy => congrArg Real.log
    ((e y hy).trans (mul_one _)))]
  exact extDeriv_twistedDifferential_log_norm_sq
    ((contMDiffAt_evalOrZero_warpedChart f hV).of_le ENat.LEInfty.out) (hf z hV)
    (hev.mono fun y hy => hJ f y hy)

end StatementNotions
