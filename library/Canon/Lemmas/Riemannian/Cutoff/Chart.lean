/-
Riemannian distances inside one chart, and mollification in coordinates.
-/
import Canon.Lemmas.Riemannian.ChartMetric
import Canon.Lemmas.Riemannian.Warped
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A Riemannian metric inside a chart

* `Riemannian.chartMetric_apply_fderiv`: the change of chart for the coordinate expression.
* `Riemannian.exists_closedBall_chartMetric_comparable_of_lt`,
  `exists_closedBall_chartMetric_comparable`: on a small closed ball of coordinates the coordinate
  metrics at two points differ at most by a given factor `κ > 1`, respectively `2`.
* `Riemannian.riemannianEDist_chart_symm_le`: a segment of coordinates bounds the distance.
* `Riemannian.exists_contDiff_approx_of_quadratic_bound`: mollification of a function that is
  Lipschitz for each of a family of quadratic forms keeps these Lipschitz bounds for the
  derivative.
-/

open Bundle Set Metric MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal Convolution

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- The coordinate expressions of a metric in two charts correspond under the derivative of the
change of coordinates. -/
theorem chartMetric_apply_fderiv {e e' : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    (he' : e' ∈ atlas E M) {y : E} (hy : y ∈ e.target) (hx : e.symm y ∈ e'.source) (v w : E) :
    chartMetric g.inner e' (e' (e.symm y)) (fderiv ℝ (e' ∘ e.symm) y v)
      (fderiv ℝ (e' ∘ e.symm) y w) = chartMetric g.inner e y v w := by
  have hc : (fderiv ℝ (e' ∘ e.symm) y : E →L[ℝ] E) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e' (e.symm y)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp y (mdifferentiableAt_atlas he' hx) (mdifferentiableAt_atlas_symm he hy)
  rw [hc]
  exact chartMetric_apply_mfderiv g he' hx _ _

/-- Around each point of the target of a chart there is a closed ball of coordinates on which the
coordinate metrics are comparable with each other up to a given factor `κ > 1` and are bounded
below by a positive multiple of the Euclidean norm. -/
theorem exists_closedBall_chartMetric_comparable_of_lt [FiniteDimensional ℝ E]
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {c : E} (hc : c ∈ e.target) {κ : ℝ}
    (hκ : 1 < κ) :
    ∃ r > 0, ∃ a > 0, closedBall c r ⊆ e.target ∧
      (∀ y ∈ closedBall c r, ∀ v : E, a * ‖v‖ ^ 2 ≤ chartMetric g.inner e y v v) ∧
      ∀ y ∈ closedBall c r, ∀ z ∈ closedBall c r, ∀ v : E,
        chartMetric g.inner e z v v ≤ κ * chartMetric g.inner e y v v := by
  have hG := isMetricOn_chartMetric g he
  obtain ⟨b, hb, hbG⟩ := LocalModels.exists_pos_mul_sq_le _ fun u hu => hG.pos c hc u hu
  set θ : ℝ := (κ - 1) / (κ + 1)
  have hθ : 0 < θ := div_pos (sub_pos.2 hκ) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hθκ : 1 + θ = κ * (1 - θ) := by
    simp only [θ]
    field_simp
    ring
  have hcont : ContinuousAt (chartMetric g.inner e) c :=
    hG.contDiffOn.continuousOn.continuousAt (e.open_target.mem_nhds hc)
  obtain ⟨r₁, hr₁, hr₁G⟩ := Metric.continuousAt_iff.1 hcont (θ * b) (by positivity)
  obtain ⟨r₂, hr₂, hr₂t⟩ := Metric.isOpen_iff.1 e.open_target c hc
  have hsub : closedBall c (min r₁ r₂ / 2) ⊆ ball c r₁ ∩ ball c r₂ := fun y hy => by
    have h1 := mem_closedBall.1 hy
    have h2 := min_le_left r₁ r₂
    have h3 := min_le_right r₁ r₂
    have h4 : 0 < min r₁ r₂ := lt_min hr₁ hr₂
    exact ⟨mem_ball.2 (by linarith), mem_ball.2 (by linarith)⟩
  have key : ∀ y ∈ closedBall c (min r₁ r₂ / 2), ∀ v : E,
      |chartMetric g.inner e y v v - chartMetric g.inner e c v v| ≤
        θ * chartMetric g.inner e c v v := fun y hy v => by
    have h1 : ‖chartMetric g.inner e y - chartMetric g.inner e c‖ ≤ θ * b := by
      rw [← dist_eq_norm]
      exact (hr₁G (mem_ball.1 (hsub hy).1)).le
    calc |chartMetric g.inner e y v v - chartMetric g.inner e c v v|
        = ‖(chartMetric g.inner e y - chartMetric g.inner e c) v v‖ := by
          simp [Real.norm_eq_abs]
      _ ≤ ‖chartMetric g.inner e y - chartMetric g.inner e c‖ * ‖v‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ θ * b * ‖v‖ * ‖v‖ := by gcongr
      _ ≤ θ * chartMetric g.inner e c v v := by
          rw [mul_assoc, mul_assoc, ← pow_two]
          exact mul_le_mul_of_nonneg_left (hbG v) hθ.le
  refine ⟨min r₁ r₂ / 2, by positivity, (1 - θ) * b, mul_pos (sub_pos.2 hθ1) hb,
    fun y hy => hr₂t (hsub hy).2, fun y hy v => ?_, fun y hy z hz v => ?_⟩
  · rw [mul_assoc]
    nlinarith [abs_le.1 (key y hy v), mul_le_mul_of_nonneg_left (hbG v) (sub_pos.2 hθ1).le]
  · calc chartMetric g.inner e z v v ≤ (1 + θ) * chartMetric g.inner e c v v := by
          linarith [(abs_le.1 (key z hz v)).2]
      _ = κ * ((1 - θ) * chartMetric g.inner e c v v) := by rw [hθκ, mul_assoc]
      _ ≤ κ * chartMetric g.inner e y v v :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (key y hy v)).1]) (by linarith)

/-- Around each point of the target of a chart there is a closed ball of coordinates on which the
coordinate metrics are comparable with each other up to a factor `2` and are bounded below by a
positive multiple of the Euclidean norm. -/
theorem exists_closedBall_chartMetric_comparable [FiniteDimensional ℝ E]
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {c : E} (hc : c ∈ e.target) :
    ∃ r > 0, ∃ a > 0, closedBall c r ⊆ e.target ∧
      (∀ y ∈ closedBall c r, ∀ v : E, a * ‖v‖ ^ 2 ≤ chartMetric g.inner e y v v) ∧
      ∀ y ∈ closedBall c r, ∀ z ∈ closedBall c r, ∀ v : E,
        chartMetric g.inner e z v v ≤ 2 * chartMetric g.inner e y v v :=
  exists_closedBall_chartMetric_comparable_of_lt g he hc one_lt_two

/-- If the coordinate metric gives the vector from `y` to `z` a length at most `a` at every point
of a convex set of coordinates that contains both, then the points of the manifold with these
coordinates have distance at most `a`. -/
theorem riemannianEDist_chart_symm_le {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    {s : Set E} (hs : Convex ℝ s) (hst : s ⊆ e.target) {y z : E} (hy : y ∈ s) (hz : z ∈ s)
    {a : ℝ} (h : ∀ w ∈ s, √(chartMetric g.inner e w (z - y) (z - y)) ≤ a) :
    (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E) (e.symm y) (e.symm z)) ≤ ENNReal.ofReal a := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let η : ℝ → E := fun t => y + t • (z - y)
  have hηs : MapsTo η (Icc 0 1) s := fun t ht => hs.add_smul_sub_mem hy hz ht
  have hηd : ∀ t, HasDerivAt η (z - y) t := fun t => by
    simpa [η] using ((hasDerivAt_id t).smul_const (z - y)).const_add y
  have hηm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η :=
    contMDiff_iff_contDiff.2 (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hsymm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 e.symm e.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (n := ∞) he)).of_le
      (by simp)
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (e.symm ∘ η) (Icc 0 1) :=
    hsymm.comp hηm.contMDiffOn fun t ht => hst (hηs ht)
  refine (Manifold.riemannianEDist_le_pathELength hγ (by simp [η]) (by simp [η])
    zero_le_one).trans ?_
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e.symm ∘ η) (Icc 0 1) t 1‖ₑ
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal a := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
          (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
        have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η (Icc 0 1) t (1 : ℝ) = z - y := by
          rw [mfderivWithin_eq_fderivWithin]
          show fderivWithin ℝ η (Icc 0 1) t 1 = z - y
          rw [fderivWithin_derivWithin]
          exact (hηd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
        have hc : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e.symm ∘ η) (Icc 0 1) t =
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (η t)).comp
              (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η (Icc 0 1) t) :=
          mfderiv_comp_mfderivWithin t (mdifferentiableAt_atlas_symm he (hst (hηs ht)))
            ((hηm t).mdifferentiableAt one_ne_zero).mdifferentiableWithinAt hu
        have h2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e.symm ∘ η) (Icc 0 1) t (1 : ℝ) =
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (η t) (z - y) := by
          rw [hc]
          exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (η t)) h1
        refine le_of_eq_of_le
          (congrArg (fun v : TangentSpace 𝓘(ℝ, E) (e.symm (η t)) => ‖v‖ₑ) h2) ?_
        rw [← ofReal_norm, norm_eq_sqrt_real_inner]
        exact ENNReal.ofReal_le_ofReal (h (η t) (hηs ht))
    _ = ENNReal.ofReal a := by simp

/-- **Mollification keeps Lipschitz bounds given by quadratic forms.** Let `F` on a closed ball be
Lipschitz for each quadratic form `Q y`, `y` a point of the concentric ball of half the radius.
Then `F` is uniformly close on the smaller ball to smooth functions whose derivatives at `y` are
bounded by `Q y`. -/
theorem exists_contDiff_approx_of_quadratic_bound [FiniteDimensional ℝ E] {F : E → ℝ} {c : E}
    {r : ℝ} (hr : 0 < r) (hF : ContinuousOn F (closedBall c r)) (Q : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hQ : ∀ y ∈ ball c (r / 2), ∀ a ∈ closedBall c r, ∀ b ∈ closedBall c r,
      |F b - F a| ≤ √(2 * Q y (b - a) (b - a)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ (∀ y ∈ ball c (r / 2), |h y - F y| ≤ ε) ∧
      ∀ y ∈ ball c (r / 2), ∀ v : E, |fderiv ℝ h y v| ≤ √(2 * Q y v v) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall c r).uniformContinuousOn_of_continuous hF) ε hε
  set ρ : ℝ := min δ (r / 4)
  have hρ : 0 < ρ := lt_min hδ (by positivity)
  let φ : ContDiffBump (0 : E) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let F₀ : E → ℝ := (closedBall c r).indicator F
  have hF₀ : Integrable F₀ μ :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (hF.integrableOn_compact (isCompact_closedBall c r))
  let h : E → ℝ := φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] F₀
  have hh : ContDiff ℝ ∞ h :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hF₀.locallyIntegrable
  have hconv : ∀ x, ConvolutionExistsAt (φ.normed μ) F₀ x (ContinuousLinearMap.lsmul ℝ ℝ) μ :=
    fun x => φ.hasCompactSupport_normed.convolutionExists_left _ φ.continuous_normed
      hF₀.locallyIntegrable x
  have hnear : ∀ y ∈ ball c (r / 2), ∀ x, ‖x - y‖ ≤ r / 4 + r / 4 → x ∈ closedBall c r :=
    fun y hy x hx => by
      rw [mem_closedBall]
      have := dist_triangle x y c
      rw [dist_eq_norm x y] at this
      linarith [mem_ball.1 hy]
  refine ⟨h, hh, fun y hy => ?_, fun y hy v => ?_⟩
  · have hyr : y ∈ closedBall c r := hnear y hy y (by simp; positivity)
    have hF0y : F₀ y = F y := indicator_of_mem hyr F
    rw [← Real.dist_eq, ← hF0y]
    refine φ.dist_normed_convolution_le hF₀.aestronglyMeasurable fun x hx => ?_
    have hxρ : dist x y < ρ := mem_ball.1 hx
    have hxr : x ∈ closedBall c r := hnear y hy x (by
      rw [← dist_eq_norm]
      linarith [min_le_right δ (r / 4)])
    rw [hF0y, show F₀ x = F x from indicator_of_mem hxr F]
    exact (hδF x hxr y hyr (hxρ.trans_le (min_le_left _ _))).le
  · set L := √(2 * Q y v v)
    have hd : HasDerivAt (fun τ : ℝ => h (y + τ • v)) (fderiv ℝ h y v) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => y + τ • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
      have h2 : HasFDerivAt h (fderiv ℝ h y) (y + (0 : ℝ) • v) := by
        simpa using (hh.differentiable (by simp) y).hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hb : ∀ᶠ τ : ℝ in 𝓝 0,
        ‖h (y + τ • v) - h (y + (0 : ℝ) • v)‖ ≤ L * ‖τ - 0‖ := by
      have ht : Tendsto (fun τ : ℝ => ‖τ • v‖) (𝓝 0) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [ht.eventually_le_const (show (0 : ℝ) < r / 4 by positivity)] with τ hτ
      simp only [zero_smul, add_zero, sub_zero]
      have hpt : ∀ t, ‖φ.normed μ t * F₀ (y + τ • v - t) - φ.normed μ t * F₀ (y - t)‖ ≤
          φ.normed μ t * (L * ‖τ‖) := fun t => by
        by_cases ht : φ.normed μ t = 0
        · simp [ht]
        have htρ : ‖t‖ < ρ := by
          have : t ∈ Function.support (φ.normed μ) := ht
          rw [φ.support_normed_eq] at this
          simpa using this
        have htr : ‖t‖ ≤ r / 4 := htρ.le.trans (min_le_right _ _)
        have ha : y - t ∈ closedBall c r := hnear y hy _ (by
          rw [sub_sub_cancel_left, norm_neg]; linarith)
        have hb' : y + τ • v - t ∈ closedBall c r := hnear y hy _ (by
          rw [show y + τ • v - t - y = τ • v - t by abel]
          linarith [norm_sub_le (τ • v) t])
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed t),
          show F₀ (y - t) = F (y - t) from indicator_of_mem ha F,
          show F₀ (y + τ • v - t) = F (y + τ • v - t) from indicator_of_mem hb' F]
        refine mul_le_mul_of_nonneg_left ((hQ y hy _ ha _ hb').trans_eq ?_) (φ.nonneg_normed t)
        rw [show y + τ • v - t - (y - t) = τ • v by abel]
        simp only [map_smul, smul_apply, smul_eq_mul]
        rw [show 2 * (τ * (τ * Q y v v)) = τ ^ 2 * (2 * Q y v v) by ring,
          Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq_eq_abs, Real.norm_eq_abs, mul_comm]
      have hi : ∀ x, Integrable (fun t => φ.normed μ t * F₀ (x - t)) μ := fun x => hconv x
      show ‖(∫ t, φ.normed μ t * F₀ (y + τ • v - t) ∂μ) - ∫ t, φ.normed μ t * F₀ (y - t) ∂μ‖ ≤ _
      rw [← integral_sub (hi _) (hi _)]
      refine (norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
        (Eventually.of_forall hpt)).trans_eq ?_
      rw [integral_mul_const, φ.integral_normed, one_mul]
    have hle := hd.hasFDerivAt.le_of_lip' (Real.sqrt_nonneg _) hb
    rwa [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs] at hle

end Riemannian
