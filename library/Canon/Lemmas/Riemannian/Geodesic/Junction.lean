/-
Second order variations read in two charts.
-/
import Canon.Lemmas.Analysis.SecondOrder
import Canon.Lemmas.Riemannian.Geodesic.NormalBall
import Canon.Lemmas.Riemannian.Geodesic.PieceVariation

/-!
# Second order variations in two charts

* `Riemannian.eventually_norm_transition_sub_le`: a change of coordinates carries
  `variationPoint g y V` to `variationPoint g' (τ y) (Dτ V)` up to `o(‖V‖²)`.
* `Riemannian.exists_edist_symm_le_mul`: near a point of a chart the distance is at most a
  multiple of the distance of the coordinates.
* `Riemannian.eventually_edist_junction_le`: the two readings of a variation of a point have
  distance `o(‖V‖²)`.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Coordinates

variable {m m' : E → E →L[ℝ] E →L[ℝ] ℝ} {U U' : Set E} {τ : E → E} {y : E}

/-- A second order variation goes over to other coordinates up to `o(‖V‖²)`. -/
theorem eventually_norm_transition_sub_le (hm : IsMetricOn m U) (hm' : IsMetricOn m' U')
    (hy : y ∈ U) (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 2 τ y) (hp : PullsBackNear m m' τ y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ V in 𝓝 (0 : E),
      ‖τ (variationPoint m y V) - variationPoint m' (τ y) (fderiv ℝ τ y V)‖ ≤ ε * ‖V‖ ^ 2 := by
  set A := fderiv ℝ τ y
  set B := fderiv ℝ (fderiv ℝ τ) y
  set C := christoffelCLM m y
  set C' := christoffelCLM m' (τ y)
  -- the expansion of the transition
  have hf : ContDiffAt ℝ 2 (fun q : ℝ × E => τ q.2) ((0 : ℝ), y) := hτ.comp _ contDiffAt_snd
  have hs : derivSnd (fun q : ℝ × E => τ q.2) ((0 : ℝ), y) = A :=
    (((eventually_hasFDerivAt_slice hf).self_of_nhds).fderiv).symm
  have hss : derivSndSnd (fun q : ℝ × E => τ q.2) ((0 : ℝ), y) = B := derivSndSnd_eq hf
  set W : E → E := fun V => V - (1 / 2 : ℝ) • C V V with hW
  have hWc : Continuous W :=
    continuous_id.sub ((C.continuous.clm_apply continuous_id).const_smul _)
  have htend : Tendsto (fun V => (((0 : ℝ), y), y + W V)) (𝓝 (0 : E)) (𝓝 (((0 : ℝ), y), y)) :=
    Continuous.tendsto' (continuous_const.prodMk (continuous_const.add hWc)) _ _ (by simp [W])
  set c := ‖C‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  set D := 3 * c * (‖B‖ + 1) with hD
  filter_upwards [htend.eventually (eventually_taylor_two hf (show 0 < ε / 8 by positivity)),
    closedBall_mem_nhds (0 : E) (show 0 < min (1 / c) (ε / D) by positivity)] with V hV hsmall
  rw [mem_closedBall_zero_iff, le_min_iff, le_div_iff₀ hc0] at hsmall
  obtain ⟨hV1, hV2⟩ := hsmall
  rw [le_div_iff₀ (by positivity)] at hV2
  simp only [hs, hss, add_sub_cancel_left] at hV
  set v := ‖V‖ with hv
  have hv0 : 0 ≤ v := norm_nonneg _
  have hWV : ‖W V - V‖ ≤ c * v ^ 2 := by
    rw [hW, sub_sub_cancel_left, norm_neg, norm_smul]
    have h1 := C.le_opNorm₂ V V
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith [norm_nonneg (C V V), norm_nonneg C]
  have hWn : ‖W V‖ ≤ 2 * v := by
    have h1 := norm_le_norm_add_norm_sub' (W V) V
    nlinarith [norm_sub_rev (W V) V]
  have key := fderiv_christoffel hm hm' hy hy' hτ hp V V
  rw [← christoffelCLM_apply, ← christoffelCLM_apply] at key
  change A (C V V) = B V V + C' (A V) (A V) at key
  have e : τ (variationPoint m y V) - variationPoint m' (τ y) (A V) =
      (τ (y + W V) - τ y - A (W V) - (2⁻¹ : ℝ) • B (W V) (W V)) +
        (2⁻¹ : ℝ) • (B (W V - V) (W V) + B V (W V - V)) := by
    have e1 : variationPoint m y V = y + W V := by
      simp [variationPoint, W, C, add_sub_assoc]
    have e2 : A (W V) = A V - (1 / 2 : ℝ) • (B V V + C' (A V) (A V)) := by
      rw [hW, map_sub, map_smul, key]
    rw [e1, e2, variationPoint, ← christoffelCLM_apply]
    simp only [map_sub, sub_apply]
    change τ (y + W V) - (τ y + A V - (1 / 2 : ℝ) • C' (A V) (A V)) = _
    module
  have hB1 : ‖B (W V - V) (W V)‖ ≤ ‖B‖ * (c * v ^ 2) * (2 * v) :=
    (B.le_opNorm₂ _ _).trans (by gcongr)
  have hB2 : ‖B V (W V - V)‖ ≤ ‖B‖ * v * (c * v ^ 2) := (B.le_opNorm₂ _ _).trans (by gcongr)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  have h3 := norm_add_le (B (W V - V) (W V)) (B V (W V - V))
  have h4 : ε / 8 * ‖W V‖ * ‖W V‖ ≤ ε / 2 * v ^ 2 := by
    nlinarith [mul_le_mul hWn hWn (norm_nonneg _) (by positivity)]
  have h5 : 3 * c * ‖B‖ * v ^ 3 ≤ ε * v ^ 2 := by
    have : v * D ≤ ε := hV2
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg v), mul_nonneg hc0.le (pow_nonneg hv0 3)]
  linarith

end Coordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- Near a point of a chart the distance is bounded by the distance of the coordinates. -/
theorem exists_edist_symm_le_mul {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {y : E}
    (hy : y ∈ e.target) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ C, 0 < C ∧ ∀ᶠ z : E × E in 𝓝 (y, y), Manifold.riemannianEDist 𝓘(ℝ, E) (e.symm z.1)
      (e.symm z.2) ≤ ENNReal.ofReal (C * ‖z.1 - z.2‖) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hG := isMetricOn_chartMetric g he
  have hcont : ContinuousAt (chartMetric g.inner e) y :=
    hG.contDiffOn.continuousOn.continuousAt (e.open_target.mem_nhds hy)
  set C := ‖chartMetric g.inner e y‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hcont.norm.eventually_lt continuousAt_const (lt_add_one _ :
      ‖chartMetric g.inner e y‖ < C)).and (e.open_target.mem_nhds hy))
  refine ⟨√C, Real.sqrt_pos.2 hC0, ?_⟩
  filter_upwards [prod_mem_nhds (ball_mem_nhds y hr) (ball_mem_nhds y hr)] with z hz
  refine riemannianEDist_chart_symm_le g he (convex_ball y r) (fun w hw => (hball w hw).2)
    hz.1 hz.2 fun w hw => ?_
  rw [← Real.sqrt_sq (norm_nonneg (z.1 - z.2)), ← Real.sqrt_mul hC0.le, norm_sub_rev]
  refine Real.sqrt_le_sqrt ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs, sq, ← mul_assoc]
  exact ((chartMetric g.inner e w).le_opNorm₂ _ _).trans (by gcongr; exact (hball w hw).1.le)

/-- **The junction of two readings.** The variations of the point `z` by `V`, read in two charts,
have distance `o(‖V‖²)`. -/
theorem eventually_edist_junction_le {e f : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    (hf : f ∈ atlas E M) {z : M} (hze : z ∈ e.source) (hzf : z ∈ f.source) {η : ℝ} (hη : 0 < η) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ V in 𝓝 (0 : E), Manifold.riemannianEDist 𝓘(ℝ, E)
      (e.symm (variationPoint (chartMetric g.inner e) (e z) V))
      (f.symm (variationPoint (chartMetric g.inner f) (f z)
        (fderiv ℝ (f ∘ e.symm) (e z) V))) ≤ ENNReal.ofReal (η * ‖V‖ ^ 2) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hy := e.map_source hze
  have hy' : e.symm (e z) ∈ f.source := by rwa [e.left_inv hze]
  have hτz : (f ∘ e.symm) (e z) = f z := by simp [e.left_inv hze]
  obtain ⟨C, hC, hCd⟩ := exists_edist_symm_le_mul g hf (f.map_source hzf)
  have hn := eventually_norm_transition_sub_le (isMetricOn_chartMetric g he)
    (isMetricOn_chartMetric g hf) hy (by rw [hτz]; exact f.map_source hzf)
    ((contDiffAt_transition he hf hy hy').of_le (WithTop.coe_le_coe.2 le_top))
    (pullsBackNear_chartMetric g he hf hy hy') (div_pos hη hC)
  rw [hτz] at hn
  have hvp : ∀ (G : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E),
      Continuous (variationPoint G y) ∧ variationPoint G y 0 = y := fun G y =>
    ⟨by
      simp only [funext fun V => show variationPoint G y V =
        y + V - (1 / 2 : ℝ) • christoffelCLM G y V V from rfl]
      exact (continuous_const.add continuous_id).sub
        (((christoffelCLM G y).continuous.clm_apply continuous_id).const_smul _),
    by simp [variationPoint, ← christoffelCLM_apply]⟩
  obtain ⟨hv1, hv10⟩ := hvp (chartMetric g.inner e) (e z)
  obtain ⟨hv2, hv20⟩ := hvp (chartMetric g.inner f) (f z)
  have hW : e.target ∩ e.symm ⁻¹' f.source ∈ 𝓝 (e z) :=
    inter_mem (e.open_target.mem_nhds hy)
      ((e.continuousAt_symm hy).preimage_mem_nhds (f.open_source.mem_nhds hy'))
  have ht : Tendsto (fun V => ((f ∘ e.symm) (variationPoint (chartMetric g.inner e) (e z) V),
      variationPoint (chartMetric g.inner f) (f z) (fderiv ℝ (f ∘ e.symm) (e z) V)))
      (𝓝 0) (𝓝 (f z, f z)) := by
    refine Tendsto.prodMk_nhds ?_ ((hv2.comp (fderiv ℝ (f ∘ e.symm) (e z)).continuous).tendsto'
      _ _ (by simp [hv20]))
    have := ((contDiffAt_transition he hf hy hy').continuousAt).tendsto.comp
      (hv1.tendsto' 0 _ hv10)
    rwa [hτz] at this
  filter_upwards [hn, ht.eventually hCd, (hv1.tendsto' 0 _ hv10).eventually hW] with V h1 h2 h3
  simp only [Function.comp_apply, f.left_inv h3.2] at h2
  refine h2.trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h1 hC.le).trans_eq ?_))
  rw [← mul_assoc, mul_div_cancel₀ _ hC.ne']

end Riemannian
