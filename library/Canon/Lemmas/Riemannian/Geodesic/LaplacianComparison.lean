/-
Upper supports of the distance whose second derivatives add up to the Laplacian comparison.
-/
import Canon.Lemmas.Riemannian.Geodesic.Transport
import Canon.Lemmas.Riemannian.OrthonormalFields

/-!
# The Laplacian comparison in the support sense

Let `γ` be a unit geodesic on `[0, L]` from `z` to `a`.  Along the curves
`x ↦ exp_z (x b_i)` of an orthonormal basis at `z` the distance to `a` has upper supports
`L + S_i x + H_i x² / 2` with `∑ S_i² = 1` and

  `∑ H_i ≤ (n - 1) / L - ∫ (1 - s/L)² Ric(γ', γ')`.

The curves are read in the preferred chart at `z` up to second order, as `variationPoint`.

* `Riemannian.exists_upperSupport_dist_trace`: these supports.
* `Riemannian.nonneg_of_eventually_quadratic_nonneg`: second order test at a minimum.
* `Riemannian.eventually_sq_dist_variationPoint_le`: the squared distance to the point itself.
-/

open Bundle Set Filter MeasureTheory Module
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space)

/-- A quadratic that, up to every positive change of its leading coefficient, is nonnegative
near `0` has nonnegative leading coefficient. -/
theorem nonneg_of_eventually_quadratic_nonneg {S H : ℝ}
    (h : ∀ η > 0, ∀ᶠ x in 𝓝 (0 : ℝ), 0 ≤ S * x + (H + η) * x ^ 2) : 0 ≤ H := by
  by_contra hH
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (h (-H / 2) (by linarith))
  have h1 := hball (y := r / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos] <;> linarith)
  have h2 := hball (y := -(r / 2)) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos] <;> linarith)
  nlinarith [mul_pos hr hr]

variable {n : ℕ} {M : Type*}

/-- The second order curve in the direction `v`, as a function of the parameter. -/
theorem variationPoint_smul (G : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y v : Space n) (x : ℝ) :
    variationPoint G y (x • v) = y + x • (v - (x / 2) • christoffel G y v v) := by
  simp only [variationPoint, ← christoffelCLM_apply, map_smul, smul_apply]
  module

section Metric

variable [MetricSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))

/-- The squared distance from `z` to the point in direction `x v` from it is at most
`(|v|² + η) x²`. -/
theorem eventually_sq_dist_variationPoint_le
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    {e : OpenPartialHomeomorph M (Space n)} (he : e ∈ atlas (Space n) M) {z : M}
    (hz : z ∈ e.source) (v : Space n) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝 (0 : ℝ),
      dist z (e.symm (variationPoint (chartMetric g.inner e) (e z) (x • v))) ^ 2 ≤
        (chartMetric g.inner e (e z) v v + η) * x ^ 2 := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  set G := chartMetric g.inner e
  have hG := isMetricOn_chartMetric g he
  set w : ℝ → Space n := fun x => v - (x / 2) • christoffel G (e z) v v with hw
  have hvar : ∀ x : ℝ, variationPoint G (e z) (x • v) = e z + x • w x :=
    variationPoint_smul G (e z) v
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hz))
  have hy : e z ∈ e.target := e.map_source hz
  have hcw : Continuous w := continuous_const.sub
    ((continuous_id.div_const 2).smul continuous_const)
  -- the squared length of `w x` at the nearby points
  have hcont : ContinuousAt (fun p : Space n × ℝ => G p.1 (w p.2) (w p.2)) (e z, 0) := by
    have h1 : ContinuousAt G (e z) :=
      hG.contDiffOn.continuousOn.continuousAt (e.open_target.mem_nhds hy)
    have h2 : ContinuousAt (fun p : Space n × ℝ => w p.2) (e z, 0) :=
      (hcw.comp continuous_snd).continuousAt
    exact ((h1.comp_of_eq continuousAt_fst rfl).clm_apply h2).clm_apply h2
  have hlt : G (e z) (w 0) (w 0) < G (e z) v v + η := by
    simpa [hw] using hη
  obtain ⟨t, ht, htb⟩ := Metric.eventually_nhds_iff_ball.1 (hcont.eventually_lt continuousAt_const hlt)
  set u := min r t
  have hu : 0 < u := lt_min hr ht
  have hlim : Tendsto (fun x => (variationPoint G (e z) (x • v), x)) (𝓝 (0 : ℝ))
      (𝓝 (e z, 0)) := by
    simp only [hvar]
    exact Continuous.tendsto' ((continuous_const.add (continuous_id.smul hcw)).prodMk continuous_id)
      _ _ (by simp)
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ hu)] with x hx
  replace hx : dist (variationPoint G (e z) (x • v)) (e z) < u ∧ dist x 0 < u := max_lt_iff.1 hx
  have hA : 0 ≤ (G (e z) v v + η) * x ^ 2 := by
    refine mul_nonneg ?_ (sq_nonneg x)
    rcases eq_or_ne v 0 with rfl | hv
    · simpa using hη.le
    · linarith [hG.pos _ hy v hv]
  have key : Manifold.riemannianEDist (𝓡 n) (e.symm (e z))
      (e.symm (variationPoint G (e z) (x • v))) ≤
        ENNReal.ofReal √((G (e z) v v + η) * x ^ 2) := by
    refine riemannianEDist_chart_symm_le g he (convex_ball (e z) u)
      (fun q hq => hrt (Metric.ball_subset_ball (min_le_left _ _) hq))
      (Metric.mem_ball_self hu) hx.1 fun q hq => Real.sqrt_le_sqrt ?_
    rw [hvar, add_sub_cancel_left]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have h1 := (htb (q, x) (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.1 hq).trans_le (min_le_right _ _),
        hx.2.trans_le (min_le_right _ _)⟩)).le
    calc x * (x * G q (w x) (w x)) = G q (w x) (w x) * x ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
  rw [e.left_inv hz, hd, ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)] at key
  exact (pow_le_pow_left₀ dist_nonneg key 2).trans_eq (Real.sq_sqrt hA)

end Metric

variable [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))

/-- **The Laplacian comparison in the support sense.** The distance to `γ L` has, along second
order curves through `γ 0` in an orthonormal frame, upper supports whose second derivatives add
up to at most `(n - 1) / L` less the weighted Ricci curvature of `γ`. -/
theorem exists_upperSupport_dist_trace {γ : ℝ → M} {L : ℝ} (hL : 0 < L)
    (hγ : ∀ s ∈ Icc 0 L, IsUnitGeodesicAt g γ s) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    ∀ f : Fin n → Space n,
      (∀ i j, g.inner (γ 0) (f i) (f j) = if i = j then 1 else 0) →
    ∃ S H : Fin n → ℝ, ∑ i, S i ^ 2 = 1 ∧
      ∑ i, H i ≤ ((n : ℝ) - 1) / L - ∫ s in 0..L, (1 - s / L) ^ 2 * ricciAlong g γ s ∧
      ∀ i, ∀ η > 0, ∀ᶠ x in 𝓝 (0 : ℝ), Manifold.riemannianEDist (𝓡 n)
        ((chartAt (Space n) (γ 0)).symm (variationPoint
          (chartMetric g.inner (chartAt (Space n) (γ 0))) (chartAt (Space n) (γ 0) (γ 0))
          (x • f i))) (γ L) ≤ ENNReal.ofReal (L + S i * x + (H i + η) * x ^ 2 / 2) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  intro f hf
  set e := chartAt (Space n) (γ 0)
  set e' := chartAt (Space n) (γ L)
  have he : e ∈ atlas (Space n) M := chart_mem_atlas _ _
  have h0 : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.2 hL.le
  have hG : chartMetric g.inner e (e (γ 0)) = g.inner (γ 0) :=
    LocalModels.chartMetric_chartAt g.inner (γ 0)
  obtain ⟨Q', K, hT⟩ := exists_isTransport hL.le hγ he (mem_chart_source _ _)
    (e' := e') (chart_mem_atlas _ _) (mem_chart_source _ _) (ContinuousLinearMap.id ℝ (Space n))
  set T := deriv (e ∘ γ) 0 with hTdef
  set ℓ : Fin n → ℝ := fun i => chartMetric g.inner e (e (γ 0)) (f i) T with hℓ
  have hfG : ∀ i j, chartMetric g.inner e (e (γ 0)) (f i) (f j) = if i = j then 1 else 0 :=
    fun i j => by rw [hG]; exact hf i j
  have hli : LinearIndependent ℝ f := by
    refine Fintype.linearIndependent_iff.2 fun u hu j => ?_
    have := congrArg (fun w : Space n => chartMetric g.inner e (e (γ 0)) w (f j)) hu
    simpa [map_sum, hfG] using this
  set B := Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hB : ∀ i, B i = f i := fun i => by simp [B]
  -- the components of the velocity
  have hℓ1 : ∑ i, ℓ i ^ 2 = 1 := by
    have hsum : ∑ i, ℓ i • f i = T := by
      simp only [hℓ]
      rw [hG]
      exact sum_smul_eq_self_of_orthonormal hf T
    rw [← (hγ 0 h0).2 e he (mem_chart_source _ _), ← hTdef]
    conv_rhs => arg 1; arg 2; rw [← hsum]
    simp [map_sum, hℓ, sq]
  refine ⟨fun i => -ℓ i, fun i => (1 - ℓ i ^ 2) / L + ∫ s in 0..L, (1 - s / L) ^ 2 * K s (f i) (f i),
    by simpa using hℓ1, le_of_eq ?_, fun i η hη => ?_⟩
  · have hKi : ∀ i, IntervalIntegrable (fun s => (1 - s / L) ^ 2 * K s (f i) (f i)) volume 0 L :=
      fun i => intervalIntegrable_mul_apply hT.intervalIntegrable (by fun_prop) _ _
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, hℓ1,
      ← intervalIntegral.integral_finsetSum (fun i _ => hKi i), sub_eq_add_neg _ (∫ _ in 0..L, _),
      ← intervalIntegral.integral_neg]
    congr 1
    · simp
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hL.le] at hs
      simp only [← Finset.mul_sum]
      rw [← mul_neg, ← hT.trace_eq B (fun a b => by simpa [hB] using hfG a b) s hs]
      simp [hB]
  have hk : 0 < ‖f i‖ ^ 2 + 1 := by positivity
  have hev := hT.edist_le 1 (-1 / L) (η / 2 / (‖f i‖ ^ 2 + 1)) (by positivity)
  have hsm : Tendsto (fun x : ℝ => x • f i) (𝓝 0) (𝓝 (0 : Space n)) :=
    (continuous_id.smul continuous_const).tendsto' _ _ (by simp)
  filter_upwards [hsm.eventually hev] with x ⟨htop, hle⟩
  have e0 : (1 : ℝ) + -1 / L * 0 = 1 := by simp
  have eL : (1 : ℝ) + -1 / L * L = 0 := by field_simp; ring
  have hend : e'.symm (variationPoint (chartMetric g.inner e') (e' (γ L))
      ((0 : ℝ) • Q' (x • f i))) = γ L := by
    simp [variationPoint, ← christoffelCLM_apply, e', e'.left_inv (mem_chart_source _ (γ L))]
  simp only [e0, eL, one_smul, ContinuousLinearMap.id_apply, hend] at htop hle
  refine (ENNReal.ofReal_toReal htop).symm.trans_le (ENNReal.ofReal_le_ofReal (hle.trans ?_))
  have hKx : (∫ s in 0..L, (1 + -1 / L * s) ^ 2 * K s (x • f i) (x • f i)) =
      x ^ 2 * ∫ s in 0..L, (1 - s / L) ^ 2 * K s (f i) (f i) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hff : chartMetric g.inner e (e (γ 0)) (f i) (f i) = 1 := by simp [hfG]
  rw [hKx]
  simp only [map_smul, smul_apply, smul_eq_mul, hff, ← hTdef, sub_zero, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  have hη2 : η / 2 / (‖f i‖ ^ 2 + 1) * (x ^ 2 * ‖f i‖ ^ 2) ≤ η / 2 * x ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hk]
    nlinarith [mul_nonneg hη.le (sq_nonneg x)]
  show _ ≤ L + -ℓ i * x + ((1 - ℓ i ^ 2) / L + _ + η) * x ^ 2 / 2
  simp only [hℓ]
  refine le_of_eq_of_le (b := L + -chartMetric g.inner e (e (γ 0)) (f i) T * x +
    ((1 - chartMetric g.inner e (e (γ 0)) (f i) T ^ 2) / L +
      ∫ s in 0..L, (1 - s / L) ^ 2 * K s (f i) (f i)) * x ^ 2 / 2 +
    η / 2 / (‖f i‖ ^ 2 + 1) * (x ^ 2 * ‖f i‖ ^ 2)) ?_ (by linarith)
  field_simp

end Riemannian
