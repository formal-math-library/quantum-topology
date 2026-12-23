import Canon.Lemmas.AndersenKashaev.Parameter
import Canon.Lemmas.AndersenKashaev.ParameterBounds
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# Holomorphy in two variables of the logarithm of the quantum dilogarithm

An integral of functions of two complex variables, holomorphic on a ball and bounded by one
integrable function, is holomorphic at the centre; so the logarithm of Faddeev's quantum
dilogarithm is holomorphic in the parameter and the argument jointly.

## Main results

* `QuantisationTheory.FiveTwo.differentiableAt_integral_of_dominated_pair`
* `QuantisationTheory.FiveTwo.differentiableAt_faddeevPhiLog_pair`
-/

noncomputable section

open MeasureTheory Filter Topology Metric AndersenKashaev
open scoped Real

namespace QuantisationTheory.FiveTwo

/-- An integral of functions of two variables holomorphic on a ball and bounded by one integrable
function is differentiable at the centre. -/
theorem differentiableAt_integral_of_dominated_pair {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F : ℂ × ℂ → X → ℂ} {z₀ : ℂ × ℂ} {r : ℝ} (hr : 0 < r) {bound : X → ℝ}
    (hm : ∀ z ∈ ball z₀ r, AEStronglyMeasurable (F z) μ) (hb : Integrable bound μ)
    (h : ∀ x, ∀ z ∈ ball z₀ r, DifferentiableAt ℂ (fun z => F z x) z ∧ ‖F z x‖ ≤ bound x) :
    DifferentiableAt ℂ (fun z => ∫ x, F z x ∂μ) z₀ := by
  have hmem : z₀ ∈ ball z₀ r := mem_ball_self hr
  have hdir : ∀ v : ℂ × ℂ, ‖v‖ ≤ 1 →
      AEStronglyMeasurable (fun x => fderiv ℂ (fun z => F z x) z₀ v) μ := fun v hv => by
    set u : ℕ → ℂ := fun k => ((r / (k + 2) : ℝ) : ℂ)
    have hupos : ∀ k : ℕ, 0 < r / ((k : ℝ) + 2) := fun k => by positivity
    have hu : ∀ k, z₀ + u k • v ∈ ball z₀ r := fun k => by
      have h2 : (1 : ℝ) < k + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (hupos k).le]
      exact (mul_le_of_le_one_right (hupos k).le hv).trans_lt (div_lt_self hr h2)
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k x => (u k)⁻¹ • (F (z₀ + u k • v) x - F z₀ x))
      (fun k => ((hm _ (hu k)).sub (hm _ hmem)).const_smul ((u k)⁻¹))
      (Eventually.of_forall fun x => ?_)
    have hline : HasDerivAt (fun s : ℂ => F (z₀ + s • v) x) (fderiv ℂ (fun z => F z x) z₀ v) 0 := by
      have h1 : HasDerivAt (fun s : ℂ => z₀ + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z₀
      exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (h x z₀ hmem).1.hasFDerivAt h1 (by simp)
    have hk : Tendsto u atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
      · have hk : Tendsto (fun k : ℕ => r / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_div_atTop r
        exact ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero)).comp hk
      · exact Complex.ofReal_ne_zero.2 (hupos k).ne'
    simpa [Function.comp_def] using hline.tendsto_slope_zero.comp hk
  have hdm : AEStronglyMeasurable (fun x => fderiv ℂ (fun z => F z x) z₀) μ := by
    refine ((((hdir ((1 : ℂ), 0) (by simp [Prod.norm_def])).smul
      (aestronglyMeasurable_const (b := ContinuousLinearMap.fst ℂ ℂ ℂ))).add
      ((hdir ((0 : ℂ), 1) (by simp [Prod.norm_def])).smul
        (aestronglyMeasurable_const (b := ContinuousLinearMap.snd ℂ ℂ ℂ))))).congr
      (Eventually.of_forall fun x => ?_)
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨a, b⟩ := w
    have e : ((a, b) : ℂ × ℂ) = a • ((1 : ℂ), (0 : ℂ)) + b • ((0 : ℂ), (1 : ℂ)) := by simp
    conv_rhs => rw [e, map_add, map_smul, map_smul]
    simp [mul_comm]
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F)
    (F' := fun z x => fderiv ℂ (fun w => F w x) z) (bound := fun x => bound x / (r / 4))
    (ball_mem_nhds z₀ (half_pos hr))
    (eventually_of_mem (ball_mem_nhds z₀ hr) hm)
    (hb.mono' (hm _ hmem) (Eventually.of_forall fun x => (h x _ hmem).2)) hdm
    (Eventually.of_forall fun x z hz => ?_) (hb.div_const _)
    (Eventually.of_forall fun x z hz => ?_)).differentiableAt
  · have hsub : closedBall z (r / 4) ⊆ ball z₀ r := fun w hw => by
      rw [mem_ball] at hz ⊢
      rw [mem_closedBall] at hw
      linarith [dist_triangle w z z₀]
    exact StableMappingClass.Moduli.norm_fderiv_le_of_norm_le (by linarith)
      ((norm_nonneg _).trans (h x z₀ hmem).2) (fun y hy => (h x y (hsub hy)).1)
      fun y hy => (h x y (hsub hy)).2
  · exact (h x z (ball_subset_ball (by linarith) hz)).1.hasFDerivAt

/-- The width is continuous where the real part is positive. -/
theorem continuousAt_width {b : ℂ} (hb : 0 < b.re) : ContinuousAt width b := by
  unfold width
  exact Complex.continuous_re.continuousAt.add
    (Complex.continuous_re.continuousAt.comp (continuousAt_inv₀ (ne_zero_of_re_pos hb)))

/-- The logarithm of the quantum dilogarithm is holomorphic in the parameter and the argument
jointly. -/
theorem differentiableAt_faddeevPhiLog_pair {p : ℂ × ℂ} (hb : 0 < p.1.re)
    (hz : |p.2.im| < width p.1 / 2) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ => Complex.faddeevPhiLog q.1 q.2) p := by
  obtain ⟨c, h0, hc⟩ := exists_isHeight hb
  set δ : ℝ := (width p.1 - 2 * |p.2.im|) / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  have hw : ContinuousAt (fun q : ℂ × ℂ => width q.1 - 2 * |q.2.im|) p :=
    ((continuousAt_width hb).comp continuousAt_fst).sub
      (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp continuousAt_snd).abs)
  have hev : ∀ᶠ q : ℂ × ℂ in 𝓝 p, (0 < q.1.re ∧ IsHeight q.1 c) ∧
      δ < width q.1 - 2 * |q.2.im| :=
    (continuousAt_fst.eventually (eventually_isHeight hb hc)).and
      (continuousAt_const.eventually_lt hw (by linarith))
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1 hev
  set S : Set ℂ := Prod.fst '' closedBall p ε
  have hS : IsCompact S := (isCompact_closedBall p ε).image continuous_fst
  obtain ⟨K, hK0, hK⟩ := norm_kernel_le_uniform hS hc.1 (by
    rintro _ ⟨q, hq, rfl⟩
    exact (hball hq).1)
  refine DifferentiableAt.congr_of_eventuallyEq
    (f := fun q : ℂ × ℂ => ∫ t : ℝ, kernel q.1 q.2 (t + c * Complex.I)) ?_ ?_
  · refine differentiableAt_integral_of_dominated_pair hε
      (bound := fun t : ℝ => K * Real.exp (2 * (|p.2.re| + ε) * |c|) * Real.exp (-δ * |t|))
      (fun q hq => (continuous_kernel (hball (ball_subset_closedBall hq)).1.1
        (hball (ball_subset_closedBall hq)).1.2 _).aestronglyMeasurable)
      ((StateIntegral.integrable_exp_neg_mul_abs hδ0).const_mul _) fun t q hq => ⟨?_, ?_⟩
    · obtain ⟨⟨hre, hh⟩, -⟩ := hball (ball_subset_closedBall hq)
      have hwne : (t : ℂ) + c * Complex.I ≠ 0 := fun e =>
        hc.1 (by simpa using congrArg Complex.im e)
      have hd := denom_ne_zero hre hwne (by simpa using hh.2.1) (by simpa using hh.2.2)
      have hbne := ne_zero_of_re_pos hre
      simp only [kernel]
      have hn : DifferentiableAt ℂ (fun r : ℂ × ℂ =>
          Complex.exp (-2 * Complex.I * r.2 * ((t : ℂ) + c * Complex.I))) q := by fun_prop
      have h1 : DifferentiableAt ℂ
          (fun r : ℂ × ℂ => Complex.sinh (r.1 * ((t : ℂ) + c * Complex.I))) q := by fun_prop
      have h2 : DifferentiableAt ℂ
          (fun r : ℂ × ℂ => Complex.sinh (((t : ℂ) + c * Complex.I) / r.1)) q :=
        DifferentiableAt.csinh (by fun_prop (disch := exact hbne))
      have h3 := (((h1.const_mul 4).mul h2).mul_const ((t : ℂ) + c * Complex.I)).inv hd
      simpa only [div_eq_mul_inv] using! hn.mul h3
    · have hq' := ball_subset_closedBall hq
      refine (hK q.1 ⟨q, hq', rfl⟩ q.2 t).trans ?_
      have h2 : |q.2.re| ≤ |p.2.re| + ε := by
        rw [mem_ball, dist_eq_norm] at hq
        have h3 := (Complex.abs_re_le_norm (q.2 - p.2)).trans ((norm_snd_le (q - p)).trans hq.le)
        rw [Complex.sub_re] at h3
        linarith [abs_sub_abs_le_abs_sub q.2.re p.2.re]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le)
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [(hball hq').2]) (abs_nonneg t)))
        (Real.exp_pos _).le (by positivity)
      have h3 := le_abs_self (q.2.re * c)
      rw [abs_mul] at h3
      nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg c)]
  · filter_upwards [hev] with q hq
    obtain ⟨d0, hd⟩ := isHeight_default hq.1.1
    exact integral_kernel_height_eq hq.1.1 hd d0 hq.1.2 h0 (by linarith [hq.2])

end QuantisationTheory.FiveTwo

end
