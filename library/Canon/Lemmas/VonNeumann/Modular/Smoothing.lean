import Canon.Lemmas.VonNeumann.Modular.Tomita
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral

/-!
# Gaussian smoothing along the modular group

For `δ > 0` the Gaussian average of the unitary group is `exp (-δ L ^ 2)`, and the Gaussian
average of `U t a U (-t)`, shifted into the complex plane by `i s`, intertwines `exp (s L)` with
the unshifted average.

## Main results

* `TomitaTakesaki.IsGapOperator.integral_gauss_flow`: the average of the group.
* `TomitaTakesaki.IsGapOperator.inner_smooth_intertwine`: the intertwining property.
* `TomitaTakesaki.IsGapOperator.tendsto_smooth`: convergence to the identity.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexOrder

namespace TomitaTakesaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The heat kernel at a complex point. -/
noncomputable def gauss (δ : ℝ) (z : ℂ) : ℂ :=
  ((Real.sqrt (4 * Real.pi * δ))⁻¹ : ℝ) * Complex.exp (-(1 / (4 * δ) : ℝ) * z ^ 2)

/-- The Gaussian multiplier, with an exponential tilt. -/
noncomputable def gaussMult (δ s x : ℝ) : ℂ := (Real.exp (-δ * x ^ 2 + s * x) : ℂ)

/-- The multiplier is bounded. -/
theorem norm_gaussMult_le {δ : ℝ} (hδ : 0 < δ) (s x : ℝ) :
    ‖gaussMult δ s x‖ ≤ Real.exp (s ^ 2 / (4 * δ)) := by
  rw [gaussMult, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.2 ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * δ * x - s)]

/-- The multiplier is a bounded function. -/
theorem isBoundedFun_gaussMult {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : IsBoundedFun (gaussMult δ s) :=
  ⟨by unfold gaussMult; fun_prop, _, norm_gaussMult_le hδ s⟩

/-- The multiplier is real. -/
theorem star_gaussMult (δ s x : ℝ) : star (gaussMult δ s x) = gaussMult δ s x :=
  Complex.conj_ofReal _

/-- Multipliers add their parameters. -/
theorem gaussMult_mul (δ ε s t x : ℝ) :
    gaussMult δ s x * gaussMult ε t x = gaussMult (δ + ε) (s + t) x := by
  rw [gaussMult, gaussMult, gaussMult, ← Complex.ofReal_mul, ← Real.exp_add]; ring_nf

/-- The norm of the kernel. -/
theorem norm_gauss (δ t y : ℝ) (hδ : 0 < δ) :
    ‖gauss δ (t + y * Complex.I)‖ =
      (Real.sqrt (4 * Real.pi * δ))⁻¹ * Real.exp (y ^ 2 / (4 * δ)) *
        Real.exp (-(1 / (4 * δ)) * t ^ 2) := by
  rw [gauss, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp]
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 2
  simp [sq]
  field_simp
  ring

/-- The kernel is integrable on horizontal lines. -/
theorem integrable_gauss {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    Integrable fun t : ℝ => gauss δ (t + y * Complex.I) := by
  refine (((integrable_exp_neg_mul_sq (show 0 < 1 / (4 * δ) by positivity)).const_mul
    ((Real.sqrt (4 * Real.pi * δ))⁻¹ * Real.exp (y ^ 2 / (4 * δ))))).mono'
    (Continuous.aestronglyMeasurable (by unfold gauss; fun_prop))
    (Eventually.of_forall fun t => (norm_gauss δ t y hδ).le)

/-- The kernel is integrable on the real line. -/
theorem integrable_gauss_real {δ : ℝ} (hδ : 0 < δ) : Integrable fun t : ℝ => gauss δ t := by
  simpa using integrable_gauss hδ 0

/-- On the real line the kernel is real. -/
theorem gauss_ofReal (δ t : ℝ) :
    gauss δ t =
      (((Real.sqrt (4 * Real.pi * δ))⁻¹ * Real.exp (-(1 / (4 * δ)) * t ^ 2) : ℝ) : ℂ) := by
  rw [gauss]; push_cast; ring_nf

/-- The Fourier integral of the kernel. -/
theorem integral_gauss_phase {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ∫ t : ℝ, gauss δ t * phase t x = gaussMult δ 0 x := by
  have hb : (-(1 / (4 * δ) : ℝ) : ℂ).re < 0 := by
    simp only [Complex.neg_re, Complex.ofReal_re, Left.neg_neg_iff]; positivity
  have h := integral_cexp_quadratic hb (Complex.I * x) 0
  have e : (fun t : ℝ => gauss δ t * phase t x) = fun t : ℝ =>
      (((Real.sqrt (4 * Real.pi * δ))⁻¹ : ℝ) : ℂ) * Complex.exp
        ((-(1 / (4 * δ) : ℝ) : ℂ) * (t : ℂ) ^ 2 + Complex.I * x * t + 0) := by
    funext t
    rw [gauss, phase, mul_assoc, ← Complex.exp_add]
    ring_nf
  rw [e, integral_const_mul, h, gaussMult]
  have h1 : ((Real.pi : ℂ) / -(-((1 / (4 * δ) : ℝ) : ℂ))) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (4 * Real.pi * δ) : ℝ) : ℂ) := by
    rw [neg_neg, ← Complex.ofReal_div, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow (by positivity) (1 / 2 : ℝ)]
    congr 1
    · congr 1; field_simp
    · push_cast; rfl
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have h2 : (0 : ℂ) - (Complex.I * x) ^ 2 / (4 * (-((1 / (4 * δ) : ℝ) : ℂ))) =
      ((-δ * x ^ 2 + 0 * x : ℝ) : ℂ) := by
    push_cast
    rw [mul_pow, Complex.I_sq]
    field_simp
    ring
  have hs : Real.sqrt (4 * Real.pi * δ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hs, Complex.ofReal_one, one_mul,
    ← Complex.ofReal_exp]

/-- The total mass of the kernel is one. -/
theorem integral_gauss {δ : ℝ} (hδ : 0 < δ) : ∫ t : ℝ, gauss δ t = 1 := by
  have h := integral_gauss_phase hδ 0
  simpa [phase, gaussMult] using h

namespace IsGapOperator

variable {R : H →L[ℂ] H} (hR : IsGapOperator R)
include hR

/-- The conjugated operator moves continuously. -/
theorem continuous_flow_mul_flow (a : H →L[ℂ] H) (w : H) :
    Continuous fun t : ℝ => flow R t (a (flow R (-t) w)) := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun t =>
    ‖a‖ * ‖flow R (-t) w - flow R (-t₀) w‖ +
      ‖flow R t (a (flow R (-t₀) w)) - flow R t₀ (a (flow R (-t₀) w))‖) (fun t => ?_) ?_
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (flow R t (a (flow R (-t₀) w))) _).trans
      (add_le_add ?_ le_rfl)
    rw [← map_sub, hR.norm_flow, ← map_sub]
    exact a.le_opNorm _
  · have c1 : Continuous fun t => ‖a‖ * ‖flow R (-t) w - flow R (-t₀) w‖ :=
      continuous_const.mul (((hR.continuous_flow w).comp continuous_neg).sub continuous_const).norm
    have c2 : Continuous fun t =>
        ‖flow R t (a (flow R (-t₀) w)) - flow R t₀ (a (flow R (-t₀) w))‖ :=
      ((hR.continuous_flow _).sub continuous_const).norm
    simpa [Pi.add_def] using (c1.add c2).tendsto t₀

/-- A bound of the conjugated operator. -/
theorem norm_flow_mul_flow_le (a : H →L[ℂ] H) (t : ℝ) (v : H) :
    ‖flow R t (a (flow R (-t) v))‖ ≤ ‖a‖ * ‖v‖ := by
  rw [hR.norm_flow]
  refine (a.le_opNorm _).trans ?_
  rw [hR.norm_flow]

/-- The integrand of the smoothing is integrable. -/
theorem integrable_smooth {δ : ℝ} (hδ : 0 < δ) (s : ℝ) (a : H →L[ℂ] H) (v : H) :
    Integrable fun t : ℝ => gauss δ (t + s * Complex.I) • flow R t (a (flow R (-t) v)) :=
  ((integrable_gauss hδ s).norm.mul_const (‖a‖ * ‖v‖)).mono'
    ((by unfold gauss; fun_prop : Continuous fun t : ℝ => gauss δ (t + s * Complex.I)).smul
      (hR.continuous_flow_mul_flow a v)).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hR.norm_flow_mul_flow_le a t v) (norm_nonneg _))

end IsGapOperator

/-- The Gaussian average of `U t a U (-t)`, with the kernel shifted by `i s`. -/
noncomputable def smooth {R : H →L[ℂ] H} (hR : IsGapOperator R) {δ : ℝ} (hδ : 0 < δ) (s : ℝ)
    (a : H →L[ℂ] H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ t : ℝ, gauss δ (t + s * Complex.I) • flow R t (a (flow R (-t) v))
      map_add' := fun u v => by
        simp only [map_add, smul_add]
        exact integral_add (hR.integrable_smooth hδ s a u) (hR.integrable_smooth hδ s a v)
      map_smul' := fun c v => by
        simp only [map_smul, RingHom.id_apply, smul_comm _ c]
        exact integral_smul c _ }
    ((∫ t : ℝ, ‖gauss δ (t + s * Complex.I)‖) * ‖a‖) fun v => by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
        ((integrable_gauss hδ s).norm.mul_const (‖a‖ * ‖v‖))
        (Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
      · simp only [norm_smul]
        exact mul_le_mul_of_nonneg_left (hR.norm_flow_mul_flow_le a t v) (norm_nonneg _)
      · rw [integral_mul_const, mul_assoc]

namespace IsGapOperator

variable {R : H →L[ℂ] H} (hR : IsGapOperator R)
include hR

/-- The value of the smoothed operator. -/
theorem smooth_apply {δ : ℝ} (hδ : 0 < δ) (s : ℝ) (a : H →L[ℂ] H) (v : H) :
    smooth hR hδ s a v =
      ∫ t : ℝ, gauss δ (t + s * Complex.I) • flow R t (a (flow R (-t) v)) := rfl

/-- Inner products with the smoothed operator. -/
theorem inner_smooth {δ : ℝ} (hδ : 0 < δ) (s : ℝ) (a : H →L[ℂ] H) (u v : H) :
    ⟪u, smooth hR hδ s a v⟫_ℂ =
      ∫ t : ℝ, gauss δ (t + s * Complex.I) * ⟪u, flow R t (a (flow R (-t) v))⟫_ℂ := by
  rw [hR.smooth_apply, ← innerSL_apply_apply ℂ,
    ← ContinuousLinearMap.integral_comp_comm _ (hR.integrable_smooth hδ s a v)]
  simp only [innerSL_apply_apply, inner_smul_right]

/-- The smoothed operator stays in an algebra invariant under the group. -/
theorem smooth_mem {δ : ℝ} (hδ : 0 < δ) (s : ℝ) {a : H →L[ℂ] H} (M : VonNeumannAlgebra H)
    (h : ∀ t, flow R t * a * flow R (-t) ∈ M) : smooth hR hδ s a ∈ M := by
  rw [← VonNeumannAlgebra.commutant_commutant M, VonNeumannAlgebra.mem_commutant_iff]
  intro c hc
  ext v
  simp only [mul_apply_eq_comp, hR.smooth_apply]
  rw [← ContinuousLinearMap.integral_comp_comm c (hR.integrable_smooth hδ s a v)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have e := congrArg (fun T : H →L[ℂ] H => T v)
    (VonNeumannAlgebra.mem_commutant_iff.1 hc _ (h t))
  simp only [mul_apply_eq_comp] at e
  simp only [map_smul, e]

/-- The Gaussian average of the group is a function of `L`. -/
theorem integral_gauss_flow {δ : ℝ} (hδ : 0 < δ) (v : H) :
    ∫ t : ℝ, gauss δ t • flow R t v = logCalc R (gaussMult δ 0) v := by
  have hint : ∀ w, Integrable fun t : ℝ => gauss δ t • flow R t w := fun w =>
    ((integrable_gauss_real hδ).norm.mul_const ‖w‖).mono'
      ((by unfold gauss; fun_prop : Continuous fun t : ℝ => gauss δ t).smul
        (hR.continuous_flow w)).aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [norm_smul, hR.norm_flow])
  have hband : ∀ n w, ∫ t : ℝ, gauss δ t • flow R t (fc R (fun r => (cutoff n r : ℂ)) w) =
      logCalc R (gaussMult δ 0) (fc R (fun r => (cutoff n r : ℂ)) w) := by
    intro n w
    have := hR.isStarNormal
    set f : ℝ → ℂ → ℂ := fun t z =>
      gauss δ t * ((cutoff n z.re : ℂ) * phase t (logitCut n z.re)) with hf
    have hphase : Continuous fun p : ℝ × ℂ => phase p.1 (logitCut n p.2.re) := by
      unfold phase; fun_prop
    have hcfc : cfc (fun z => ∫ t : ℝ, f t z) R = ∫ t : ℝ, cfc (f t) R := by
      refine cfc_integral f (fun t => ‖gauss δ t‖) R ?_ (Eventually.of_forall fun t z _ => ?_)
        (integrable_gauss_real hδ).norm.hasFiniteIntegral
      · exact (Continuous.mul (by unfold gauss; fun_prop)
          (Continuous.mul (by fun_prop) hphase)).continuousOn
      · rw [hf, norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (cutoff_nonneg _ _)]
        exact mul_le_of_le_one_right (norm_nonneg _) (cutoff_le_one _ _)
    have hev : ∀ t : ℝ, cfc (f t) R w = gauss δ t • flow R t (fc R (fun r => (cutoff n r : ℂ)) w) := by
      intro t
      have e : cfc (f t) R = gauss δ t • band R n (phase t) := by
        rw [band, ← hR.fc_smul]
        · rfl
        · exact (Continuous.mul (by fun_prop)
            ((isBoundedFun_phase t).1.comp (continuous_logitCut n))).continuousOn
      rw [e, smul_apply, flow, hR.logCalc_cutoff (isBoundedFun_phase t)]
    have hint' : Integrable fun t : ℝ => cfc (f t) R := by
      refine integrable_cfc f (fun t => ‖gauss δ t‖) R ?_ (Eventually.of_forall fun t z _ => ?_)
        (integrable_gauss_real hδ).norm.hasFiniteIntegral
      · exact (Continuous.mul (by unfold gauss; fun_prop)
          (Continuous.mul (by fun_prop) hphase)).continuousOn
      · rw [hf, norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (cutoff_nonneg _ _)]
        exact mul_le_of_le_one_right (norm_nonneg _) (cutoff_le_one _ _)
    have h1 := congrArg (fun T : H →L[ℂ] H => T w) hcfc
    simp only [ContinuousLinearMap.integral_apply hint', hev] at h1
    rw [← h1, hR.logCalc_cutoff (isBoundedFun_gaussMult hδ 0), band, fc]
    refine congrArg (fun T : H →L[ℂ] H => T w) (cfc_congr fun z _ => ?_)
    simp only [hf, ← integral_gauss_phase hδ, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun t => by ring)
  refine tendsto_nhds_unique ?_ (((logCalc R (gaussMult δ 0)).continuous.tendsto v).comp
    (hR.tendsto_cutoff v))
  simp only [Function.comp_def, ← hband]
  refine tendsto_integral_of_dominated_convergence (fun t => ‖gauss δ t‖ * ‖v‖)
    (fun n => (hint _).aestronglyMeasurable) ((integrable_gauss_real hδ).norm.mul_const _)
    (fun n => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
  · rw [norm_smul, hR.norm_flow]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa using (fc R fun r => (cutoff n r : ℂ)).le_of_opNorm_le (hR.norm_fc_cutoff_le n) v
  · exact (((flow R t).continuous.tendsto v).comp (hR.tendsto_cutoff v)).const_smul _

/-- Gaussian functions of `L` tend to the identity. -/
theorem tendsto_gaussMult (v : H) :
    Tendsto (fun k : ℕ => logCalc R (gaussMult (1 / ((k : ℝ) + 1)) 0) v) atTop (𝓝 v) := by
  have hpos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hle : ∀ k : ℕ, ∀ w, ‖logCalc R (gaussMult (1 / ((k : ℝ) + 1)) 0) w‖ ≤ ‖w‖ := fun k w => by
    refine (hR.norm_logCalc_apply_le (isBoundedFun_gaussMult (hpos k) 0).1
      (norm_gaussMult_le (hpos k) 0) w).trans (le_of_eq ?_)
    simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ :=
    ((hR.tendsto_cutoff v).eventually (Metric.ball_mem_nhds v (show 0 < ε / 3 by linarith))).exists
  rw [dist_eq_norm] at hn
  set c := fc R (fun r => (cutoff n r : ℂ)) v
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := logitCut n) (s := Set.Icc (0 : ℝ) 2) (continuous_logitCut n).continuousOn
  have hlim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) * (B ^ 2 + 1) * ‖v‖) atTop (𝓝 0) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (B ^ 2 + 1)).mul_const
      ‖v‖
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 3) (by linarith)
  refine ⟨N, fun k hk => ?_⟩
  set d := 1 / ((k : ℝ) + 1)
  set G := logCalc R (gaussMult d 0)
  have hg : ContinuousOn (fun r => gaussMult d 0 (logitCut n r)) (Set.Icc 0 2) :=
    ((isBoundedFun_gaussMult (hpos k) 0).1.comp (continuous_logitCut n)).continuousOn
  have hc : ‖G c - c‖ < ε / 3 := by
    have e : G c - c =
        fc R (fun r => (cutoff n r : ℂ) * (gaussMult d 0 (logitCut n r) - 1)) v := by
      have e1 : fc R (fun r => (cutoff n r : ℂ) * (gaussMult d 0 (logitCut n r) - 1)) =
          fc R (fun r => (cutoff n r : ℂ) * gaussMult d 0 (logitCut n r) - (cutoff n r : ℂ)) :=
        hR.fc_congr fun r _ => by ring
      rw [e1, hR.fc_sub (f := fun r => (cutoff n r : ℂ) * gaussMult d 0 (logitCut n r))
        (g := fun r => (cutoff n r : ℂ)) ((Continuous.continuousOn (by fun_prop :
          Continuous fun r => (cutoff n r : ℂ))).mul hg) (by fun_prop), sub_apply]
      congr 1
      exact hR.logCalc_cutoff (isBoundedFun_gaussMult (hpos k) 0) n v
    rw [e]
    refine lt_of_le_of_lt ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hR.norm_fc_le (c := d * (B ^ 2 + 1)) (by positivity)
        fun r hr => ?_) (norm_nonneg v))) ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoff_nonneg _ _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one _ _)).trans ?_
      rw [gaussMult, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, zero_mul, add_zero]
      have hx : (logitCut n r) ^ 2 ≤ B ^ 2 + 1 := by
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (hB r hr) 2
        rw [Real.norm_eq_abs, sq_abs] at h2
        linarith
      have he := Real.add_one_le_exp (-d * logitCut n r ^ 2)
      have he1 : Real.exp (-d * logitCut n r ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [(hpos k).le, sq_nonneg (logitCut n r)])
      have hd := mul_le_mul_of_nonneg_left hx (hpos k).le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 he1)]
      linarith
    · have := hN k hk
      rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans_lt this
  rw [dist_eq_norm]
  calc ‖G v - v‖ = ‖G (v - c) + (G c - c) + (c - v)‖ := by rw [map_sub]; abel_nf
    _ ≤ ‖G (v - c)‖ + ‖G c - c‖ + ‖c - v‖ := norm_add₃_le
    _ < ε := by
      have := (hle k (v - c))
      rw [norm_sub_rev v c] at this
      linarith

/-- **Intertwining.** The shifted average intertwines `exp (s L)` with the unshifted one. -/
theorem inner_smooth_intertwine {δ η η' : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη' : 0 < η') {s : ℝ}
    (hs : 0 ≤ s) (a : H →L[ℂ] H) (u v : H) :
    ⟪logCalc R (gaussMult η 0) u, smooth hR hδ s a (logCalc R (gaussMult η' s) v)⟫_ℂ =
      ⟪logCalc R (gaussMult η s) u, smooth hR hδ 0 a (logCalc R (gaussMult η' 0) v)⟫_ℂ := by
  set C : ℕ → H →L[ℂ] H := fun n => fc R fun r => (cutoff n r : ℂ) with hC
  have hband : ∀ n p q, ⟪C n p, smooth hR hδ s a (bandExp R n (s : ℂ) (C n q))⟫_ℂ =
      ⟪bandExp R n (s : ℂ) (C n p), smooth hR hδ 0 a (C n q)⟫_ℂ := by
    intro n p q
    set F : ℂ → ℂ := fun z => ⟪C n p, bandExp R n (Complex.I * z)
      (a (bandExp R n (-(Complex.I * z)) (bandExp R n (s : ℂ) (C n q))))⟫_ℂ with hF
    have hFd : Differentiable ℂ F := by
      intro z
      have hB := IsGapOperator.differentiable_bandExp (R := R) n
      refine DifferentiableAt.comp z (innerSL ℂ (C n p)).differentiableAt ?_
      exact ((hB _).comp z (by fun_prop)).clm_apply
        (a.differentiableAt.comp z (((hB _).comp z (by fun_prop)).clm_apply
          (differentiableAt_const _)))
    obtain ⟨B, hB0, hB⟩ := hR.exists_norm_bandExp_le n
    set K := Real.exp (s * B) * (‖a‖ * (Real.exp (s * B) * ‖bandExp R n (s : ℂ) (C n q)‖))
    have hFb : ∀ z : ℂ, |z.im| ≤ s → ‖F z‖ ≤ ‖C n p‖ * K := by
      intro z hz
      have hle : ∀ w : ℂ, |w.re| ≤ s → ∀ y, ‖bandExp R n w y‖ ≤ Real.exp (s * B) * ‖y‖ :=
        fun w hw y => ((bandExp R n w).le_of_opNorm_le ((hB w).trans (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_right hw hB0))) y)
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (hle _ (by simpa using hz) _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      exact (a.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hle _ (by simpa using hz) _)
        (norm_nonneg _))
    set K' := (Real.sqrt (4 * Real.pi * δ))⁻¹ * Real.exp (s ^ 2 / (4 * δ)) * (‖C n p‖ * K)
    have hdec : Tendsto (fun x : ℝ => Real.exp (-(1 / (4 * δ)) * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity)))
    have hmove := integral_line_eq (f := fun z => gauss δ z * F (z - s * Complex.I)) (a := 0)
      (b := s) hs ∅ Set.countable_empty
      (Continuous.continuousOn (Continuous.mul (by unfold gauss; fun_prop)
        (hFd.continuous.comp (by fun_prop))))
      (fun z _ _ => DifferentiableAt.mul (by unfold gauss; fun_prop)
        ((hFd _).comp z (by fun_prop)))
      (g := fun t => K' * Real.exp (-(1 / (4 * δ)) * t ^ 2))
      ((integrable_exp_neg_mul_sq (by positivity)).const_mul _)
      (by simpa using (hdec.comp (tendsto_pow_atTop two_ne_zero)).const_mul K')
      (by simpa using (hdec.comp (f := fun t : ℝ => t ^ 2) (g := fun x : ℝ =>
        Real.exp (-(1 / (4 * δ)) * x)) (by
          simpa [Function.comp_def] using
            (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_neg_atBot_atTop)).const_mul K')
      fun t y hy => by
        rw [norm_mul, norm_gauss δ t y hδ]
        have h1 : Real.exp (y ^ 2 / (4 * δ)) ≤ Real.exp (s ^ 2 / (4 * δ)) := by
          refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
          nlinarith [hy.1, hy.2]
        have h2 : ‖F ((t : ℂ) + y * Complex.I - s * Complex.I)‖ ≤ ‖C n p‖ * K :=
          hFb _ (by
            simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
            rw [abs_le]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        calc (Real.sqrt (4 * Real.pi * δ))⁻¹ * Real.exp (y ^ 2 / (4 * δ)) *
              Real.exp (-(1 / (4 * δ)) * t ^ 2) * ‖F ((t : ℂ) + y * Complex.I - s * Complex.I)‖
            ≤ (Real.sqrt (4 * Real.pi * δ))⁻¹ * Real.exp (s ^ 2 / (4 * δ)) *
              Real.exp (-(1 / (4 * δ)) * t ^ 2) * (‖C n p‖ * K) := by gcongr
          _ = _ := by ring
    rw [hR.inner_smooth, hR.inner_smooth]
    have hE : ∀ (z : ℂ) (w : H), bandExp R n z (C n w) = C n (bandExp R n z w) :=
      fun z w => hR.bandExp_fc n z _ w
    have hflow : ∀ (t : ℝ) (w : H), flow R t (C n w) = bandExp R n (Complex.I * t) (C n w) :=
      fun t w => hR.flow_cutoff t n w
    have hleft : ∀ (t : ℝ) (w X : H), ⟪C n w, flow R t X⟫_ℂ =
        ⟪C n w, bandExp R n (Complex.I * t) X⟫_ℂ := fun t w X => by
      rw [hR.inner_flow_right, hflow, hR.inner_bandExp_right]
      simp
    calc ∫ t : ℝ, gauss δ (t + s * Complex.I) *
          ⟪C n p, flow R t (a (flow R (-t) (bandExp R n (s : ℂ) (C n q))))⟫_ℂ
        = ∫ t : ℝ, gauss δ (t + s * Complex.I) * F ((t + s * Complex.I) - s * Complex.I) := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          simp only [add_sub_cancel_right, hF]
          rw [hleft, hE (s : ℂ) q, hflow, Complex.ofReal_neg, mul_neg]
      _ = ∫ t : ℝ, gauss δ (t + (0 : ℝ) * Complex.I) *
            F ((t + (0 : ℝ) * Complex.I) - s * Complex.I) := hmove.symm
      _ = _ := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          simp only [Complex.ofReal_zero, zero_mul, add_zero, hF]
          congr 1
          have e1 : Complex.I * ((t : ℂ) - s * Complex.I) = (s : ℂ) + Complex.I * t := by
            linear_combination (-(s : ℂ)) * Complex.I_mul_I
          have e2 : -((s : ℂ) + Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) + -(s : ℂ) := by
            push_cast; ring
          have e3 : star (s : ℂ) = (s : ℂ) := by simp
          rw [e1, e2, hR.bandExp_add n (s : ℂ) (Complex.I * t),
            hR.bandExp_add n (Complex.I * ((-t : ℝ) : ℂ)) (-(s : ℂ)),
            ← hR.bandExp_add n (-(s : ℂ)) (s : ℂ), neg_add_cancel,
            show bandExp R n 0 = 1 by simp [bandExp], one_apply_eq_self, hR.inner_bandExp_right, e3,
            ← hflow (-t) q, hE (s : ℂ) p, hleft]
  have hm : ∀ n (ν r : ℝ), 0 < ν → ∀ w, C n (logCalc R (gaussMult ν r) w) =
      fc R (fun x => (cutoff n x : ℂ) * gaussMult ν r (logitCut n x)) w := fun n ν r hν w => by
    rw [← hR.logCalc_fc_comm (isBoundedFun_gaussMult hν r),
      hR.logCalc_cutoff (isBoundedFun_gaussMult hν r), band]
  have hexp : ∀ n (ν : ℝ), 0 < ν → ∀ w, bandExp R n (s : ℂ) (C n (logCalc R (gaussMult ν 0) w)) =
      C n (logCalc R (gaussMult ν s) w) := fun n ν hν w => by
    rw [hm n ν 0 hν, hm n ν s hν, hR.bandExp_eq, ← hR.fc_mul_apply
      (g := fun x => (cutoff n x : ℂ) * gaussMult ν 0 (logitCut n x)) (by fun_prop)
      ((Continuous.mul (by fun_prop) ((isBoundedFun_gaussMult hν 0).1.comp
        (continuous_logitCut n))).continuousOn)]
    refine congrArg (fun A : H →L[ℂ] H => A w) (hR.fc_congr fun x _ => ?_)
    show _ * ((cutoff n x : ℂ) * gaussMult ν 0 _) = _ * gaussMult ν s _
    rw [gaussMult, gaussMult, zero_mul, add_zero, Real.exp_add, Complex.ofReal_mul,
      Complex.ofReal_exp (s * _)]
    push_cast
    ring
  have l1 : Tendsto (fun n => ⟪C n (logCalc R (gaussMult η 0) u),
      smooth hR hδ s a (C n (logCalc R (gaussMult η' s) v))⟫_ℂ) atTop
      (𝓝 ⟪logCalc R (gaussMult η 0) u, smooth hR hδ s a (logCalc R (gaussMult η' s) v)⟫_ℂ) :=
    (hR.tendsto_cutoff _).inner
      (((smooth hR hδ s a).continuous.tendsto _).comp (hR.tendsto_cutoff _))
  have l2 : Tendsto (fun n => ⟪C n (logCalc R (gaussMult η s) u),
      smooth hR hδ 0 a (C n (logCalc R (gaussMult η' 0) v))⟫_ℂ) atTop
      (𝓝 ⟪logCalc R (gaussMult η s) u, smooth hR hδ 0 a (logCalc R (gaussMult η' 0) v)⟫_ℂ) :=
    (hR.tendsto_cutoff _).inner
      (((smooth hR hδ 0 a).continuous.tendsto _).comp (hR.tendsto_cutoff _))
  refine tendsto_nhds_unique (l1.congr fun n => ?_) l2
  rw [← hexp n η' hη', ← hexp n η hη, hband]

/-- Smoothing with small variance converges to the operator. -/
theorem tendsto_smooth (a : H →L[ℂ] H) (v : H) :
    Tendsto (fun k : ℕ => smooth hR (δ := 1 / ((k : ℝ) + 1)) (by positivity) 0 a v) atTop
      (𝓝 (a v)) := by
  set Φ : ℝ → H := fun t => flow R t (a (flow R (-t) v))
  have hΦc : Continuous Φ := hR.continuous_flow_mul_flow a v
  have hΦ0 : Φ 0 = a v := by simp [Φ, hR.flow_zero]
  have he : ∀ k : ℕ, smooth hR (δ := 1 / ((k : ℝ) + 1)) (by positivity) 0 a v =
      ∫ u : ℝ, gauss 1 u • Φ (Real.sqrt (1 / ((k : ℝ) + 1)) * u) := by
    intro k
    set δ := 1 / ((k : ℝ) + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    set r := Real.sqrt δ
    have hr : 0 < r := Real.sqrt_pos.2 hδ0
    have h := Measure.integral_comp_mul_left (fun t : ℝ => gauss δ t • Φ t) r
    rw [abs_of_pos (inv_pos.2 hr)] at h
    rw [hR.smooth_apply]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    have h' : ∫ t : ℝ, gauss δ t • Φ t = r • ∫ u : ℝ, gauss δ ((r * u : ℝ) : ℂ) • Φ (r * u) := by
      rw [h, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [h', ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show r • gauss δ ((r * u : ℝ) : ℂ) • Φ (r * u) = gauss 1 (u : ℂ) • Φ (r * u)
    rw [← Complex.coe_smul, smul_smul, gauss_ofReal, gauss_ofReal, ← Complex.ofReal_mul]
    congr 2
    have hrr : r * r = δ := Real.mul_self_sqrt hδ0.le
    have hsq : Real.sqrt (4 * Real.pi * δ) = Real.sqrt (4 * Real.pi) * r :=
      Real.sqrt_mul (by positivity) _
    rw [hsq, mul_one, ← mul_assoc]
    congr 1
    · field_simp
    · congr 1
      field_simp
      linear_combination (-(u ^ 2)) * hrr
  simp only [he]
  have hlim : Tendsto (fun k : ℕ => ∫ u : ℝ, gauss 1 u • Φ (Real.sqrt (1 / ((k : ℝ) + 1)) * u))
      atTop (𝓝 (∫ u : ℝ, gauss 1 (u : ℂ) • Φ 0)) := by
    refine tendsto_integral_of_dominated_convergence (fun u => ‖gauss 1 (u : ℂ)‖ * (‖a‖ * ‖v‖))
      (fun k => ((by unfold gauss; fun_prop : Continuous fun u : ℝ => gauss 1 (u : ℂ)).smul
        (hΦc.comp (by fun_prop))).aestronglyMeasurable)
      ((integrable_gauss_real one_pos).norm.mul_const _)
      (fun k => Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hR.norm_flow_mul_flow_le a _ v) (norm_nonneg _)
    · refine Tendsto.const_smul ((hΦc.tendsto 0).comp ?_) _
      simpa using ((Real.continuous_sqrt.tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat).mul_const u
  rwa [integral_smul_const, integral_gauss one_pos, one_smul, hΦ0] at hlim

/-- The unshifted smoothing does not increase the norm. -/
theorem norm_smooth_zero_le {δ : ℝ} (hδ : 0 < δ) (a : H →L[ℂ] H) :
    ‖smooth hR hδ 0 a‖ ≤ ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [hR.smooth_apply]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun t => norm_nonneg _)
    (((integrable_gauss hδ 0).norm).mul_const (‖a‖ * ‖v‖)) (Eventually.of_forall fun t => ?_)).trans
      (le_of_eq ?_))
  · simp only [norm_smul]
    exact mul_le_mul_of_nonneg_left (hR.norm_flow_mul_flow_le a t v) (norm_nonneg _)
  · rw [integral_mul_const]
    have e : ∀ t : ℝ, ((‖gauss δ (t + (0 : ℝ) * Complex.I)‖ : ℝ) : ℂ) = gauss δ t := fun t => by
      rw [norm_gauss δ t 0 hδ, gauss_ofReal]; simp
    have h1 : ((∫ t : ℝ, ‖gauss δ (t + (0 : ℝ) * Complex.I)‖ : ℝ) : ℂ) = 1 := by
      rw [← integral_complex_ofReal]; simp only [e]; exact integral_gauss hδ
    rw [Complex.ofReal_eq_one.1 h1, one_mul]

/-- The unshifted smoothing of a self-adjoint operator is self-adjoint. -/
theorem isSelfAdjoint_smooth {δ : ℝ} (hδ : 0 < δ) {a : H →L[ℂ] H} (ha : IsSelfAdjoint a) :
    IsSelfAdjoint (smooth hR hδ 0 a) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  show ⟪smooth hR hδ 0 a u, v⟫_ℂ = ⟪u, smooth hR hδ 0 a v⟫_ℂ
  rw [← inner_conj_symm, hR.inner_smooth, hR.inner_smooth, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [Complex.ofReal_zero, zero_mul, add_zero, map_mul, gauss_ofReal, Complex.conj_ofReal]
  congr 1
  rw [inner_conj_symm, hR.inner_flow_right (t := t) (u := u)]
  conv_rhs => rw [← ha.star_eq, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  rw [← inner_conj_symm, hR.inner_flow_right, inner_conj_symm]

end IsGapOperator

end TomitaTakesaki
