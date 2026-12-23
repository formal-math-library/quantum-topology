import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The integral through the saddle

`N` times the integral of the interpolated summand of `5₂` over the rectangle at the height of the
saddle, divided by `exp (N V)` with `V` the saddle value, tends to a non-zero Gaussian integral.

## Main results

* `Canon.FiveTwo.exists_tendsto_rectangleIntegral`
-/

noncomputable section

open Complex Set MeasureTheory Filter Topology Asymptotics

namespace Canon.FiveTwo

open QuantumDilog

/-- The second order expansion of the dilogarithm. -/
theorem isLittleO_dilog_taylor {w : ℂ} (hw : w ∈ strip) :
    (fun z => dilog (w + z) - dilog w + logTerm w * z + logTermDeriv w * z ^ 2 / 2) =o[𝓝 0]
      fun z => z ^ 2 := by
  rw [isLittleO_iff]
  intro c hc
  have hd : (fun z => logTerm (w + z) - logTerm w - z * logTermDeriv w) =o[𝓝 0] fun z => z := by
    have := hasDerivAt_iff_isLittleO_nhds_zero.1 (hasDerivAt_logTerm hw.1 hw.2)
    simpa using this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((isLittleO_iff.1 hd hc).and ((continuous_const.add continuous_id).tendsto' (0 : ℂ) w
      (by simp : w + (0 : ℂ) = w) |>.eventually (isOpen_strip.mem_nhds hw)))
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  set φ := fun z => dilog (w + z) - dilog w + logTerm w * z + logTermDeriv w * z ^ 2 / 2 with hφ
  have hder : ∀ v ∈ Metric.closedBall (0 : ℂ) ‖z‖, HasDerivWithinAt φ
      (-(logTerm (w + v) - logTerm w - v * logTermDeriv w)) (Metric.closedBall 0 ‖z‖) v := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have hmem : w + v ∈ strip := (hball (by rw [dist_zero_right]; linarith)).2
    refine HasDerivAt.hasDerivWithinAt ?_
    refine (((((hasDerivAt_dilog hmem.1 hmem.2).comp_const_add w v).sub_const (dilog w)).add
      ((hasDerivAt_id v).const_mul (logTerm w))).add
        ((((hasDerivAt_id v).pow 2).const_mul (logTermDeriv w)).div_const 2)).congr_deriv ?_
    simp
    ring
  have hb : ∀ v ∈ Metric.closedBall (0 : ℂ) ‖z‖,
      ‖-(logTerm (w + v) - logTerm w - v * logTermDeriv w)‖ ≤ c * ‖z‖ := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    rw [norm_neg]
    exact ((hball (by rw [dist_zero_right]; linarith)).1).trans
      (mul_le_mul_of_nonneg_left hv hc.le)
  have := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb
    (Metric.mem_closedBall_self (norm_nonneg z)) (x := 0) (y := z)
    (by simp [Metric.mem_closedBall])
  simpa [hφ, sq, mul_assoc] using this

/-- The expansion of the dilogarithm at the scale `1 / √N`. -/
theorem tendsto_dilog_taylor {w : ℂ} (hw : w ∈ strip) (a : ℂ) :
    Tendsto (fun N : ℕ => (N : ℂ) * (dilog (w + a * ((Real.sqrt N)⁻¹ : ℝ)) - dilog w +
      logTerm w * (a * ((Real.sqrt N)⁻¹ : ℝ)))) atTop (𝓝 (-(logTermDeriv w * a ^ 2 / 2))) := by
  set z : ℕ → ℂ := fun N => a * ((Real.sqrt N)⁻¹ : ℝ) with hz
  have h0 : Tendsto (fun N : ℕ => (Real.sqrt N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hz0 : Tendsto z atTop (𝓝 0) := by
    simpa [hz] using ((continuous_ofReal.tendsto 0).comp h0).const_mul a
  have hsq : ∀ᶠ N : ℕ in atTop, (N : ℂ) * z N ^ 2 = a ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hs : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
    have hN' : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hN)).ne'
    rw [hz, mul_pow, ← ofReal_pow, inv_pow, hs]
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    push_cast
    field_simp
  have ho := ((isLittleO_dilog_taylor hw).comp_tendsto hz0)
  have key : Tendsto (fun N : ℕ => (N : ℂ) * (dilog (w + z N) - dilog w + logTerm w * z N +
      logTermDeriv w * z N ^ 2 / 2)) atTop (𝓝 0) := by
    have h1 := (isBigO_refl (fun N : ℕ => (N : ℂ)) atTop).mul_isLittleO ho
    rw [← isLittleO_one_iff ℂ]
    refine h1.trans_isBigO ?_
    refine IsBigO.of_bound (‖a‖ ^ 2) ?_
    filter_upwards [hsq] with N hN
    simp only [Function.comp_apply]
    rw [hN]
    simp
  have := key.sub ((tendsto_const_nhds (x := logTermDeriv w * a ^ 2 / 2) (f := atTop (α := ℕ))))
  rw [zero_sub] at this
  refine this.congr' ?_
  filter_upwards [hsq] with N hN
  linear_combination (logTermDeriv w / 2) * hN

/-- The quadratic form of the potential at a point. -/
def hessianForm (t₀ u₀ : ℂ) (s : ℝ × ℝ) : ℂ :=
  logTermDeriv (1 - t₀) / 2 * (s.1 : ℂ) ^ 2 + -2 * Real.pi * I * s.1 * s.2 +
    logTermDeriv u₀ * (s.2 : ℂ) ^ 2

variable {t₀ u₀ : ℂ}

theorem IsSaddle.mem_strip (hs : IsSaddle t₀ u₀) : t₀ ∈ strip ∧ u₀ ∈ strip :=
  ⟨⟨by linarith [hs.re_fst.1], by linarith [hs.re_fst.2]⟩,
    ⟨by linarith [hs.re_snd.1], by linarith [hs.re_snd.2]⟩⟩

/-- The expansion of the potential at the saddle. -/
theorem tendsto_potential_taylor (hs : IsSaddle t₀ u₀) (s : ℝ × ℝ) :
    Tendsto (fun N : ℕ => (N : ℂ) * (potential (t₀ + s.1 * ((Real.sqrt N)⁻¹ : ℝ))
      (u₀ + s.2 * ((Real.sqrt N)⁻¹ : ℝ)) - potential t₀ u₀)) atTop
        (𝓝 (hessianForm t₀ u₀ s)) := by
  have hf := hs.fst
  have hg := hs.snd
  rw [potentialFst] at hf
  rw [potentialSnd] at hg
  have h1 := tendsto_dilog_taylor (one_sub_mem_strip hs.mem_strip.1) (-(s.1 : ℂ))
  have h2 := tendsto_dilog_taylor hs.mem_strip.2 (s.2 : ℂ)
  have h3 : Tendsto (fun N : ℕ => -2 * Real.pi * I * ((N : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ) ^ 2) *
      s.1 * s.2) atTop (𝓝 (-2 * Real.pi * I * s.1 * s.2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [← ofReal_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    push_cast
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), mul_one]
  have := ((h2.const_mul (-2 : ℂ)).sub h1).add h3
  convert this using 1
  · funext N
    set r : ℂ := (((Real.sqrt N)⁻¹ : ℝ) : ℂ)
    rw [show (1 : ℂ) - t₀ + -(s.1 : ℂ) * r = 1 - (t₀ + s.1 * r) by ring]
    simp only [potential]
    linear_combination (N : ℂ) * r * s.1 * hf + (N : ℂ) * r * s.2 * hg
  · rw [hessianForm]
    ring_nf

/-- The real parts of the second derivatives at the saddle are negative. -/
theorem re_logTermDeriv_neg (hs : IsSaddle t₀ u₀) :
    (logTermDeriv (1 - t₀)).re ≤ -(1 / 5) ∧ (logTermDeriv u₀).re ≤ -(1 / 5) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hs.mem_strip
  have h1 := one_div_five_le_curvature (x := t₀.re) (y := t₀.im) (by linarith [hs.re_fst.1])
    (by linarith [hs.re_fst.2]) (by rw [abs_of_nonneg hs.im_fst.1]; exact hs.im_fst.2)
  have h2 := one_div_five_le_curvature (x := 1 - u₀.re) (y := u₀.im) (by linarith [hs.re_snd.2])
    (by linarith [hs.re_snd.1]) (by rw [abs_of_nonneg hs.im_snd.1]; exact hs.im_snd.2)
  have e1 := re_logTermDeriv (t := 1 - t₀) (by simp; linarith) (by simp; linarith)
  have e2 := re_logTermDeriv b1 b2
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, curvature_one_sub, curvature_neg] at e1
  rw [curvature_one_sub] at h2
  exact ⟨by linarith, by linarith⟩

/-- The Gaussian integral at the saddle does not vanish. -/
theorem integral_exp_hessianForm_ne_zero (hs : IsSaddle t₀ u₀) (k : ℂ) :
    ∫ s : ℝ × ℝ, exp (hessianForm t₀ u₀ s + k) ≠ 0 := by
  obtain ⟨hA, hD⟩ := re_logTermDeriv_neg hs
  set A := logTermDeriv (1 - t₀)
  set D := logTermDeriv u₀
  have hint : Integrable (fun s : ℝ × ℝ => exp (hessianForm t₀ u₀ s + k))
      (volume.prod volume) := by
    refine ((((integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 10 by norm_num)).mul_prod
      (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 5 by norm_num)))).const_mul
        (Real.exp k.re)).mono' (Continuous.aestronglyMeasurable (by unfold hessianForm; fun_prop))
      (Eventually.of_forall fun s => ?_)
    rw [norm_exp, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    simp [hessianForm, ← ofReal_pow]
    nlinarith [mul_le_mul_of_nonneg_right hA (sq_nonneg s.1),
      mul_le_mul_of_nonneg_right hD (sq_nonneg s.2)]
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  have inner : ∀ x : ℝ, ∫ y : ℝ, exp (hessianForm t₀ u₀ (x, y) + k) =
      (Real.pi / -D) ^ (1 / 2 : ℂ) *
        exp ((A / 2 + Real.pi ^ 2 / D) * (x : ℂ) ^ 2 + 0 * x + k) := by
    intro x
    have hD0 : D ≠ 0 := fun h => by simp [h] at hD; linarith
    have := integral_cexp_quadratic (b := D) (by linarith) (-2 * Real.pi * I * x)
      (A / 2 * (x : ℂ) ^ 2 + k)
    convert this using 1
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hessianForm]
      congr 1
      ring
    · congr 2
      field_simp
      linear_combination (8 * (Real.pi : ℂ) ^ 2 * (x : ℂ) ^ 2) * I_mul_I
  rw [integral_congr_ae (Eventually.of_forall inner), integral_const_mul]
  have hneg : (A / 2 + (Real.pi : ℂ) ^ 2 / D).re < 0 := by
    have h2 : ((Real.pi : ℂ) ^ 2 / D).re ≤ 0 := by
      rw [← ofReal_pow, div_re, ofReal_im, zero_mul, zero_div, add_zero, ofReal_re]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)) (normSq_nonneg _)
    simp only [add_re, div_ofNat_re]
    linarith
  rw [integral_cexp_quadratic hneg 0 k]
  have hpow : ∀ z : ℂ, z.re < 0 → ((Real.pi : ℂ) / -z) ^ (1 / 2 : ℂ) ≠ 0 := fun z hz => by
    rw [Ne, cpow_eq_zero_iff]
    push Not
    intro h
    rcases div_eq_zero_iff.1 h with h | h
    · exact absurd (ofReal_eq_zero.1 h) Real.pi_ne_zero
    · rw [neg_eq_zero] at h
      simp [h] at hz
  exact mul_ne_zero (hpow D (by linarith)) (mul_ne_zero (hpow _ hneg) (exp_ne_zero _))

/-- The integrand at the scale `1 / √N` around the saddle. -/
def rescaledIntegrand (t₀ u₀ : ℂ) (N : ℕ) (s : ℝ × ℝ) : ℂ :=
  (Ioc (((leftEnd N : ℝ) / N - t₀.re) * Real.sqrt N) (((rightEnd N : ℝ) / N - t₀.re) * Real.sqrt N)
      ×ˢ
      Ioc ((1 - (rightEnd N : ℝ) / N - u₀.re) * Real.sqrt N)
        ((1 - (leftEnd N : ℝ) / N - u₀.re) * Real.sqrt N)).indicator
    (fun s => exp (levelExponent N (t₀ + s.1 * ((Real.sqrt N)⁻¹ : ℝ))
      (u₀ + s.2 * ((Real.sqrt N)⁻¹ : ℝ)) - N * potential t₀ u₀)) s

/-- A point of the rescaled rectangle lies over the rectangle. -/
theorem rescale_mem {N : ℕ} (hN : 600 ≤ N) {s : ℝ × ℝ}
    (h1 : s.1 ∈ Icc (((leftEnd N : ℝ) / N - t₀.re) * Real.sqrt N)
      (((rightEnd N : ℝ) / N - t₀.re) * Real.sqrt N))
    (h2 : s.2 ∈ Icc ((1 - (rightEnd N : ℝ) / N - u₀.re) * Real.sqrt N)
      ((1 - (leftEnd N : ℝ) / N - u₀.re) * Real.sqrt N)) :
    t₀.re + s.1 * (Real.sqrt N)⁻¹ ∈ Icc (1 / 25 : ℝ) (7 / 20) ∧
      u₀.re + s.2 * (Real.sqrt N)⁻¹ ∈ Icc (13 / 20 : ℝ) (24 / 25) := by
  obtain ⟨-, -, ha, hb⟩ := rectEnds hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  have i1 := (le_div_iff₀ hs).2 h1.1
  have i2 := (div_le_iff₀ hs).2 h1.2
  have i3 := (le_div_iff₀ hs).2 h2.1
  have i4 := (div_le_iff₀ hs).2 h2.2
  simp only [div_eq_mul_inv s.1, div_eq_mul_inv s.2] at i1 i2 i3 i4
  exact ⟨⟨by linarith [ha.1], by linarith [hb.2]⟩, ⟨by linarith [hb.2], by linarith [ha.1]⟩⟩

/-- The rescaled summand is continuous over the rectangle. -/
theorem continuousOn_exp_rescaled {N : ℕ} (hN : 600 ≤ N) :
    ContinuousOn (fun s : ℝ × ℝ => exp (levelExponent N (t₀ + s.1 * ((Real.sqrt N)⁻¹ : ℝ))
      (u₀ + s.2 * ((Real.sqrt N)⁻¹ : ℝ)) - N * potential t₀ u₀))
      (Icc (((leftEnd N : ℝ) / N - t₀.re) * Real.sqrt N)
          (((rightEnd N : ℝ) / N - t₀.re) * Real.sqrt N) ×ˢ
        Icc ((1 - (rightEnd N : ℝ) / N - u₀.re) * Real.sqrt N)
          ((1 - (leftEnd N : ℝ) / N - u₀.re) * Real.sqrt N)) := by
  set r := (Real.sqrt N)⁻¹ with hr
  set Z := Icc (((leftEnd N : ℝ) / N - t₀.re) * Real.sqrt N)
      (((rightEnd N : ℝ) / N - t₀.re) * Real.sqrt N) ×ˢ
    Icc ((1 - (rightEnd N : ℝ) / N - u₀.re) * Real.sqrt N)
      ((1 - (leftEnd N : ℝ) / N - u₀.re) * Real.sqrt N)
  have hmap : MapsTo (fun s : ℝ × ℝ => (t₀ + (s.1 : ℂ) * r, u₀ + (s.2 : ℂ) * r)) Z
      (strip ×ˢ strip) := fun s hs' => by
    obtain ⟨h1, h2⟩ := rescale_mem hN hs'.1 hs'.2
    rw [← hr] at h1 h2
    simp [strip]
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  have h0 := (continuousOn_levelExponent (show 0 < N by omega)).1.comp (f := fun s : ℝ × ℝ =>
    (t₀ + (s.1 : ℂ) * r, u₀ + (s.2 : ℂ) * r)) (by fun_prop) hmap
  simp only [Function.comp_def] at h0
  exact (h0.sub continuousOn_const).cexp

theorem rectangleIntegral_eq {N : ℕ} (hN : 600 ≤ N) :
    (N : ℂ) * (rectangleIntegral N t₀.im u₀.im / exp (N * potential t₀ u₀)) =
      ∫ s : ℝ × ℝ, rescaledIntegrand t₀ u₀ N s := by
  obtain ⟨hle, -, ha, hb⟩ := rectEnds hN
  have hN0 : 0 < N := by omega
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 hN0)
  set a := (leftEnd N : ℝ) / N
  set b := (rightEnd N : ℝ) / N
  set r := (Real.sqrt N)⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hs
  set A := (a - t₀.re) * Real.sqrt N
  set B := (b - t₀.re) * Real.sqrt N
  set C := (1 - b - u₀.re) * Real.sqrt N
  set D := (1 - a - u₀.re) * Real.sqrt N
  have hab : A ≤ B := mul_le_mul_of_nonneg_right (by linarith [ha.2, hb.1]) hs.le
  have hcd : C ≤ D := mul_le_mul_of_nonneg_right (by linarith [ha.2, hb.1]) hs.le
  set g : ℝ × ℝ → ℂ := fun s =>
    exp (levelExponent N (t₀ + s.1 * (r : ℝ)) (u₀ + s.2 * (r : ℝ)) - N * potential t₀ u₀)
  have hg : ContinuousOn g (Icc A B ×ˢ Icc C D) := continuousOn_exp_rescaled hN
  have hint : IntegrableOn g (Ioc A B ×ˢ Ioc C D) (volume.prod volume) :=
    ((hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  have hrhs : ∫ s : ℝ × ℝ, rescaledIntegrand t₀ u₀ N s = ∫ x in A..B, ∫ y in C..D, g (x, y) := by
    simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
    rw [← setIntegral_prod g hint, ← Measure.volume_eq_prod,
      ← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
    rfl
  rw [hrhs, rectangleIntegral, div_eq_mul_inv, ← exp_neg, ← intervalIntegral.integral_mul_const]
  have inner : ∀ x : ℝ, ∫ y in C..D, g (x, y) = (r : ℂ)⁻¹ * ∫ u in (1 - b)..(1 - a),
      exp (levelExponent N (t₀ + x * (r : ℝ)) (u + u₀.im * I) - N * potential t₀ u₀) := by
    intro x
    have := intervalIntegral.integral_comp_mul_add (a := C) (b := D) (fun u : ℝ =>
      exp (levelExponent N (t₀ + x * (r : ℝ)) (u + u₀.im * I) - N * potential t₀ u₀)) hr0.ne' u₀.re
    rw [show r * C + u₀.re = 1 - b by simp only [C, hr]; field_simp; ring,
      show r * D + u₀.re = 1 - a by simp only [D, hr]; field_simp; ring, real_smul] at this
    push_cast at this
    rw [← this]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have e : u₀ + (y : ℂ) * r = (r : ℂ) * y + u₀.re + u₀.im * I := by
      conv_lhs => rw [← re_add_im u₀]
      ring
    simp only [g, e]
  simp only [inner, intervalIntegral.integral_const_mul]
  have := intervalIntegral.integral_comp_mul_add (a := A) (b := B) (fun x : ℝ =>
    ∫ u in (1 - b)..(1 - a),
      exp (levelExponent N (x + t₀.im * I) (u + u₀.im * I) - N * potential t₀ u₀)) hr0.ne' t₀.re
  rw [show r * A + t₀.re = a by simp only [A, hr]; field_simp; ring,
    show r * B + t₀.re = b by simp only [B, hr]; field_simp; ring, real_smul] at this
  push_cast at this
  have e1 : ∀ x : ℝ, t₀ + (x : ℂ) * r = (r : ℂ) * x + t₀.re + t₀.im * I := fun x => by
    conv_lhs => rw [← re_add_im t₀]
    ring
  simp only [e1, this]
  rw [← mul_assoc, show (r : ℂ)⁻¹ * (r : ℂ)⁻¹ = (N : ℂ) by
    rw [hr, ← ofReal_inv, inv_inv, ← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      ofReal_natCast]]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [← intervalIntegral.integral_mul_const]
  simp only [← exp_add, sub_eq_add_neg]
  rfl

/-- The dominating Gaussian. -/
theorem eventually_norm_rescaledIntegrand_le (hs : IsSaddle t₀ u₀) :
    ∀ᶠ N : ℕ in atTop, ∀ s, ‖rescaledIntegrand t₀ u₀ N s‖ ≤
      Real.exp 2 * (Real.exp (-(1 / 10) * s.1 ^ 2) * Real.exp (-(1 / 5) * s.2 ^ 2)) := by
  filter_upwards [eventually_norm_exp_levelExponent_le, eventually_ge_atTop 600] with N hexpN hN s
  rw [rescaledIntegrand]
  by_cases hmem : s ∈ (Ioc (((leftEnd N : ℝ) / N - t₀.re) * Real.sqrt N)
      (((rightEnd N : ℝ) / N - t₀.re) * Real.sqrt N) ×ˢ
    Ioc ((1 - (rightEnd N : ℝ) / N - u₀.re) * Real.sqrt N)
      ((1 - (leftEnd N : ℝ) / N - u₀.re) * Real.sqrt N))
  swap
  · rw [indicator_of_notMem hmem, norm_zero]
    positivity
  obtain ⟨h1, h2⟩ := rescale_mem hN (Ioc_subset_Icc_self hmem.1) (Ioc_subset_Icc_self hmem.2)
  rw [indicator_of_mem hmem, exp_sub, norm_div, norm_exp ((N : ℂ) * _),
    div_le_iff₀ (Real.exp_pos _)]
  have e : ∀ (z : ℂ) (v : ℝ), z + (v : ℂ) * ((Real.sqrt N)⁻¹ : ℝ) =
      ((z.re + v * (Real.sqrt N)⁻¹ : ℝ) : ℂ) + z.im * I := fun z v => by
    conv_lhs => rw [← re_add_im z]
    push_cast
    ring
  rw [e, e]
  refine (hexpN _ _
    (by simpa only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_self,
      add_zero] using h1)
    (by simpa [abs_of_nonneg hs.im_fst.1] using hs.im_fst.2)
    (by simpa only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_self,
      add_zero] using h2)
    (by simpa [abs_of_nonneg hs.im_snd.1] using hs.im_snd.2)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hp := re_potential_saddle_plane_le hs h1 h2
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hsq : ∀ v : ℝ, (N : ℝ) * (v * (Real.sqrt N)⁻¹) ^ 2 = v ^ 2 := fun v => by
    rw [mul_pow, inv_pow, Real.sq_sqrt hN'.le]
    field_simp
  have := mul_le_mul_of_nonneg_left hp hN'.le
  simp only [add_sub_cancel_left] at this
  simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
  linarith [hsq s.1, hsq s.2]

/-- The rescaled integrand converges to the Gaussian. -/
theorem tendsto_rescaledIntegrand (hs : IsSaddle t₀ u₀) (s : ℝ × ℝ) :
    Tendsto (fun N : ℕ => rescaledIntegrand t₀ u₀ N s) atTop
      (𝓝 (exp (hessianForm t₀ u₀ s + -(Real.pi * I * (t₀ - u₀))))) := by
  have hsq : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hmem : ∀ᶠ N : ℕ in atTop, s ∈ (Ioc (((leftEnd N : ℝ) / N - t₀.re) * Real.sqrt N)
      (((rightEnd N : ℝ) / N - t₀.re) * Real.sqrt N) ×ˢ
    Ioc ((1 - (rightEnd N : ℝ) / N - u₀.re) * Real.sqrt N)
      ((1 - (leftEnd N : ℝ) / N - u₀.re) * Real.sqrt N)) := by
    filter_upwards [eventually_ge_atTop 600,
      hsq.eventually_gt_atTop (24 * (|s.1| + |s.2|))] with N hN hbig
    obtain ⟨-, -, ha, hb⟩ := rectEnds hN
    have h0 := Real.sqrt_nonneg (N : ℝ)
    have h1 := hs.re_fst
    have h2 := hs.re_snd
    have e1 := mul_le_mul_of_nonneg_right (show (leftEnd N : ℝ) / N - t₀.re ≤ -(1 / 24) by
      linarith [ha.2, h1.1]) h0
    have e2 := mul_le_mul_of_nonneg_right (show 1 / 24 ≤ (rightEnd N : ℝ) / N - t₀.re by
      linarith [hb.1, h1.2]) h0
    have e3 := mul_le_mul_of_nonneg_right (show 1 - (rightEnd N : ℝ) / N - u₀.re ≤ -(1 / 24) by
      linarith [hb.1, h2.1]) h0
    have e4 := mul_le_mul_of_nonneg_right (show 1 / 24 ≤ 1 - (leftEnd N : ℝ) / N - u₀.re by
      linarith [ha.2, h2.2]) h0
    have := le_abs_self s.1
    have := neg_abs_le s.1
    have := le_abs_self s.2
    have := neg_abs_le s.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [abs_nonneg s.1, abs_nonneg s.2]
  obtain ⟨C, hC⟩ := exists_norm_levelExponent_sub_le
  set P : ℕ → ℂ := fun N => t₀ + s.1 * ((Real.sqrt N)⁻¹ : ℝ)
  set Q : ℕ → ℂ := fun N => u₀ + s.2 * ((Real.sqrt N)⁻¹ : ℝ)
  have hz : ∀ (z : ℂ) (v : ℝ), Tendsto (fun N : ℕ => z + v * ((Real.sqrt N)⁻¹ : ℝ)) atTop (𝓝 z) :=
      by
    intro z v
    simpa using (((continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp hsq)).const_mul (v : ℂ)).const_add z
  have herr : Tendsto (fun N : ℕ => levelExponent N (P N) (Q N) -
      (N * potential (P N) (Q N) - Real.pi * I * (P N - Q N))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun N : ℕ => C / (N : ℝ)) atTop (𝓝 0))
    filter_upwards [hmem, eventually_ge_atTop 600] with N hm hN
    obtain ⟨h1, h2⟩ := rescale_mem hN (Ioc_subset_Icc_self hm.1) (Ioc_subset_Icc_self hm.2)
    exact hC N (by omega) _ _
      (by simpa only [P, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] using h1)
      (by simpa [P, abs_of_nonneg hs.im_fst.1] using hs.im_fst.2)
      (by simpa only [Q, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] using h2)
      (by simpa [Q, abs_of_nonneg hs.im_snd.1] using hs.im_snd.2)
  have h := (herr.add ((tendsto_potential_taylor hs s).add
    (((hz t₀ s.1).sub (hz u₀ s.2)).const_mul (Real.pi * I)).neg)).cexp
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hmem] with N hm
  rw [rescaledIntegrand, indicator_of_mem hm]
  simp only [P, Q]
  congr 1
  ring

/-- `N` times the integral over the shifted rectangle is asymptotic to a non-zero multiple of
`exp (N V)`. -/
theorem exists_tendsto_rectangleIntegral (hs : IsSaddle t₀ u₀) : ∃ G : ℂ, G ≠ 0 ∧
    Tendsto (fun N : ℕ => (N : ℂ) * (rectangleIntegral N t₀.im u₀.im /
      exp (N * potential t₀ u₀))) atTop (𝓝 G) := by
  refine ⟨_, integral_exp_hessianForm_ne_zero hs (-(Real.pi * I * (t₀ - u₀))), ?_⟩
  refine Tendsto.congr' ((eventually_ge_atTop 600).mono fun N hN =>
      (rectangleIntegral_eq hN).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => Real.exp 2 * (Real.exp (-(1 / 10) * s.1 ^ 2) * Real.exp (-(1 / 5) * s.2 ^ 2))) ?_ ?_
    ?_ (Eventually.of_forall (tendsto_rescaledIntegrand hs))
  · filter_upwards [eventually_ge_atTop 600] with N hN
    refine (aestronglyMeasurable_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioc)).2 ?_
    refine (ContinuousOn.mono ?_ (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      ).aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
    exact continuousOn_exp_rescaled hN
  · filter_upwards [eventually_norm_rescaledIntegrand_le hs] with N hN
    exact Eventually.of_forall hN
  · exact (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 10)).mul_prod
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 5))).const_mul _)

end Canon.FiveTwo

end
