/-
Walls on the line.
-/
import Canon.Lemmas.MeasurableRiemannMapping.CircleLength
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Walls on the line

Between the edges `0` and `ℓ` of a page the linearised equation of a holomorphic curve on a line
has no coefficients of order zero. Behind the edges there are walls: coefficients of size `r⁻¹`,
with the good sign off a set of length at most `K r`. So behind an edge the solutions decay, and at
the edges they are nearly tangent to given directions. If the directions at the two edges differ,
the equation bounds its solutions.

## Main results

* `SeibergWitten.DiscSurface.exists_norm_sq_le_of_walls`: the estimate.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

variable {K r : ℝ} {V B : Set ℝ} {m c : ℝ → ℝ}

/-- Solutions of `f' = e - m f` are bounded by `e` and their first value. -/
theorem sq_le_of_wall {a b : ℝ} {f : ℝ → ℝ} (hK : 0 < K) (hr : 0 < r) (hab : a ≤ b)
    (hB : MeasurableSet B) (hBr : volume B ≤ ENNReal.ofReal (K * r))
    (hm : ContinuousOn m (Icc a b)) (hmB : ∀ x ∈ Ioo a b, x ∈ B → -(K / r) ≤ m x)
    (hmr : ∀ x ∈ Ioo a b, x ∉ B → r⁻¹ ≤ m x) (hf : ContDiff ℝ 1 f) :
    f b ^ 2 ≤ Real.exp (K * (1 + 2 * K)) *
      (f a ^ 2 + r * ∫ x in a..b, (deriv f x + m x * f x) ^ 2) := by
  have hφ : ContinuousOn (fun x => r⁻¹ - 2 * m x) (Icc a b) := by fun_prop
  have hφi : IntervalIntegrable (fun x => r⁻¹ - 2 * m x) volume a b :=
    hφ.intervalIntegrable_of_Icc hab
  have hc : 0 < (1 + 2 * K) / r := by positivity
  -- the exponent
  have hA : ∀ y ∈ Icc a b, ∫ x in y..b, (r⁻¹ - 2 * m x) ≤ K * (1 + 2 * K) := by
    intro y hy
    have hBf : volume (B ∩ Ioc y b) ≤ ENNReal.ofReal (K * r) :=
      (measure_mono inter_subset_left).trans hBr
    have h1 : ∫ x in y..b, (r⁻¹ - 2 * m x) ≤
        ∫ x in y..b, B.indicator (fun _ => (1 + 2 * K) / r) x := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hy.2
        ((hφ.mono (Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2) ?_ fun x hx => ?_
      · have := intervalIntegrable_const (c := (1 + 2 * K) / r) (a := y) (b := b) (μ := volume)
        exact ⟨this.1.indicator hB, this.2.indicator hB⟩
      have hx' : x ∈ Ioo a b := ⟨hy.1.trans_lt hx.1, hx.2⟩
      by_cases hxB : x ∈ B
      · have := hmB x hx' hxB
        rw [indicator_of_mem hxB, add_div, mul_div_assoc, one_div]
        linarith
      · have := hmr x hx' hxB
        have hr' : 0 < r⁻¹ := inv_pos.2 hr
        rw [indicator_of_notMem hxB]
        linarith
    refine h1.trans ?_
    rw [intervalIntegral.integral_of_le hy.2, integral_indicator hB, Measure.restrict_restrict hB,
      setIntegral_const, smul_eq_mul]
    have h2 : volume.real (B ∩ Ioc y b) ≤ K * r :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hBf
    calc volume.real (B ∩ Ioc y b) * ((1 + 2 * K) / r) ≤ K * r * ((1 + 2 * K) / r) := by gcongr
      _ = K * (1 + 2 * K) := by field_simp
  set E := Real.exp (K * (1 + 2 * K))
  have hE : ∀ y ∈ Icc a b, Real.exp (∫ x in y..b, (r⁻¹ - 2 * m x)) ≤ E := fun y hy =>
    Real.exp_le_exp.2 (hA y hy)
  have hfd := hf.differentiable one_ne_zero
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hfc := hf.continuous
  have hΦ : ContinuousOn (fun y => ∫ x in y..b, (r⁻¹ - 2 * m x)) (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (a := a) (b := b)
      (f := fun x => r⁻¹ - 2 * m x) (by rw [uIcc_of_le hab]; exact hφ.integrableOn_Icc)
    rwa [uIcc_of_le hab] at this
  have hkey := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
    (g := fun y => f y ^ 2 * Real.exp (∫ x in y..b, (r⁻¹ - 2 * m x)))
    (g' := fun y => (2 * f y * deriv f y) * Real.exp (∫ x in y..b, (r⁻¹ - 2 * m x)) +
      f y ^ 2 * (Real.exp (∫ x in y..b, (r⁻¹ - 2 * m x)) * -(r⁻¹ - 2 * m y)))
    (φ := fun y => E * (r * (deriv f y + m y * f y) ^ 2)) ((hfc.pow 2).continuousOn.mul hΦ.rexp)
    (fun y hy => ?_) ?_ fun y hy => ?_
  · simp only [intervalIntegral.integral_same, Real.exp_zero, mul_one] at hkey
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hkey
    have := mul_le_mul_of_nonneg_left (hE a (left_mem_Icc.2 hab)) (sq_nonneg (f a))
    nlinarith
  · have h1 : HasDerivAt (fun y => ∫ x in y..b, (r⁻¹ - 2 * m x)) (-(r⁻¹ - 2 * m y)) y := by
      have hy' := Icc_mem_nhds hy.1 hy.2
      refine intervalIntegral.integral_hasDerivAt_left
        ((hφ.mono (Icc_subset_Icc_left hy.1.le)).intervalIntegrable_of_Icc hy.2.le) ?_
        (hφ.continuousAt hy')
      exact (hφ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy
    have h2 := (hfd y).hasDerivAt.fun_pow 2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h2
    exact (h2.mul h1.exp).hasDerivWithinAt
  · exact (((hf'.continuousOn.add (hm.mul hfc.continuousOn)).pow 2).const_smul r |>.const_smul E
      ).integrableOn_Icc
  · set e := Real.exp (∫ x in y..b, (r⁻¹ - 2 * m x))
    have he : 0 < e := Real.exp_pos _
    have he' : e ≤ E := hE y (Ioo_subset_Icc_self hy)
    have h1 : 2 * f y * deriv f y - f y ^ 2 * (r⁻¹ - 2 * m y) ≤
        r * (deriv f y + m y * f y) ^ 2 := by
      have h2 := sq_nonneg (f y - r * (deriv f y + m y * f y))
      have h3 : r⁻¹ * (f y - r * (deriv f y + m y * f y)) ^ 2 = r⁻¹ * f y ^ 2 -
          2 * f y * (deriv f y + m y * f y) + r * (deriv f y + m y * f y) ^ 2 := by
        field_simp
        ring
      have h4 := mul_nonneg (inv_pos.2 hr).le h2
      rw [h3] at h4
      linarith
    have h5 : 0 ≤ r * (deriv f y + m y * f y) ^ 2 := by positivity
    calc _ = e * (2 * f y * deriv f y - f y ^ 2 * (r⁻¹ - 2 * m y)) := by ring
      _ ≤ e * (r * (deriv f y + m y * f y) ^ 2) := by gcongr
      _ ≤ _ := by gcongr

/-- Solutions of `f' = e + m f` are bounded by `e` and their last value. -/
theorem sq_le_of_wall' {a b : ℝ} {f : ℝ → ℝ} (hK : 0 < K) (hr : 0 < r) (hab : a ≤ b)
    (hB : MeasurableSet B) (hBr : volume B ≤ ENNReal.ofReal (K * r))
    (hm : ContinuousOn m (Icc a b)) (hmB : ∀ x ∈ Ioo a b, x ∈ B → -(K / r) ≤ m x)
    (hmr : ∀ x ∈ Ioo a b, x ∉ B → r⁻¹ ≤ m x) (hf : ContDiff ℝ 1 f) :
    f a ^ 2 ≤ Real.exp (K * (1 + 2 * K)) *
      (f b ^ 2 + r * ∫ x in a..b, (deriv f x - m x * f x) ^ 2) := by
  have hI : ∀ x ∈ Ioo (-b) (-a), -x ∈ Ioo a b := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := sq_le_of_wall (B := Neg.neg ⁻¹' B) (m := fun x => m (-x)) (f := fun x => f (-x)) hK hr
    (neg_le_neg hab) (measurable_neg hB)
    (((Measure.measurePreserving_neg volume).measure_preimage hB.nullMeasurableSet).trans_le hBr)
    (hm.comp continuousOn_neg fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (fun x hx => hmB _ (hI x hx)) (fun x hx => hmr _ (hI x hx)) (hf.comp contDiff_neg)
  simp only [neg_neg, deriv_comp_neg] at h
  have h2 := intervalIntegral.integral_comp_neg (a := -b) (b := -a)
    fun x => (deriv f x - m x * f x) ^ 2
  simp only [neg_neg] at h2
  rw [← h2]
  refine h.trans_eq ?_
  congr 4
  ext x
  ring

/-- Before a point where a function with compact support does not vanish there is a last zero. -/
theorem exists_Icc_subset_tsupport {w : ℝ → ℂ} (hw : Continuous w) (hwc : HasCompactSupport w)
    {x : ℝ} (hx : w x ≠ 0) : ∃ a < x, w a = 0 ∧ Icc a x ⊆ tsupport w := by
  set S := {y | w y = 0} ∩ Iic x with hS
  have hSc : IsClosed S := (isClosed_singleton.preimage hw).inter isClosed_Iic
  have hSb : BddAbove S := ⟨x, fun y hy => hy.2⟩
  obtain ⟨L, hL⟩ := hwc.isCompact.bddBelow
  have hSn : S.Nonempty := by
    refine ⟨min x (L - 1), by_contra fun h => ?_, mem_Iic.2 (min_le_left _ _)⟩
    have := hL (subset_tsupport _ h)
    linarith [min_le_right x (L - 1)]
  have ha := hSc.csSup_mem hSn hSb
  have hax : sSup S < x := lt_of_le_of_ne ha.2 fun h => hx (h ▸ ha.1)
  refine ⟨sSup S, hax, ha.1, ?_⟩
  rw [← closure_Ioc hax.ne]
  exact closure_mono fun y hy h => hy.1.not_ge (le_csSup hSb ⟨h, hy.2⟩)

/-- Behind a point where a function with compact support does not vanish there is a next zero. -/
theorem exists_Icc_subset_tsupport' {w : ℝ → ℂ} (hw : Continuous w) (hwc : HasCompactSupport w)
    {x : ℝ} (hx : w x ≠ 0) : ∃ b > x, w b = 0 ∧ Icc x b ⊆ tsupport w := by
  obtain ⟨a, h1, h2, h3⟩ := exists_Icc_subset_tsupport (w := w ∘ Homeomorph.neg ℝ) (x := -x)
    (by fun_prop) (hwc.comp_homeomorph _) (by simpa using hx)
  refine ⟨-a, by linarith, h2, fun y hy => ?_⟩
  rw [tsupport_comp_eq_preimage] at h3
  have := h3 (show -y ∈ Icc a (-x) from ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  simpa using this

section Half

variable {w g : ℝ → ℂ} (hK : 0 < K) (hr : 0 < r) (hB : MeasurableSet B)
  (hBr : volume B ≤ ENNReal.ofReal (K * r)) (hm : ContinuousOn m V) (hc : ContinuousOn c V)
  (hmB : ∀ x ∈ V ∩ B, -(K / r) ≤ m x ∧ |c x| ≤ K / r)
  (hmr : ∀ x ∈ V, x ∉ B → x < 0 → r⁻¹ ≤ m x ∧ c x = 0) (hw : ContDiff ℝ 1 w)
  (hwc : HasCompactSupport w) (hwV : tsupport w ⊆ V)
  (hg : ∀ x < 0, g x = I * deriv w x + c x * (w x - conj (w x)) - m x * I * conj (w x))

include hm hc hw hwc hwV hg in
/-- The value of the equation is square integrable. -/
theorem integrableOn_of_wall : IntegrableOn (fun x => ‖g x‖ ^ 2) (Iio 0) := by
  have h1 : Integrable fun x =>
      ‖I * deriv w x + c x * (w x - conj (w x)) - m x * I * conj (w x)‖ ^ 2 := by
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport w) fun x hx => ?_).1
      (ContinuousOn.integrableOn_compact hwc ?_)
    · by_contra h
      refine hx ?_
      have h2 : deriv w x = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
        h (tsupport_deriv_subset h')
      simp [h2, image_eq_zero_of_notMem_tsupport h]
    · have h1 := hm.mono hwV
      have h2 := hc.mono hwV
      have h3 := hw.continuous
      have h4 := hw.continuous_deriv le_rfl
      fun_prop
  exact h1.integrableOn.congr_fun (fun x hx => by rw [hg x hx]) measurableSet_Iio

include hw hg in
/-- The equation for the two parts of a function. -/
theorem eq_of_wall {x : ℝ} (hx : x < 0) :
    deriv (fun x => (w x).im) x + m x * (w x).im = -(g x).re ∧
      deriv (fun x => (w x).re) x - m x * (w x).re = (g x).im - 2 * c x * (w x).im := by
  have h := (hw.differentiable one_ne_zero x).hasDerivAt
  have h1 : deriv (fun x => (w x).re) x = (deriv w x).re :=
    (reCLM.hasFDerivAt.comp_hasDerivAt x h).deriv
  have h2 : deriv (fun x => (w x).im) x = (deriv w x).im :=
    (imCLM.hasFDerivAt.comp_hasDerivAt x h).deriv
  rw [h1, h2, hg x hx]
  constructor <;> simp <;> ring

/-- An integral over an interval before the edge is at most that of a larger function. -/
theorem integral_le_of_nonpos {f G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0)
    (hG : IntegrableOn G (Iio 0)) (hG0 : ∀ x, 0 ≤ G x) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x ∈ Ioo a b, f x ≤ G x) : ∫ x in a..b, f x ≤ ∫ x in Iio 0, G x := by
  have hs : Ioo a b ⊆ Iio 0 := fun x hx => hx.2.trans_le hb
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact (integral_mono_of_nonneg (ae_of_all _ hf) (hG.mono_set hs)
    (ae_restrict_of_forall_mem measurableSet_Ioo h)).trans
    (setIntegral_mono_set hG (ae_of_all _ hG0) hs.eventuallyLE)

include hK hr hB hBr hm hc hmB hmr hw hwc hwV hg in
/-- At an edge with a wall behind it the solutions are nearly tangent to the given direction. -/
theorem im_sq_le_of_wall {x : ℝ} (hx : x ≤ 0) : (w x).im ^ 2 ≤
    Real.exp (K * (1 + 2 * K)) * (r * ∫ x in Iio 0, ‖g x‖ ^ 2) := by
  have hG : 0 ≤ ∫ x in Iio 0, ‖g x‖ ^ 2 := integral_nonneg fun _ => by positivity
  by_cases hx0 : w x = 0
  · rw [hx0]
    simpa using by positivity
  obtain ⟨a, hax, ha, hs⟩ := exists_Icc_subset_tsupport hw.continuous hwc hx0
  have hs' := hs.trans hwV
  refine (sq_le_of_wall hK hr hax.le hB hBr (hm.mono hs')
    (fun y hy hyB => (hmB y ⟨hs' (Ioo_subset_Icc_self hy), hyB⟩).1)
    (fun y hy hyB => (hmr y (hs' (Ioo_subset_Icc_self hy)) hyB (hy.2.trans_le hx)).1)
    (imCLM.contDiff.comp hw)).trans ?_
  simp only [Function.comp_apply, imCLM_apply, ha, zero_im, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add]
  gcongr
  refine integral_le_of_nonpos hax.le hx (integrableOn_of_wall hm hc hw hwc hwV hg)
    (fun _ => by positivity) (fun _ => by positivity) fun y hy => ?_
  have := (eq_of_wall hw hg (hy.2.trans_le hx)).1
  change (deriv (fun x => (w x).im) y + m y * (w y).im) ^ 2 ≤ _
  rw [this, neg_sq]
  exact sq_le_sq.2 ((abs_re_le_norm _).trans (le_abs_self _))

include hB hBr in
/-- The integral of a constant over the set of bad points. -/
theorem integral_indicator_le (hK : 0 < K) (hr : 0 < r) {D : ℝ} (hD : 0 ≤ D) :
    IntegrableOn (B.indicator fun _ => D) (Iio 0) ∧
      ∫ x in Iio 0, B.indicator (fun _ => D) x ≤ D * (K * r) := by
  have hBf : volume (B ∩ Iio 0) ≤ ENNReal.ofReal (K * r) :=
    (measure_mono inter_subset_left).trans hBr
  constructor
  · rw [IntegrableOn, integrable_indicator_iff hB, IntegrableOn, Measure.restrict_restrict hB]
    exact integrableOn_const (hBf.trans_lt ENNReal.ofReal_lt_top).ne
  · rw [integral_indicator hB, Measure.restrict_restrict hB, setIntegral_const, smul_eq_mul,
      mul_comm]
    gcongr
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hBf

include hK hr hB hBr hm hc hmB hmr hw hwc hwV hg in
/-- The real parts solve an equation without walls of its own, up to a small error. -/
theorem integral_re_sq_le_of_wall {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) (hs : Icc a b ⊆ V) :
    ∫ y in a..b, (deriv (fun x => (w x).re) y - m y * (w y).re) ^ 2 ≤
      (2 + 8 * K ^ 3 * Real.exp (K * (1 + 2 * K))) * ∫ x in Iio 0, ‖g x‖ ^ 2 := by
  set E := Real.exp (K * (1 + 2 * K)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hG : 0 ≤ ∫ x in Iio 0, ‖g x‖ ^ 2 := integral_nonneg fun _ => by positivity
  set G := ∫ x in Iio 0, ‖g x‖ ^ 2
  set D := 8 * (K / r) ^ 2 * (E * (r * G)) with hD
  have hD0 : 0 ≤ D := by positivity
  have hgi := integrableOn_of_wall hm hc hw hwc hwV hg
  have hI := integral_indicator_le hB hBr hK hr hD0
  have h1 : ∫ y in a..b, (deriv (fun x => (w x).re) y - m y * (w y).re) ^ 2 ≤
      ∫ y in Iio 0, (2 * ‖g y‖ ^ 2 + B.indicator (fun _ => D) y) := by
    refine integral_le_of_nonpos hab hb ((hgi.const_mul 2).add hI.1)
      (fun y => add_nonneg (by positivity) (indicator_nonneg (fun _ _ => hD0) _))
      (fun _ => by positivity) fun y hy => ?_
    have hy0 : y < 0 := hy.2.trans_le hb
    have hyV : y ∈ V := hs (Ioo_subset_Icc_self hy)
    rw [(eq_of_wall hw hg hy0).2]
    have h2 : (g y).im ^ 2 ≤ ‖g y‖ ^ 2 := sq_le_sq.2 ((abs_im_le_norm _).trans (le_abs_self _))
    have h3 : ((g y).im - 2 * c y * (w y).im) ^ 2 ≤
        2 * (g y).im ^ 2 + 8 * c y ^ 2 * (w y).im ^ 2 := by
      nlinarith [sq_nonneg ((g y).im + 2 * c y * (w y).im)]
    refine h3.trans (add_le_add (by linarith) ?_)
    by_cases hyB : y ∈ B
    · rw [indicator_of_mem hyB, hD]
      have h4 : c y ^ 2 ≤ (K / r) ^ 2 :=
        sq_le_sq.2 ((hmB y ⟨hyV, hyB⟩).2.trans (le_abs_self _))
      gcongr
      exact im_sq_le_of_wall hK hr hB hBr hm hc hmB hmr hw hwc hwV hg hy0.le
    · rw [indicator_of_notMem hyB, (hmr y hyV hyB hy0).2]
      simp
  rw [integral_add (hgi.const_mul 2) hI.1, integral_const_mul] at h1
  have h5 : D * (K * r) = 8 * K ^ 3 * E * G := by
    rw [hD]
    field_simp
  linarith [hI.2]

include hK hr hB hBr hm hc hmB hmr hw hwc hwV hg in
/-- Behind an edge the solutions are bounded by their value there. -/
theorem re_sq_le_of_wall {x : ℝ} (hx : x ≤ 0) : (w x).re ^ 2 ≤
    Real.exp (K * (1 + 2 * K)) * ((w 0).re ^ 2 +
      r * ((2 + 8 * K ^ 3 * Real.exp (K * (1 + 2 * K))) * ∫ x in Iio 0, ‖g x‖ ^ 2)) := by
  have hG : 0 ≤ ∫ x in Iio 0, ‖g x‖ ^ 2 := integral_nonneg fun _ => by positivity
  by_cases hx0 : w x = 0
  · rw [hx0]
    simpa using by positivity
  obtain ⟨b, hxb, hb0, hs, hwb⟩ : ∃ b, x ≤ b ∧ b ≤ 0 ∧ Icc x b ⊆ tsupport w ∧
      (w b).re ^ 2 ≤ (w 0).re ^ 2 := by
    obtain ⟨b, hxb, hb, hs⟩ := exists_Icc_subset_tsupport' hw.continuous hwc hx0
    rcases le_total b 0 with h | h
    · exact ⟨b, hxb.le, h, hs, by rw [hb]; simpa using sq_nonneg _⟩
    · exact ⟨0, hx, le_rfl, (Icc_subset_Icc_right h).trans hs, le_rfl⟩
  have hs' := hs.trans hwV
  refine (sq_le_of_wall' hK hr hxb hB hBr (hm.mono hs')
    (fun y hy hyB => (hmB y ⟨hs' (Ioo_subset_Icc_self hy), hyB⟩).1)
    (fun y hy hyB => (hmr y (hs' (Ioo_subset_Icc_self hy)) hyB (hy.2.trans_le hb0)).1)
    (reCLM.contDiff.comp hw)).trans (mul_le_mul_of_nonneg_left (add_le_add hwb ?_)
      (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_left
    (integral_re_sq_le_of_wall hK hr hB hBr hm hc hmB hmr hw hwc hwV hg hxb hb0 hs') hr.le

include hK hr hB hBr hm hc hmB hmr hw hwc hwV hg in
/-- The integral of the mass of a wall. -/
theorem integral_mass_le_of_wall {S : ℝ} (hS : ∀ x ≤ 0, ‖w x‖ ^ 2 ≤ S) :
    ∫ x in Iio 0, |m x| * ‖w x‖ ^ 2 ≤
      (w 0).re ^ 2 + r * (∫ x in Iio 0, ‖g x‖ ^ 2) + (5 * K + 1) * K * S := by
  have hS0 : 0 ≤ S := (sq_nonneg _).trans (hS 0 le_rfl)
  have hgi := integrableOn_of_wall hm hc hw hwc hwV hg
  have hI := integral_indicator_le hB hBr hK hr (D := (5 * K + 1) / r * S) (by positivity)
  set F : ℝ → ℝ := fun x => (w x).re ^ 2 - (w x).im ^ 2 with hF
  have hFd : ContDiff ℝ 1 F := ((reCLM.contDiff.comp hw).pow 2).sub ((imCLM.contDiff.comp hw).pow 2)
  have hFc : HasCompactSupport F := hwc.mono fun x hx h => hx (by simp [hF, h])
  have hFi : IntegrableOn (deriv F) (Iio 0) :=
    ((hFd.continuous_deriv le_rfl).integrable_of_hasCompactSupport hFc.deriv).integrableOn
  have h1 : ∫ x in Iio 0, |m x| * ‖w x‖ ^ 2 ≤
      ∫ x in Iio 0, (deriv F x + r * ‖g x‖ ^ 2 + B.indicator (fun _ => (5 * K + 1) / r * S) x) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
      ((hFi.add (hgi.const_mul r)).add hI.1) (ae_restrict_of_forall_mem measurableSet_Iio
        fun x hx => ?_)
    have hx0 : x < 0 := hx
    have h2 : deriv F x = 2 * (w x).re * deriv (fun x => (w x).re) x -
        2 * (w x).im * deriv (fun x => (w x).im) x := by
      have h3 := ((reCLM.contDiff.comp hw).differentiable one_ne_zero x).hasDerivAt
      have h4 := ((imCLM.contDiff.comp hw).differentiable one_ne_zero x).hasDerivAt
      have := ((h3.fun_pow 2).sub (h4.fun_pow 2)).deriv
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
      exact this
    have h5 := eq_of_wall hw hg hx0
    set ξ := (w x).re
    set η := (w x).im
    have h6 : deriv (fun x => (w x).re) x = m x * ξ + (g x).im - 2 * c x * η := by linarith [h5.2]
    have h7 : deriv (fun x => (w x).im) x = -(m x * η) - (g x).re := by linarith [h5.1]
    rw [h6, h7] at h2
    have hn : ‖w x‖ ^ 2 = ξ ^ 2 + η ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
    have hn' : ‖g x‖ ^ 2 = (g x).re ^ 2 + (g x).im ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; ring
    have hr' : 0 < r⁻¹ := inv_pos.2 hr
    have h8 : ∀ s t : ℝ, -(r⁻¹ * s ^ 2 + r * t ^ 2) ≤ 2 * s * t := fun s t => by
      have h := mul_nonneg hr'.le (sq_nonneg (s + r * t))
      have : r⁻¹ * (s + r * t) ^ 2 = r⁻¹ * s ^ 2 + 2 * s * t + r * t ^ 2 := by
        field_simp
        ring
      linarith
    have h9 := h8 ξ (g x).im
    have h10 := h8 η (g x).re
    beta_reduce
    by_cases hxV : x ∈ tsupport w
    · have hxV' := hwV hxV
      by_cases hxB : x ∈ B
      · have h11 := hmB x ⟨hxV', hxB⟩
        have h12 : |m x| ≤ 2 * m x + 3 * (K / r) := by
          have : 0 < K / r := by positivity
          rcases abs_cases (m x) with h | h <;> linarith [h11.1]
        have h13 : c x * (2 * ξ * η) ≤ K / r * (ξ ^ 2 + η ^ 2) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          refine mul_le_mul h11.2 (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) (by positivity)
          · nlinarith [sq_nonneg (ξ + η)]
          · nlinarith [sq_nonneg (ξ - η)]
        have h14 : (5 * K + 1) / r * (ξ ^ 2 + η ^ 2) ≤ (5 * K + 1) / r * S := by
          rw [← hn]
          gcongr
          exact hS x hx0.le
        have h15 := mul_le_mul_of_nonneg_right h12 (by positivity : 0 ≤ ξ ^ 2 + η ^ 2)
        have h16 : (5 * K + 1) / r = 5 * (K / r) + r⁻¹ := by ring
        rw [indicator_of_mem hxB, h2, hn, hn']
        rw [h16] at h14 ⊢
        linarith
      · have h11 := hmr x hxV' hxB hx0
        rw [indicator_of_notMem hxB, h2, h11.2, hn, hn', abs_of_pos (hr'.trans_le h11.1)]
        nlinarith [mul_le_mul_of_nonneg_right h11.1 (by positivity : 0 ≤ ξ ^ 2 + η ^ 2)]
    · have h11 : w x = 0 := image_eq_zero_of_notMem_tsupport hxV
      have h12 : ξ = 0 := by simp [ξ, h11]
      have h13 : η = 0 := by simp [η, h11]
      have h14 : 0 ≤ B.indicator (fun _ => (5 * K + 1) / r * S) x :=
        indicator_nonneg (fun _ _ => by positivity) _
      rw [h2, hn, h12, h13]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
        zero_mul, sub_zero]
      positivity
  have h4 : IntegrableOn (fun x => deriv F x + r * ‖g x‖ ^ 2) (Iio 0) := hFi.add (hgi.const_mul r)
  rw [integral_add h4 hI.1, integral_add hFi (hgi.const_mul r),
    integral_const_mul, ← integral_Iic_eq_integral_Iio (f := deriv F),
    hFc.integral_Iic_deriv_eq hFd 0] at h1
  have h2 : (5 * K + 1) / r * S * (K * r) = (5 * K + 1) * K * S := by field_simp
  have h3 : F 0 ≤ (w 0).re ^ 2 := sub_le_self _ (sq_nonneg _)
  linarith [hI.2]

end Half

/-- The direction at an edge becomes real after a rotation. -/
theorem exists_rotation {p : ℂ} {u h : ℝ → ℂ} (hp : ‖p‖ = 1) (hu : ContDiff ℝ 1 u)
    (hh : ∀ x < 0, h x = I * deriv u x + c x * (u x - p * conj (u x)) - m x * I * p * conj (u x)) :
    ∃ k : ℂ, k ^ 2 = p ∧ ‖k‖ = 1 ∧ conj k * k = 1 ∧
      ∀ x < 0, conj k * h x = I * deriv (fun x => conj k * u x) x +
        c x * (conj k * u x - conj (conj k * u x)) - m x * I * conj (conj k * u x) := by
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq p two_pos
  have hk1 : ‖k‖ = 1 := by
    have : ‖k‖ ^ 2 = 1 := by rw [← norm_pow, hk, hp]
    nlinarith [norm_nonneg k]
  have hkk : conj k * k = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, hk1]; simp
  refine ⟨k, hk, hk1, hkk, fun x hx => ?_⟩
  rw [hh x hx, deriv_const_mul _ (hu.differentiable one_ne_zero x), ← hk]
  simp only [map_mul, conj_conj]
  linear_combination (-(c x : ℂ) - m x * I) * k * conj (u x) * hkk

/-- **Estimates behind an edge**. -/
theorem exists_le_of_wall (hK : 0 < K) : ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ} {V B : Set ℝ} {p : ℂ}
    {m c : ℝ → ℝ} {u h : ℝ → ℂ}, 0 < r → MeasurableSet B → volume B ≤ ENNReal.ofReal (K * r) →
      ‖p‖ = 1 → ContinuousOn m V → ContinuousOn c V →
      (∀ x ∈ V ∩ B, -(K / r) ≤ m x ∧ |c x| ≤ K / r) →
      (∀ x ∈ V, x ∉ B → x < 0 → r⁻¹ ≤ m x ∧ c x = 0) → ContDiff ℝ 1 u → HasCompactSupport u →
      tsupport u ⊆ V →
      (∀ x < 0, h x = I * deriv u x + c x * (u x - p * conj (u x)) - m x * I * p * conj (u x)) →
        let G := ∫ x in Iio 0, ‖h x‖ ^ 2
        IntegrableOn (fun x => ‖h x‖ ^ 2) (Iio 0) ∧ ‖u 0 - p * conj (u 0)‖ ^ 2 ≤ C * (r * G) ∧
          (∀ x ≤ 0, ‖u x‖ ^ 2 ≤ C * (‖u 0‖ ^ 2 + r * G)) ∧
            ∫ x in Iio 0, |m x| * ‖u x‖ ^ 2 ≤ C * (‖u 0‖ ^ 2 + r * G) := by
  set E := Real.exp (K * (1 + 2 * K)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set C := E * (3 + 8 * K ^ 3 * E) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨4 * E + C + 1 + (5 * K + 1) * K * C, by positivity, ?_⟩
  intro r V B p m c u h hr hB hBr hp hm hc hmB hmr hu huc huV hh
  obtain ⟨k, hk, hk1, hkk, hg⟩ := exists_rotation hp hu hh
  have hw : ContDiff ℝ 1 fun x => conj k * u x := contDiff_const.mul hu
  have hwc : HasCompactSupport fun x => conj k * u x := huc.mul_left
  have hwV : tsupport (fun x => conj k * u x) ⊆ V :=
    (tsupport_mul_subset_right (f := fun _ => conj k) (g := u)).trans huV
  have hn : ∀ x, ‖conj k * u x‖ = ‖u x‖ := fun x => by simp [hk1]
  have hn' : ∀ x, ‖conj k * h x‖ = ‖h x‖ := fun x => by simp [hk1]
  have h1 := integrableOn_of_wall hm hc hw hwc hwV hg
  have h2 := fun x (hx : x ≤ 0) => im_sq_le_of_wall hK hr hB hBr hm hc hmB hmr hw hwc hwV hg hx
  have h3 := fun x (hx : x ≤ 0) => re_sq_le_of_wall hK hr hB hBr hm hc hmB hmr hw hwc hwV hg hx
  simp only [hn'] at h1 h2 h3
  intro G
  have hG : 0 ≤ G := integral_nonneg fun _ => by positivity
  have h0 : (conj k * u 0).re ^ 2 ≤ ‖u 0‖ ^ 2 := by
    rw [← hn]
    exact sq_le_sq.2 ((abs_re_le_norm _).trans (le_abs_self _))
  have h4 : ∀ x ≤ 0, ‖u x‖ ^ 2 ≤ C * (‖u 0‖ ^ 2 + r * G) := fun x hx => by
    rw [← hn, ← normSq_eq_norm_sq, normSq_apply, hC]
    have h5 : 0 ≤ E * (2 + 8 * K ^ 3 * E) * ‖u 0‖ ^ 2 := by positivity
    have h6 := mul_le_mul_of_nonneg_left h0 hE0.le
    linarith [h2 x hx, h3 x hx]
  have h5 := integral_mass_le_of_wall hK hr hB hBr hm hc hmB hmr hw hwc hwV hg
    (S := C * (‖u 0‖ ^ 2 + r * G)) fun x hx => by rw [hn]; exact h4 x hx
  simp only [hn, hn'] at h5
  have h6 : 0 ≤ (5 * K + 1) * K * C := by positivity
  have h7 : 0 ≤ ‖u 0‖ ^ 2 + r * G := by positivity
  refine ⟨h1, ?_, fun x hx => (h4 x hx).trans (by gcongr; linarith), ?_⟩
  · have h8 : u 0 - p * conj (u 0) = k * (conj k * u 0 - conj (conj k * u 0)) := by
      rw [← hk]
      simp only [map_mul, conj_conj]
      linear_combination -u 0 * hkk
    have h9 : ‖u 0 - p * conj (u 0)‖ ^ 2 = 4 * (conj k * u 0).im ^ 2 := by
      rw [h8, norm_mul, hk1, one_mul, sub_conj, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [h9]
    have h10 : 0 ≤ (C + 1 + (5 * K + 1) * K * C) * (r * G) := by positivity
    linarith [h2 0 le_rfl]
  · have h10 : 0 ≤ (4 * E + C) * (‖u 0‖ ^ 2 + r * G) := by positivity
    linarith

/-- **Walls on the line**. -/
theorem exists_norm_sq_le_of_walls {K θ : ℝ} (hK : 0 < K) (hθ : 0 < θ) : ∃ C : ℝ, ∀ ℓ : ℝ, 0 < ℓ →
    ∃ r₀ > 0, ∀ {r : ℝ} {V B : Set ℝ} {p q : ℂ} {m c : ℝ → ℝ} {u h : ℝ → ℂ}, 0 < r → r ≤ r₀ →
      MeasurableSet B → volume B ≤ ENNReal.ofReal (K * r) → ‖p‖ = 1 → ‖q‖ = 1 →
      ContinuousOn m V → ContinuousOn c V → (∀ x ∈ V ∩ Icc 0 ℓ, m x = 0 ∧ c x = 0) →
      (∀ x ∈ V ∩ B, -(K / r) ≤ m x ∧ |c x| ≤ K / r) →
      (∀ x ∈ V, x ∉ B → x ∉ Icc 0 ℓ → r⁻¹ ≤ m x ∧ c x = 0) → ContDiff ℝ ∞ u →
      HasCompactSupport u → tsupport u ⊆ V → (θ ≤ ‖p - q‖ ∨ ∀ x, ℓ ≤ x → u x = 0) →
      (∀ x < 0, h x = I * deriv u x + c x * (u x - p * conj (u x)) - m x * I * p * conj (u x)) →
      (∀ x ∈ Icc 0 ℓ, h x = I * deriv u x) →
      (∀ x > ℓ, h x = I * deriv u x + c x * (u x - q * conj (u x)) + m x * I * q * conj (u x)) →
        (∀ x, ‖u x‖ ^ 2 ≤ C * ℓ * ∫ x, ‖h x‖ ^ 2) ∧
          ∫ x, |m x| * ‖u x‖ ^ 2 ≤ C * ℓ * ∫ x, ‖h x‖ ^ 2 := by
  obtain ⟨C, hC, hw⟩ := exists_le_of_wall hK
  refine ⟨(4 * C + 2) * (8 * (C + 1) / θ ^ 2 + 3), fun ℓ hℓ => ⟨ℓ, hℓ, ?_⟩⟩
  intro r V B p q m c u h hr hrℓ hB hBr hp hq hm hc h0 hmB hmr hu huc huV hpq hl hh hR
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  have huc' := hu1.continuous_deriv le_rfl
  obtain ⟨hil, h1, h2, h3⟩ := hw hr hB hBr hp hm hc hmB
    (fun x hx hxB hx0 => hmr x hx hxB fun h => hx0.not_ge h.1) hu1 huc huV hl
  -- the other edge
  have hmp : MeasurePreserving (fun x : ℝ => ℓ - x) volume volume :=
    Measure.measurePreserving_sub_left volume ℓ
  have hme : MeasurableEmbedding fun x : ℝ => ℓ - x := (Homeomorph.subLeft ℓ).measurableEmbedding
  have hpre : (fun x : ℝ => ℓ - x) ⁻¹' Ioi ℓ = Iio 0 := by
    ext x
    simp
  obtain ⟨hir, h4, h5, h6⟩ := hw (V := (fun x => ℓ - x) ⁻¹' V) (B := (fun x => ℓ - x) ⁻¹' B)
    (m := fun x => m (ℓ - x)) (c := fun x => -c (ℓ - x)) (u := fun x => u (ℓ - x))
    (h := fun x => -h (ℓ - x)) hr (hmp.measurable hB)
    ((hmp.measure_preimage hB.nullMeasurableSet).trans_le hBr) hq
    (hm.comp (by fun_prop) fun x hx => hx)
    (hc.comp (f := fun x => ℓ - x) (by fun_prop) fun x hx => hx).neg
    (fun x hx => by rw [abs_neg]; exact hmB _ hx)
    (fun x hx hxB hx0 => by
      rw [neg_eq_zero]
      exact hmr _ hx hxB fun h => by linarith [h.2]) (hu1.comp (by fun_prop))
    (huc.comp_homeomorph (Homeomorph.subLeft ℓ))
    (by
      have := tsupport_comp_eq_preimage u (Homeomorph.subLeft ℓ)
      exact this.subset.trans (preimage_mono huV))
    (fun x hx => by
      rw [hR _ (by linarith), deriv_comp_const_sub]
      push_cast
      ring)
  simp only [sub_zero, norm_neg] at h4 h5 h6 hir
  rw [← hpre] at hir h4 h5 h6
  rw [hmp.setIntegral_preimage_emb hme fun x => ‖h x‖ ^ 2] at h4 h5 h6
  rw [hmp.setIntegral_preimage_emb hme fun x => |m x| * ‖u x‖ ^ 2] at h6
  replace hir : IntegrableOn (fun x => ‖h x‖ ^ 2) (Ioi ℓ) :=
    (hmp.integrableOn_comp_preimage hme (f := fun x => ‖h x‖ ^ 2)).1 hir
  have him : IntegrableOn (fun x => ‖h x‖ ^ 2) (Icc 0 ℓ) :=
    (huc'.norm.pow 2).integrableOn_Icc.congr_fun (fun x hx => by simp [hh x hx]) measurableSet_Icc
  have hi : Integrable fun x => ‖h x‖ ^ 2 := by
    rw [← integrableOn_univ]
    refine ((hil.union him).union hir).mono_set fun x _ => ?_
    rcases lt_or_ge x 0 with h | h
    · exact Or.inl (Or.inl h)
    rcases le_or_gt x ℓ with h' | h'
    exacts [Or.inl (Or.inr ⟨h, h'⟩), Or.inr h']
  have hs : ∀ s : Set ℝ, ∫ x in s, ‖h x‖ ^ 2 ≤ ∫ x, ‖h x‖ ^ 2 := fun s =>
    setIntegral_le_integral hi (ae_of_all _ fun _ => by positivity)
  have hl1 := hs (Iio 0)
  have hr1 := hs (Ioi ℓ)
  have hm1 := hs (Icc 0 ℓ)
  set H := ∫ x, ‖h x‖ ^ 2
  have hH : 0 ≤ H := integral_nonneg fun _ => by positivity
  have hlT : r * ∫ x in Iio 0, ‖h x‖ ^ 2 ≤ ℓ * H :=
    mul_le_mul hrℓ hl1 (integral_nonneg fun _ => by positivity) hℓ.le
  have hrT : r * ∫ x in Ioi ℓ, ‖h x‖ ^ 2 ≤ ℓ * H :=
    mul_le_mul hrℓ hr1 (integral_nonneg fun _ => by positivity) hℓ.le
  -- between the edges
  have h7 : ∀ x ∈ Icc 0 ℓ, ‖u x - u 0‖ ^ 2 ≤ ℓ * H := fun x hx => by
    have e1 : ‖u x - u 0‖ ≤ ∫ t in 0..ℓ, ‖deriv u t‖ := by
      rw [← intervalIntegral.integral_deriv_eq_sub' _ rfl
        (fun y _ => hu1.differentiable one_ne_zero y) huc'.continuousOn]
      refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
      exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (ae_of_all _ fun _ => norm_nonneg _) (huc'.norm.intervalIntegrable _ _)
    refine (pow_le_pow_left₀ (norm_nonneg _) e1 2).trans
      ((MeasurableRiemann.sq_intervalIntegral_le hℓ huc'.norm).trans ?_)
    rw [sub_zero, intervalIntegral.integral_of_le hℓ.le, ← integral_Icc_eq_integral_Ioc]
    refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ hm1) hℓ.le
    exact setIntegral_congr_fun measurableSet_Icc fun x hx => by simp [hh x hx]
  have h8 : ‖u 0‖ ^ 2 ≤ (8 * (C + 1) / θ ^ 2 + 1) * (ℓ * H) := by
    have e0 : 0 ≤ 8 * (C + 1) / θ ^ 2 * (ℓ * H) := by positivity
    have e1 := h7 ℓ (right_mem_Icc.2 hℓ.le)
    rcases hpq with h | h
    · have e2 : (p - q) * conj (u 0) = -(u 0 - p * conj (u 0)) - (u ℓ - u 0) +
          (u ℓ - q * conj (u ℓ)) + q * conj (u ℓ - u 0) := by
        rw [map_sub]
        ring
      have e3 := norm_add₃_le (a := -(u 0 - p * conj (u 0)) - (u ℓ - u 0))
        (b := u ℓ - q * conj (u ℓ)) (c := q * conj (u ℓ - u 0))
      rw [← e2, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, hq, one_mul] at e3
      have e4 := norm_sub_le (-(u 0 - p * conj (u 0))) (u ℓ - u 0)
      rw [norm_neg] at e4
      set a := ‖u 0 - p * conj (u 0)‖
      set b := ‖u ℓ - u 0‖
      set d := ‖u ℓ - q * conj (u ℓ)‖
      have e5 : θ * ‖u 0‖ ≤ a + b + d + b := by
        have := mul_le_mul_of_nonneg_right h (norm_nonneg (u 0))
        linarith
      have e6 : (θ * ‖u 0‖) ^ 2 ≤ 4 * (a ^ 2 + d ^ 2 + 2 * b ^ 2) := by
        refine (pow_le_pow_left₀ (by positivity) e5 2).trans ?_
        nlinarith [sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]
      have e7 := h1.trans (mul_le_mul_of_nonneg_left hlT hC.le)
      have e8 := h4.trans (mul_le_mul_of_nonneg_left hrT hC.le)
      have e9 : ‖u 0‖ ^ 2 ≤ 8 * (C + 1) / θ ^ 2 * (ℓ * H) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith [mul_pow θ ‖u 0‖ 2]
      have : 0 ≤ ℓ * H := by positivity
      linarith
    · rw [h ℓ le_rfl, zero_sub, norm_neg] at e1
      linarith
  set M := 8 * (C + 1) / θ ^ 2 with hM
  have hM0 : 0 < M := by positivity
  set T := ℓ * H with hT
  have hT0 : 0 ≤ T := by positivity
  have hCM : 0 ≤ C * M * T := by positivity
  have hMT : 0 ≤ M * T := by positivity
  have hCT : 0 ≤ C * T := by positivity
  have h9 : ∀ x ∈ Icc 0 ℓ, ‖u x‖ ^ 2 ≤ 2 * (M + 2) * T := fun x hx => by
    have e1 : ‖u x‖ ≤ ‖u x - u 0‖ + ‖u 0‖ := by simpa using norm_add_le (u x - u 0) (u 0)
    have e2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
    nlinarith [h7 x hx, sq_nonneg (‖u x - u 0‖ - ‖u 0‖)]
  have h10 : C * (‖u 0‖ ^ 2 + r * ∫ x in Iio 0, ‖h x‖ ^ 2) ≤ C * (M + 2) * T := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  have h11 : C * (‖u ℓ‖ ^ 2 + r * ∫ x in Ioi ℓ, ‖h x‖ ^ 2) ≤ C * (2 * M + 5) * T := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [h9 ℓ (right_mem_Icc.2 hℓ.le)]) hC.le
  constructor
  · intro x
    rw [mul_assoc]
    rcases le_or_gt x 0 with hx | hx
    · linarith [h2 x hx]
    rcases le_or_gt x ℓ with hx' | hx'
    · linarith [h9 x ⟨hx.le, hx'⟩]
    · have := h5 (ℓ - x) (by linarith)
      rw [sub_sub_cancel] at this
      linarith
  · have hi : Integrable fun x => |m x| * ‖u x‖ ^ 2 := by
      refine (integrableOn_iff_integrable_of_support_subset (s := tsupport u) fun x hx => ?_).1
        (ContinuousOn.integrableOn_compact huc ?_)
      · exact by_contra fun h => hx (by simp [image_eq_zero_of_notMem_tsupport h])
      · exact (hm.mono huV).abs.mul (hu1.continuous.norm.pow 2).continuousOn
    have e1 := integral_add_compl (measurableSet_Iio (a := (0 : ℝ))) hi
    have e2 : ∫ x in Icc 0 ℓ, |m x| * ‖u x‖ ^ 2 = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
        by_cases hxu : x ∈ tsupport u
        · simp [(h0 x ⟨huV hxu, hx⟩).1]
        · simp [image_eq_zero_of_notMem_tsupport hxu]
    rw [compl_Iio, ← Icc_union_Ioi_eq_Ici hℓ.le, setIntegral_union
      (disjoint_left.2 fun x hx hx' => hx.2.not_gt hx') measurableSet_Ioi hi.integrableOn
      hi.integrableOn, e2, zero_add] at e1
    rw [← e1, mul_assoc]
    linarith

end SeibergWitten.DiscSurface
