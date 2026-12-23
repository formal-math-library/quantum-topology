/-
Functions on an interval with thin layers at its ends.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Thin layers

At the ends of the unit interval there are thin layers, in which an equation of order one has large
coefficients. Functions that are real at the outer ends of the layers are nearly real at the ends of
the unit interval, and they and their products with the coefficients are small in mean over the
layers.

## Main results

* `SeibergWitten.DiscSurface.exists_layers_le`
* `SeibergWitten.DiscSurface.exists_layers_im_le`: the imaginary part.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.DiscSurface

variable {a b A : ℝ} {m f : ℝ → ℝ}

/-- Solutions of `f' = e - m f` are bounded by `e` and their first value, if the integrals of `m`
are bounded below. -/
private theorem abs_le_of_rate (hab : a ≤ b) (hm : Continuous m)
    (hA : ∀ x ∈ Icc a b, -A ≤ ∫ y in x..b, m y) (hf : ContDiff ℝ 1 f) :
    |f b| ≤ Real.exp A * (|f a| + ∫ x in a..b, |deriv f x + m x * f x|) := by
  have hf' := hf.continuous_deriv le_rfl
  let φ (x : ℝ) : ℝ := Real.exp (-∫ y in x..b, m y)
  have hφ (x : ℝ) : HasDerivAt φ (φ x * m x) x :=
    (intervalIntegral.integral_hasDerivAt_left (hm.intervalIntegrable x b)
      hm.stronglyMeasurable.stronglyMeasurableAtFilter hm.continuousAt).fun_neg.exp.congr_deriv
        (by simp only [φ, neg_neg])
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have hφA (x : ℝ) (hx : x ∈ Icc a b) : φ x ≤ Real.exp A :=
    Real.exp_le_exp.2 (by linarith [hA x hx])
  have hg : Continuous fun x => deriv f x + m x * f x := hf'.add (hm.mul hf.continuous)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun x _ => (hφ x).mul (hf.differentiable one_ne_zero x).hasDerivAt)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h2 : f b = φ a * f a + ∫ x in a..b, φ x * (deriv f x + m x * f x) := by
    have h3 : φ b = 1 := by simp [φ]
    rw [Pi.mul_apply, Pi.mul_apply, h3, one_mul] at h1
    rw [← sub_eq_iff_eq_add', ← h1]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have h3 : |∫ x in a..b, φ x * (deriv f x + m x * f x)| ≤
      Real.exp A * ∫ x in a..b, |deriv f x + m x * f x| := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab ((hφc.mul hg).abs.intervalIntegrable _ _)
      ((hg.abs.const_mul _).intervalIntegrable _ _) fun x hx => ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hφA x hx) (abs_nonneg _)
  have h4 : |φ a * f a| ≤ Real.exp A * |f a| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hφA a ⟨le_rfl, hab⟩) (abs_nonneg _)
  rw [h2, mul_add]
  exact (abs_add_le _ _).trans (add_le_add h4 h3)

/-- Solutions of `f' = e + m f` are bounded by `e` and their last value, if the integrals of `m` are
bounded below. -/
private theorem abs_le_of_rate' (hab : a ≤ b) (hm : Continuous m)
    (hA : ∀ x ∈ Icc a b, -A ≤ ∫ y in a..x, m y) (hf : ContDiff ℝ 1 f) :
    |f a| ≤ Real.exp A * (|f b| + ∫ x in a..b, |deriv f x - m x * f x|) := by
  have h := abs_le_of_rate (m := fun x => m (-x)) (f := fun x => f (-x)) (neg_le_neg hab)
    (hm.comp continuous_neg) (A := A) (fun x hx => ?_) (hf.comp contDiff_neg)
  · have h2 := intervalIntegral.integral_comp_neg (a := -b) (b := -a)
      fun x => |deriv f x - m x * f x|
    simp only [neg_neg, deriv_comp_neg] at h h2
    rw [← h2]
    refine h.trans_eq ?_
    congr 3
    ext x
    rw [← abs_neg]
    ring_nf
  · rw [intervalIntegral.integral_comp_neg, neg_neg]
    exact hA _ ⟨by linarith [hx.2], by linarith [hx.1]⟩

private theorem intervalIntegrable_indicator {B : Set ℝ} (hB : MeasurableSet B) (M : ℝ) :
    IntervalIntegrable (B.indicator fun _ => M) volume a b :=
  have h := intervalIntegrable_const (c := M) (a := a) (b := b) (μ := volume)
  ⟨h.1.indicator hB, h.2.indicator hB⟩

private theorem integral_indicator_le {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) {B : Set ℝ}
    (hB : MeasurableSet B) (hBδ : volume B ≤ ENNReal.ofReal δ) (hab : a ≤ b) :
    ∫ x in a..b, B.indicator (fun _ => M) x ≤ M * δ := by
  rw [intervalIntegral.integral_of_le hab, integral_indicator_const _ hB, smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hδ ?_) hM
  exact (Measure.restrict_apply_le _ _).trans hBδ

/-- Functions that are negative only on a small set have an integral that is bounded below. -/
private theorem neg_le_integral {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) {B : Set ℝ}
    (hB : MeasurableSet B) (hBδ : volume B ≤ ENNReal.ofReal δ) (hab : a ≤ b) (hm : Continuous m)
    (h : ∀ x ∈ Icc a b, x ∈ B → -M ≤ m x) (h' : ∀ x ∈ Icc a b, x ∉ B → 0 ≤ m x) :
    -(M * δ) ≤ ∫ x in a..b, m x := by
  rw [neg_le, ← intervalIntegral.integral_neg]
  refine (intervalIntegral.integral_mono_on hab (hm.neg.intervalIntegrable _ _)
    (intervalIntegrable_indicator hB M) fun x hx => ?_).trans
      (integral_indicator_le hM hδ hB hBδ hab)
  by_cases hxB : x ∈ B
  · exact (neg_le.1 (h x hx hxB)).trans_eq (indicator_of_mem hxB fun _ => M).symm
  · exact (neg_nonpos.2 (h' x hx hxB)).trans_eq (indicator_of_notMem hxB fun _ => M).symm

/-- The Cauchy-Schwarz inequality on an interval. -/
private theorem sq_integral_le (hab : a ≤ b) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in a..b, g x) ^ 2 ≤ (b - a) * ∫ x in a..b, g x ^ 2 := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  set J := ∫ x in a..b, g x
  have h1 : 0 ≤ ∫ x in a..b, ((b - a) ^ 2 * g x ^ 2 - 2 * (b - a) * J * g x + J ^ 2) :=
    intervalIntegral.integral_nonneg hab fun x _ =>
      (sq_nonneg ((b - a) * g x - J)).trans_eq (by ring)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    intervalIntegrable_const, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h1
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 h)
  linarith

/-- A solution `u` of `u' = f + m conj u - 2 c Im u` or `u' = f - m conj u - 2 c Im u` bounds the
coefficients in mean. -/
private theorem integral_mass_le {K r M σ : ℝ} {B : Set ℝ} {c : ℝ → ℝ} {u g : ℝ → ℂ} (hK : 0 < K)
    (hr : 0 < r) (hσ : |σ| = 1) (hab : a ≤ b) (hB : MeasurableSet B)
    (hBr : volume B ≤ ENNReal.ofReal (K * r)) (hm : Continuous m)
    (hmB : ∀ x ∈ Icc a b, x ∈ B → -(K / r) ≤ m x ∧ |c x| ≤ K / r)
    (hmB' : ∀ x ∈ Icc a b, x ∉ B → 0 ≤ m x ∧ c x = 0) (hu : ContDiff ℝ 1 u) (hg : Continuous g)
    (h : ∀ x ∈ Icc a b, deriv u x = g x + σ * m x * conj (u x) - 2 * c x * (u x).im)
    (hM : ∀ x ∈ Icc a b, ‖u x‖ ^ 2 ≤ M) (hgM : (∫ x in a..b, ‖g x‖) ^ 2 ≤ M) :
    ∫ x in a..b, (|m x| + B.indicator (fun _ => K / r) x) * ‖u x‖ ^ 2 ≤ (2 + 4 * K ^ 2) * M := by
  have hu' := hu.continuous_deriv le_rfl
  have huc := hu.continuous
  have hM0 : 0 ≤ M := (sq_nonneg _).trans hgM
  have hi (c : ℝ) : IntervalIntegrable (fun x => B.indicator (fun _ => c) x) volume a b :=
    intervalIntegrable_indicator hB c
  have h1 (x : ℝ) (hx : x ∈ Icc a b) :
      m x * ‖u x‖ ^ 2 ≤ σ * (u x * deriv u x).re + √M * ‖g x‖ + |c x| * ‖u x‖ ^ 2 := by
    have h2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
    have h3 : σ * (u x * deriv u x).re = σ * (u x * g x).re + m x * ‖u x‖ ^ 2 -
        σ * (c x * (2 * (u x).re * (u x).im)) := by
      rw [h x hx, ← normSq_eq_norm_sq, normSq_apply]
      simp
      linear_combination (m x * ((u x).re * (u x).re + (u x).im * (u x).im)) * h2
    have h4 : |σ * (u x * g x).re| ≤ √M * ‖g x‖ := by
      rw [abs_mul, hσ, one_mul]
      refine (abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (hM x hx)) (norm_nonneg _)
    have h5 : |σ * (c x * (2 * (u x).re * (u x).im))| ≤ |c x| * ‖u x‖ ^ 2 := by
      rw [abs_mul, hσ, one_mul, abs_mul, ← normSq_eq_norm_sq, normSq_apply]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ((u x).re + (u x).im), sq_nonneg ((u x).re - (u x).im)]
    linarith [neg_le_abs (σ * (u x * g x).re), le_abs_self (σ * (c x * (2 * (u x).re * (u x).im)))]
  have h2 (x : ℝ) (hx : x ∈ Icc a b) : (|m x| + B.indicator (fun _ => K / r) x) * ‖u x‖ ^ 2 ≤
      σ * (u x * deriv u x).re + √M * ‖g x‖ + B.indicator (fun _ => 4 * M * (K / r)) x := by
    refine le_trans ?_ (add_le_add_left (sub_le_iff_le_add.2 (h1 x hx)) _)
    by_cases hxB : x ∈ B
    · obtain ⟨h3, h4⟩ := hmB x hx hxB
      have h5 : |m x| ≤ m x + 2 * (K / r) := by
        have : 0 < K / r := by positivity
        rw [abs_le]
        constructor <;> linarith
      rw [indicator_of_mem hxB, indicator_of_mem hxB]
      have h6 := mul_le_mul_of_nonneg_right (add_le_add h5 h4) (sq_nonneg ‖u x‖)
      have h7 := mul_le_mul_of_nonneg_right (hM x hx) (show 0 ≤ K / r by positivity)
      linarith
    · obtain ⟨h3, h4⟩ := hmB' x hx hxB
      rw [indicator_of_notMem hxB, indicator_of_notMem hxB, h4, abs_of_nonneg h3]
      simp
  have h3 : ∫ x in a..b, (u x * deriv u x).re ∈ Icc (-M) M := by
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (f := fun x => (u x * u x).re) (f' := fun x => 2 * (u x * deriv u x).re)
      (fun x _ => (reCLM.hasFDerivAt.comp_hasDerivAt x
        ((hu.differentiable one_ne_zero x).hasDerivAt.fun_mul
          (hu.differentiable one_ne_zero x).hasDerivAt)).congr_deriv (by simp; ring))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h5 (x : ℝ) (hx : x ∈ Icc a b) : |(u x * u x).re| ≤ M :=
      (abs_re_le_norm _).trans ((norm_mul _ _).trans_le ((sq _).symm.trans_le (hM x hx)))
    rw [intervalIntegral.integral_const_mul] at h4
    have h6 := abs_le.1 (h5 a ⟨le_rfl, hab⟩)
    have h7 := abs_le.1 (h5 b ⟨hab, le_rfl⟩)
    constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
  have h4 : σ * ∫ x in a..b, (u x * deriv u x).re ≤ M := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hσ, one_mul]
    exact abs_le.2 h3
  have h5 : √M * ∫ x in a..b, ‖g x‖ ≤ M := by
    calc _ ≤ √M * √M := by gcongr; exact Real.le_sqrt_of_sq_le hgM
      _ = M := Real.mul_self_sqrt hM0
  have h6 := integral_indicator_le (M := 4 * M * (K / r)) (by positivity) (by positivity) hB hBr hab
  have h7 : IntervalIntegrable (fun x => σ * (u x * deriv u x).re + √M * ‖g x‖) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  calc _ ≤ ∫ x in a..b, (σ * (u x * deriv u x).re + √M * ‖g x‖ +
        B.indicator (fun _ => 4 * M * (K / r)) x) := by
        refine intervalIntegral.integral_mono_on hab ?_ (h7.add (hi _)) h2
        exact ((hm.abs.intervalIntegrable _ _).add (hi _)).mul_continuousOn (by fun_prop)
    _ = σ * (∫ x in a..b, (u x * deriv u x).re) + √M * (∫ x in a..b, ‖g x‖) +
        ∫ x in a..b, B.indicator (fun _ => 4 * M * (K / r)) x := by
        rw [intervalIntegral.integral_add h7 (hi _), intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ M + M + 4 * M * (K / r) * (K * r) := by gcongr
    _ = _ := by field_simp; ring

/-- **A thin layer** with a real end. -/
private theorem exists_layer_le {K : ℝ} (hK : 0 < K) : ∃ C > 0, ∀ {r a b : ℝ} {B : Set ℝ}
    {m c : ℝ → ℝ} {u : ℝ → ℂ}, 0 < r → a ≤ b → MeasurableSet B →
    volume B ≤ ENNReal.ofReal (K * r) → Continuous m → Continuous c →
    (∀ x ∈ Icc a b, x ∈ B → -(K / r) ≤ m x ∧ |c x| ≤ K / r) →
    (∀ x ∈ Icc a b, x ∉ B → 0 ≤ m x ∧ c x = 0) → ContDiff ℝ 1 u → (u a).im = 0 →
      let E := ∫ x in a..b, ‖deriv u x - m x * conj (u x) + 2 * c x * (u x).im‖ ^ 2
      ∀ x ∈ Icc a b, (u x).im ^ 2 ≤ C * ((b - a) * E) ∧
        ‖u x‖ ^ 2 ≤ C * (‖u b‖ ^ 2 + (b - a) * E) := by
  set D := Real.exp (K ^ 2)
  have hD : 1 ≤ D := Real.one_le_exp (by positivity)
  refine ⟨D ^ 2 + 2 * D ^ 2 * (1 + 2 * K ^ 2 * D) ^ 2, by positivity, ?_⟩
  intro r a b B m c u hr hab hB hBr hm hc hmB hmB' hu hua E x hx
  have hu' := hu.continuous_deriv le_rfl
  have huc := hu.continuous
  have hre : ContDiff ℝ 1 fun x => (u x).re := reCLM.contDiff.comp hu
  have him : ContDiff ℝ 1 fun x => (u x).im := imCLM.contDiff.comp hu
  have hdre (x : ℝ) : deriv (fun x => (u x).re) x = (deriv u x).re :=
    (reCLM.hasFDerivAt.comp_hasDerivAt x (hu.differentiable one_ne_zero x).hasDerivAt).deriv
  have hdim (x : ℝ) : deriv (fun x => (u x).im) x = (deriv u x).im :=
    (imCLM.hasFDerivAt.comp_hasDerivAt x (hu.differentiable one_ne_zero x).hasDerivAt).deriv
  set f := fun x => deriv u x - m x * conj (u x) + 2 * c x * (u x).im with hf
  have hfc : Continuous f := by fun_prop
  have hre2 (y : ℝ) : deriv (fun x => (u x).re) y - m y * (u y).re =
      (f y).re - 2 * c y * (u y).im := by simp [hf, hdre]
  have him2 (y : ℝ) : deriv (fun x => (u x).im) y + m y * (u y).im = (f y).im := by
    simp [hf, hdim]
  set F := ∫ x in a..b, ‖f x‖
  have hF : F ^ 2 ≤ (b - a) * E := sq_integral_le hab hfc.norm
  have hF0 : 0 ≤ F := intervalIntegral.integral_nonneg hab fun x _ => norm_nonneg _
  have hFs {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : ∫ x in s..t, ‖f x‖ ≤ F :=
    intervalIntegral.integral_mono_interval hs hst ht (.of_forall fun x => norm_nonneg _)
      (hfc.norm.intervalIntegrable _ _)
  have hKr : K / r * (K * r) = K ^ 2 := by field_simp
  have hms {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : -K ^ 2 ≤ ∫ x in s..t, m x := by
    have h := neg_le_integral (M := K / r) (by positivity) (by positivity) hB hBr hst hm
      (fun x hx hxB => (hmB x ⟨hs.trans hx.1, hx.2.trans ht⟩ hxB).1)
      fun x hx hxB => (hmB' x ⟨hs.trans hx.1, hx.2.trans ht⟩ hxB).1
    rwa [hKr] at h
  have h1 (x : ℝ) (hx : x ∈ Icc a b) : |(u x).im| ≤ D * F := by
    have h2 := abs_le_of_rate hx.1 hm (fun y hy => hms hy.1 hy.2 hx.2) him
    simp only [him2, hua, abs_zero, zero_add] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
    exact (intervalIntegral.integral_mono_on hx.1 (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hfc.norm.intervalIntegrable _ _) fun y _ => abs_im_le_norm _).trans (hFs le_rfl hx.1 hx.2)
  have h2 : |(u x).re| ≤ D * (|(u b).re| + (1 + 2 * K ^ 2 * D) * F) := by
    have h3 := abs_le_of_rate' hx.2 hm (fun y hy => hms hx.1 hy.1 hy.2) hre
    simp only [hre2] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (Real.exp_nonneg _))
    have h4 : Continuous fun y => 2 * |c y| * |(u y).im| := by fun_prop
    have h5 := neg_le_integral (M := 2 * (K / r) * (D * F))
      (m := fun y => -(2 * |c y| * |(u y).im|)) (by positivity) (by positivity) hB hBr hx.2 h4.neg
      (fun y hy hyB => neg_le_neg ?_) fun y hy hyB => ?_
    · rw [intervalIntegral.integral_neg, neg_le_neg_iff] at h5
      calc _ ≤ ∫ y in x..b, (‖f y‖ + 2 * |c y| * |(u y).im|) := by
            refine intervalIntegral.integral_mono_on hx.2
              (Continuous.intervalIntegrable (by fun_prop) _ _)
              ((hfc.norm.add h4).intervalIntegrable _ _) fun y _ => (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul, abs_two]
            exact add_le_add_left (abs_re_le_norm _) _
        _ ≤ F + 2 * (K / r) * (D * F) * (K * r) := by
            rw [intervalIntegral.integral_add (hfc.norm.intervalIntegrable _ _)
              (h4.intervalIntegrable _ _)]
            exact add_le_add (hFs hx.1 hx.2 le_rfl) h5
        _ = _ := by
            field_simp
    · have h6 := (hmB y ⟨hx.1.trans hy.1, hy.2⟩ hyB).2
      have h7 := h1 y ⟨hx.1.trans hy.1, hy.2⟩
      exact mul_le_mul (mul_le_mul_of_nonneg_left h6 zero_le_two) h7 (abs_nonneg _) (by positivity)
    · simp [(hmB' y ⟨hx.1.trans hy.1, hy.2⟩ hyB).2]
  have h3 : (u x).im ^ 2 ≤ D ^ 2 * ((b - a) * E) := by
    rw [← sq_abs]
    calc _ ≤ (D * F) ^ 2 := by gcongr; exact h1 x hx
      _ = D ^ 2 * F ^ 2 := mul_pow _ _ _
      _ ≤ _ := by gcongr
  have h4 : (u x).re ^ 2 ≤ 2 * D ^ 2 * (‖u b‖ ^ 2 + (1 + 2 * K ^ 2 * D) ^ 2 * ((b - a) * E)) := by
    rw [← sq_abs]
    calc _ ≤ (D * (|(u b).re| + (1 + 2 * K ^ 2 * D) * F)) ^ 2 := by gcongr
      _ ≤ D ^ 2 * (2 * (|(u b).re| ^ 2 + ((1 + 2 * K ^ 2 * D) * F) ^ 2)) := by
          rw [mul_pow]
          gcongr
          exact add_sq_le
      _ ≤ D ^ 2 * (2 * (‖u b‖ ^ 2 + (1 + 2 * K ^ 2 * D) ^ 2 * ((b - a) * E))) := by
          rw [mul_pow]
          gcongr
          exact abs_re_le_norm _
      _ = _ := by ring
  have h5 : 0 ≤ (b - a) * E := mul_nonneg (sub_nonneg.2 hab)
    (intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _)
  have h6 : D ^ 2 ≤ D ^ 2 * (1 + 2 * K ^ 2 * D) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  constructor
  · refine h3.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) h5)
  · rw [← normSq_eq_norm_sq, normSq_apply]
    nlinarith [mul_nonneg (sub_nonneg.2 h6) (sq_nonneg ‖u b‖),
      mul_nonneg (sq_nonneg D) (sq_nonneg ‖u b‖)]

/-- A thin layer with a real end on the other side. -/
private theorem exists_layer_le' {K : ℝ} (hK : 0 < K) : ∃ C > 0, ∀ {r a b : ℝ} {B : Set ℝ}
    {m c : ℝ → ℝ} {u : ℝ → ℂ}, 0 < r → a ≤ b → MeasurableSet B →
    volume B ≤ ENNReal.ofReal (K * r) → Continuous m → Continuous c →
    (∀ x ∈ Icc a b, x ∈ B → -(K / r) ≤ m x ∧ |c x| ≤ K / r) →
    (∀ x ∈ Icc a b, x ∉ B → 0 ≤ m x ∧ c x = 0) → ContDiff ℝ 1 u → (u b).im = 0 →
      let E := ∫ x in a..b, ‖deriv u x + m x * conj (u x) + 2 * c x * (u x).im‖ ^ 2
      ∀ x ∈ Icc a b, (u x).im ^ 2 ≤ C * ((b - a) * E) ∧
        ‖u x‖ ^ 2 ≤ C * (‖u a‖ ^ 2 + (b - a) * E) := by
  obtain ⟨C, hC, h⟩ := exists_layer_le hK
  refine ⟨C, hC, ?_⟩
  intro r a b B m c u hr hab hB hBr hm hc hmB hmB' hu hub E x hx
  have hI (x : ℝ) (hx : x ∈ Icc (-b) (-a)) : -x ∈ Icc a b :=
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 := h (B := Neg.neg ⁻¹' B) (m := fun x => m (-x)) (c := fun x => -c (-x))
    (u := fun x => u (-x)) hr (neg_le_neg hab) (measurable_neg hB)
    ((Measure.measurePreserving_neg volume).measure_preimage hB.nullMeasurableSet |>.trans_le hBr)
    (hm.comp continuous_neg) (hc.comp continuous_neg).neg
    (fun x hx hxB => by simpa using hmB _ (hI x hx) hxB)
    (fun x hx hxB => by simpa using hmB' _ (hI x hx) hxB) (hu.comp contDiff_neg)
    (by simpa using hub) (-x) ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  have h2 := intervalIntegral.integral_comp_neg (a := -b) (b := -a)
    fun x => ‖deriv u x + m x * conj (u x) + 2 * c x * (u x).im‖ ^ 2
  simp only [neg_neg, deriv_comp_neg, sub_neg_eq_add, neg_add_eq_sub] at h1 h2
  have h3 : ∫ x in -b..-a, ‖-deriv u (-x) - m (-x) * conj (u (-x)) +
      2 * (-c (-x) : ℝ) * (u (-x)).im‖ ^ 2 = E := by
    refine Eq.trans (intervalIntegral.integral_congr fun x _ => ?_) h2
    rw [← norm_neg]
    push_cast
    ring_nf
  rwa [h3] at h1

/-- Values of a function on the unit interval. -/
private theorem norm_sq_le_integral {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u) {x ε : ℝ}
    (hx : x ∈ Icc 0 1) (hε : ε ∈ Ioc 0 1) :
    ‖u x‖ ^ 2 ≤ 2 * (ε * (∫ y in 0..1, ‖deriv u y‖ ^ 2) + ε⁻¹ * ∫ y in 0..1, ‖u y‖ ^ 2) := by
  have hε0 := hε.1
  have hu' := hu.continuous_deriv le_rfl
  have huc := hu.continuous
  set J := ∫ y in 0..1, (ε * ‖deriv u y‖ ^ 2 + ε⁻¹ * ‖u y‖ ^ 2) with hJ
  have h0 (y : ℝ) : ‖2 * ⟪u y, deriv u y⟫‖ ≤ ε * ‖deriv u y‖ ^ 2 + ε⁻¹ * ‖u y‖ ^ 2 := by
    rw [norm_mul, Real.norm_two]
    have h1 := norm_inner_le_norm (𝕜 := ℝ) (u y) (deriv u y)
    have h2 : 0 ≤ ε⁻¹ * (ε * ‖deriv u y‖ - ‖u y‖) ^ 2 := by positivity
    have h3 : ε⁻¹ * (ε * ‖deriv u y‖ - ‖u y‖) ^ 2 =
        ε * ‖deriv u y‖ ^ 2 + ε⁻¹ * ‖u y‖ ^ 2 - 2 * (‖u y‖ * ‖deriv u y‖) := by
      field_simp
      ring
    linarith
  have h1 (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : ‖u x‖ ^ 2 ≤ ‖u y‖ ^ 2 + J := by
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := x)
      (fun x _ => (hu.differentiable one_ne_zero x).hasDerivAt.norm_sq)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h3 : ‖‖u x‖ ^ 2 - ‖u y‖ ^ 2‖ ≤ J := by
      rw [← h2]
      refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
      rw [hJ, intervalIntegral.integral_of_le zero_le_one]
      have h4 : uIoc y x ⊆ Ioc 0 1 := Ioc_subset_Ioc (le_min hy.1 hx.1) (max_le hy.2 hx.2)
      have h5 : IntegrableOn (fun y => ε * ‖deriv u y‖ ^ 2 + ε⁻¹ * ‖u y‖ ^ 2) (Ioc 0 1) :=
        Continuous.integrableOn_Ioc (by fun_prop)
      refine (setIntegral_mono_on ?_ (h5.mono_set h4) measurableSet_uIoc fun x _ => h0 x).trans
        (setIntegral_mono_set h5 (.of_forall fun x => ?_) h4.eventuallyLE)
      · exact (Continuous.integrableOn_uIoc (by fun_prop))
      · exact (norm_nonneg _).trans (h0 x)
    linarith [Real.le_norm_self (‖u x‖ ^ 2 - ‖u y‖ ^ 2)]
  have h2 : ∫ _ in (0 : ℝ)..1, ‖u x‖ ^ 2 ≤ ∫ y in 0..1, (‖u y‖ ^ 2 + J) :=
    intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _) h1
  have h3 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).2 hε.2
  have h4 : 0 ≤ ∫ y in 0..1, ‖u y‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have h5 : 0 ≤ ∫ y in 0..1, ‖deriv u y‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    intervalIntegrable_const, hJ, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h2
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h2
  nlinarith [mul_nonneg hε0.le h5, mul_nonneg (sub_nonneg.2 h3) h4]

/-- **Thin layers**: functions on an interval around the unit interval, with real values at the
ends, are nearly real at `0` and `1`, and small in mean off the unit interval. -/
theorem exists_layers_le {K : ℝ} (hK : 0 < K) : ∃ C > 0, ∀ {r L α β : ℝ} {B : Set ℝ}
    {m c : ℝ → ℝ} {u : ℝ → ℂ}, 0 < r → L ≤ 1 → α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
    MeasurableSet B → volume B ≤ ENNReal.ofReal (K * r) → Continuous m → Continuous c →
    (∀ x ∈ Icc α β, x ∈ B → -(K / r) ≤ m x ∧ |c x| ≤ K / r) →
    (∀ x ∈ Icc α β, x ∉ B → 0 ≤ m x ∧ c x = 0) → ContDiff ℝ 1 u → (u α).im = 0 → (u β).im = 0 →
      let E := (∫ x in α..0, ‖deriv u x - m x * conj (u x) + 2 * c x * (u x).im‖ ^ 2) +
        (∫ x in 0..1, ‖deriv u x‖ ^ 2) +
        ∫ x in 1..β, ‖deriv u x + m x * conj (u x) + 2 * c x * (u x).im‖ ^ 2
      let N := ∫ x in 0..1, ‖u x‖ ^ 2
      let w (x : ℝ) := (|m x| + B.indicator (fun _ => K / r) x) * ‖u x‖ ^ 2
      (u 0).im ^ 2 + (u 1).im ^ 2 + ((∫ x in α..0, ‖u x‖ ^ 2) + ∫ x in 1..β, ‖u x‖ ^ 2) ≤
        C * (L * (E + N)) ∧
      ∀ ε ∈ Ioc 0 1, (∫ x in α..0, w x) + ∫ x in 1..β, w x ≤ C * ((L + ε) * E + ε⁻¹ * N) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_layer_le hK
  obtain ⟨C₂, hC₂, h₂⟩ := exists_layer_le' hK
  refine ⟨3 * (2 + 4 * K ^ 2) * (2 + C₁ + C₂), by positivity, ?_⟩
  intro r L α β B m c u hr hL hα hβ hB hBr hm hc hmB hmB' hu huα huβ E N w
  have huc := hu.continuous
  have hu' := hu.continuous_deriv le_rfl
  have hmBl (x : ℝ) (hx : x ∈ Icc α 0) := hmB x ⟨hx.1, by linarith [hx.2, hβ.1]⟩
  have hmBl' (x : ℝ) (hx : x ∈ Icc α 0) := hmB' x ⟨hx.1, by linarith [hx.2, hβ.1]⟩
  have hmBr (x : ℝ) (hx : x ∈ Icc 1 β) := hmB x ⟨by linarith [hx.1, hα.2], hx.2⟩
  have hmBr' (x : ℝ) (hx : x ∈ Icc 1 β) := hmB' x ⟨by linarith [hx.1, hα.2], hx.2⟩
  have hl := h₁ hr hα.2 hB hBr hm hc hmBl hmBl' hu huα
  have hr' := h₂ hr hβ.1 hB hBr hm hc hmBr hmBr' hu huβ
  set E₁ := ∫ x in α..0, ‖deriv u x - m x * conj (u x) + 2 * c x * (u x).im‖ ^ 2 with hE₁'
  set E₂ := ∫ x in 0..1, ‖deriv u x‖ ^ 2
  set E₃ := ∫ x in 1..β, ‖deriv u x + m x * conj (u x) + 2 * c x * (u x).im‖ ^ 2 with hE₃'
  have hE₁ : 0 ≤ E₁ := intervalIntegral.integral_nonneg hα.2 fun x _ => sq_nonneg _
  have hE₂ : 0 ≤ E₂ := intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have hE₃ : 0 ≤ E₃ := intervalIntegral.integral_nonneg hβ.1 fun x _ => sq_nonneg _
  have hN : 0 ≤ N := intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have hL0 : 0 ≤ L := by linarith [hα.1, hα.2]
  have hlE : (0 - α) * E₁ ≤ L * E₁ := mul_le_mul_of_nonneg_right (by linarith [hα.1]) hE₁
  have hrE : (β - 1) * E₃ ≤ L * E₃ := mul_le_mul_of_nonneg_right (by linarith [hβ.2]) hE₃
  have hLE₁ : L * E₁ ≤ L * E := mul_le_mul_of_nonneg_left (by linarith) hL0
  have hLE₃ : L * E₃ ≤ L * E := mul_le_mul_of_nonneg_left (by linarith) hL0
  have hEN : 0 ≤ E + N := by positivity
  have hQ {ε : ℝ} (hε : ε ∈ Ioc 0 1) : 2 * (ε * E₂ + ε⁻¹ * N) + L * E ≤
      2 * ((L + ε) * E + ε⁻¹ * N) := by
    have h2 : ε * E₂ ≤ ε * E := mul_le_mul_of_nonneg_left (by linarith) hε.1.le
    linarith [mul_nonneg hL0 (show 0 ≤ E by positivity)]
  have hQ0 {ε : ℝ} (hε : ε ∈ Ioc 0 1) : L * E ≤ 2 * ((L + ε) * E + ε⁻¹ * N) := by
    have := hε.1
    refine le_trans ?_ (hQ hε)
    have : 0 ≤ 2 * (ε * E₂ + ε⁻¹ * N) := by positivity
    linarith
  have hlM {ε : ℝ} (hε : ε ∈ Ioc 0 1) (x : ℝ) (hx : x ∈ Icc α 0) :
      ‖u x‖ ^ 2 ≤ (1 + C₁) * (2 * ((L + ε) * E + ε⁻¹ * N)) := by
    refine ((hl x hx).2.trans (mul_le_mul_of_nonneg_left ?_ hC₁.le)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ?_)
    · linarith [norm_sq_le_integral hu (x := 0) (by simp) hε, hQ hε]
    · exact (mul_nonneg hL0 (by positivity)).trans (hQ0 hε)
  have hrM {ε : ℝ} (hε : ε ∈ Ioc 0 1) (x : ℝ) (hx : x ∈ Icc 1 β) :
      ‖u x‖ ^ 2 ≤ (1 + C₂) * (2 * ((L + ε) * E + ε⁻¹ * N)) := by
    refine ((hr' x hx).2.trans (mul_le_mul_of_nonneg_left ?_ hC₂.le)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ?_)
    · linarith [norm_sq_le_integral hu (x := 1) (by simp) hε, hQ hε]
    · exact (mul_nonneg hL0 (by positivity)).trans (hQ0 hε)
  constructor
  · have h1 : 2 * ((L + 1) * E + 1⁻¹ * N) ≤ 4 * (E + N) := by
      linarith [mul_le_of_le_one_left (show 0 ≤ E by positivity) hL]
    have h2 : ∫ x in α..0, ‖u x‖ ^ 2 ≤ L * ((1 + C₁) * (4 * (E + N))) := by
      calc _ ≤ ∫ x in α..0, (1 + C₁) * (4 * (E + N)) :=
            intervalIntegral.integral_mono_on hα.2 (Continuous.intervalIntegrable (by fun_prop) _ _)
              intervalIntegrable_const fun x hx => (hlM ⟨one_pos, le_rfl⟩ x hx).trans (by gcongr)
        _ = (0 - α) * ((1 + C₁) * (4 * (E + N))) := intervalIntegral.integral_const _
        _ ≤ _ := by gcongr; linarith [hα.1]
    have h3 : ∫ x in 1..β, ‖u x‖ ^ 2 ≤ L * ((1 + C₂) * (4 * (E + N))) := by
      calc _ ≤ ∫ x in 1..β, (1 + C₂) * (4 * (E + N)) :=
            intervalIntegral.integral_mono_on hβ.1 (Continuous.intervalIntegrable (by fun_prop) _ _)
              intervalIntegrable_const fun x hx => (hrM ⟨one_pos, le_rfl⟩ x hx).trans (by gcongr)
        _ = (β - 1) * ((1 + C₂) * (4 * (E + N))) := intervalIntegral.integral_const _
        _ ≤ _ := by gcongr; linarith [hβ.2]
    have h4 := (hl 0 ⟨hα.2, le_rfl⟩).1.trans (mul_le_mul_of_nonneg_left (hlE.trans hLE₁) hC₁.le)
    have h5 := (hr' 1 ⟨le_rfl, hβ.1⟩).1.trans (mul_le_mul_of_nonneg_left (hrE.trans hLE₃) hC₂.le)
    have h6 : L * E ≤ L * (E + N) := mul_le_mul_of_nonneg_left (by linarith) hL0
    have h7 : 0 ≤ L * (E + N) := by positivity
    calc _ ≤ C₁ * (L * (E + N)) + C₂ * (L * (E + N)) + (L * ((1 + C₁) * (4 * (E + N))) +
          L * ((1 + C₂) * (4 * (E + N)))) := by
          refine add_le_add (add_le_add (h4.trans ?_) (h5.trans ?_)) (add_le_add h2 h3) <;> gcongr
      _ ≤ 6 * (2 + C₁ + C₂) * (L * (E + N)) := by nlinarith
      _ ≤ _ := by gcongr; linarith [sq_nonneg K]
  · intro ε hε
    have h1 {s t : ℝ} (hst : s ≤ t) (hL : t - s ≤ L) {g : ℝ → ℂ} (hg : Continuous g)
        (hgE : ∫ x in s..t, ‖g x‖ ^ 2 ≤ E) {C : ℝ} (hC : 0 < C) :
        (∫ x in s..t, ‖g x‖) ^ 2 ≤ (1 + C) * (2 * ((L + ε) * E + ε⁻¹ * N)) := by
      have h2 := intervalIntegral.integral_nonneg (μ := volume) hst fun x _ => sq_nonneg ‖g x‖
      refine (sq_integral_le hst hg.norm).trans ((mul_le_mul hL hgE h2 hL0).trans ?_)
      exact (hQ0 hε).trans (le_mul_of_one_le_left
        ((mul_nonneg hL0 (by positivity)).trans (hQ0 hε)) (by linarith))
    have h2 : ∫ x in α..0, w x ≤ (2 + 4 * K ^ 2) * ((1 + C₁) * (2 * ((L + ε) * E + ε⁻¹ * N))) :=
      integral_mass_le (σ := 1) hK hr abs_one hα.2 hB hBr hm hmBl hmBl' hu
        (g := fun x => deriv u x - m x * conj (u x) + 2 * c x * (u x).im) (by fun_prop)
        (fun x _ => by push_cast; ring) (hlM hε)
        (h1 hα.2 (by linarith [hα.1]) (by fun_prop) (by linarith) hC₁)
    have h3 : ∫ x in 1..β, w x ≤ (2 + 4 * K ^ 2) * ((1 + C₂) * (2 * ((L + ε) * E + ε⁻¹ * N))) :=
      integral_mass_le (σ := -1) hK hr (by simp) hβ.1 hB hBr hm hmBr hmBr' hu
        (g := fun x => deriv u x + m x * conj (u x) + 2 * c x * (u x).im) (by fun_prop)
        (fun x _ => by push_cast; ring) (hrM hε)
        (h1 hβ.1 (by linarith [hβ.2]) (by fun_prop) (by linarith) hC₂)
    have h4 : 0 ≤ (L + ε) * E + ε⁻¹ * N := by
      have := hε.1
      positivity
    calc _ ≤ (2 + 4 * K ^ 2) * ((1 + C₁) * (2 * ((L + ε) * E + ε⁻¹ * N))) +
          (2 + 4 * K ^ 2) * ((1 + C₂) * (2 * ((L + ε) * E + ε⁻¹ * N))) := add_le_add h2 h3
      _ = 2 * (2 + 4 * K ^ 2) * (2 + C₁ + C₂) * ((L + ε) * E + ε⁻¹ * N) := by ring
      _ ≤ _ := by gcongr; norm_num

/-- **Thin layers** with real ends: the imaginary part of a function is small there, in mean with
the coefficients, and at the points of the unit interval near its ends. -/
theorem exists_layers_im_le {K : ℝ} (hK : 0 < K) : ∃ C > 0, ∀ {r L α β : ℝ} {B : Set ℝ}
    {m c : ℝ → ℝ} {u : ℝ → ℂ}, 0 < r → α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
    MeasurableSet B → volume B ≤ ENNReal.ofReal (K * r) → Continuous m → Continuous c →
    (∀ x ∈ Icc α β, x ∈ B → -(K / r) ≤ m x ∧ |c x| ≤ K / r) →
    (∀ x ∈ Icc α β, x ∉ B → 0 ≤ m x ∧ c x = 0) → ContDiff ℝ 1 u → (u α).im = 0 → (u β).im = 0 →
      let E := (∫ x in α..0, ‖deriv u x - m x * conj (u x) + 2 * c x * (u x).im‖ ^ 2) +
        (∫ x in 0..1, ‖deriv u x‖ ^ 2) +
        ∫ x in 1..β, ‖deriv u x + m x * conj (u x) + 2 * c x * (u x).im‖ ^ 2
      let w (x : ℝ) := (|m x| + B.indicator (fun _ => K / r) x) * (u x).im ^ 2
      (∫ x in α..0, w x) + ∫ x in 1..β, w x ≤ C * (L * E) ∧
        ∀ x ∈ Icc 0 1, (u x).im ^ 2 ≤ C * ((L + min x (1 - x)) * E) ∧
          ‖u x‖ ^ 2 ≤ C * (E + ∫ y in 0..1, ‖u y‖ ^ 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_layer_le hK
  obtain ⟨C₂, hC₂, h₂⟩ := exists_layer_le' hK
  refine ⟨2 * (2 + 4 * K ^ 2) * (1 + C₁ + C₂), by positivity, ?_⟩
  intro r L α β B m c u hr hα hβ hB hBr hm hc hmB hmB' hu huα huβ E w
  have huc := hu.continuous
  have hu' := hu.continuous_deriv le_rfl
  have hmBl (x : ℝ) (hx : x ∈ Icc α 0) := hmB x ⟨hx.1, by linarith [hx.2, hβ.1]⟩
  have hmBl' (x : ℝ) (hx : x ∈ Icc α 0) := hmB' x ⟨hx.1, by linarith [hx.2, hβ.1]⟩
  have hmBr (x : ℝ) (hx : x ∈ Icc 1 β) := hmB x ⟨by linarith [hx.1, hα.2], hx.2⟩
  have hmBr' (x : ℝ) (hx : x ∈ Icc 1 β) := hmB' x ⟨by linarith [hx.1, hα.2], hx.2⟩
  have hl := h₁ hr hα.2 hB hBr hm hc hmBl hmBl' hu huα
  have hr' := h₂ hr hβ.1 hB hBr hm hc hmBr hmBr' hu huβ
  set E₁ := ∫ x in α..0, ‖deriv u x - m x * conj (u x) + 2 * c x * (u x).im‖ ^ 2 with hE₁'
  set E₂ := ∫ x in 0..1, ‖deriv u x‖ ^ 2 with hE₂'
  set E₃ := ∫ x in 1..β, ‖deriv u x + m x * conj (u x) + 2 * c x * (u x).im‖ ^ 2 with hE₃'
  have hE₁ : 0 ≤ E₁ := intervalIntegral.integral_nonneg hα.2 fun x _ => sq_nonneg _
  have hE₂ : 0 ≤ E₂ := intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have hE₃ : 0 ≤ E₃ := intervalIntegral.integral_nonneg hβ.1 fun x _ => sq_nonneg _
  have hE : E = E₁ + E₂ + E₃ := rfl
  have hL0 : 0 ≤ L := by linarith [hα.1, hα.2]
  have hLE : 0 ≤ L * E := mul_nonneg hL0 (by positivity)
  have hlE : (0 - α) * E₁ ≤ L * E := mul_le_mul (by linarith [hα.1]) (by linarith) hE₁ hL0
  have hrE : (β - 1) * E₃ ≤ L * E := mul_le_mul (by linarith [hβ.2]) (by linarith) hE₃ hL0
  have him : ContDiff ℝ 1 fun x => (u x).im := imCLM.contDiff.comp hu
  have hdim (x : ℝ) : deriv (fun x => (u x).im) x = (deriv u x).im :=
    (imCLM.hasFDerivAt.comp_hasDerivAt x (hu.differentiable one_ne_zero x).hasDerivAt).deriv
  -- the imaginary part solves an equation of its own
  have hmass {a b σ C : ℝ} (hσ : |σ| = 1) (hab : a ≤ b) (habL : b - a ≤ L)
      (h1 : ∀ x ∈ Icc a b, x ∈ B → -(K / r) ≤ m x ∧ |c x| ≤ K / r)
      (h2 : ∀ x ∈ Icc a b, x ∉ B → 0 ≤ m x ∧ c x = 0) {f : ℝ → ℂ} (hf : Continuous f)
      (hfE : ∫ x in a..b, ‖f x‖ ^ 2 ≤ E) (hC : 0 ≤ C)
      (hfd : ∀ x, (deriv u x).im = (f x).im - σ * m x * (u x).im)
      (hu1 : ∀ x ∈ Icc a b, (u x).im ^ 2 ≤ C * (L * E)) :
      ∫ x in a..b, w x ≤ (2 + 4 * K ^ 2) * ((1 + C) * (L * E)) := by
    have hd (x : ℝ) : HasDerivAt (fun x => ((u x).im : ℂ) * I) ((deriv u x).im * I) x :=
      ((hdim x ▸ (him.differentiable one_ne_zero x).hasDerivAt).ofReal_comp).mul_const I
    have hn (x : ℝ) : ‖((u x).im : ℂ) * I‖ ^ 2 = (u x).im ^ 2 := by simp
    have hfi : (∫ x in a..b, ‖((f x).im : ℂ) * I‖) ^ 2 ≤ L * E := by
      refine (sq_integral_le hab (by fun_prop)).trans (mul_le_mul habL (le_trans ?_ hfE)
        (intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _) hL0)
      refine intervalIntegral.integral_mono_on hab (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ => ?_
      have := abs_im_le_norm (f x)
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
      gcongr
    have h3 := integral_mass_le (c := fun _ => 0) (u := fun x => ((u x).im : ℂ) * I)
      (g := fun x => ((f x).im : ℂ) * I) (M := (1 + C) * (L * E)) hK hr hσ hab hB hBr hm
      (fun x hx hxB => ⟨(h1 x hx hxB).1, by simpa using by positivity⟩)
      (fun x hx hxB => ⟨(h2 x hx hxB).1, rfl⟩) ((ofRealCLM.contDiff.comp him).mul contDiff_const)
      (by fun_prop) (fun x _ => ?_) (fun x hx => ?_) (hfi.trans ?_)
    · simpa only [hn] using h3
    · rw [(hd x).deriv, hfd x]
      simp
      ring
    · rw [hn]
      exact (hu1 x hx).trans (by gcongr; linarith)
    · exact le_mul_of_one_le_left hLE (by linarith)
  have hlL (x : ℝ) (hx : x ∈ Icc α 0) : (u x).im ^ 2 ≤ C₁ * (L * E) :=
    (hl x hx).1.trans (mul_le_mul_of_nonneg_left hlE hC₁.le)
  have hrL (x : ℝ) (hx : x ∈ Icc 1 β) : (u x).im ^ 2 ≤ C₂ * (L * E) :=
    (hr' x hx).1.trans (mul_le_mul_of_nonneg_left hrE hC₂.le)
  have hK2 := sq_nonneg K
  refine ⟨?_, fun x hx => ⟨?_, ?_⟩⟩
  · have h1 := hmass (σ := 1) abs_one hα.2 (by linarith [hα.1]) hmBl hmBl'
      (f := fun x => deriv u x - m x * conj (u x) + 2 * c x * (u x).im) (by fun_prop)
      (by linarith) hC₁.le (fun x => by simp) hlL
    have h2 := hmass (σ := -1) (by simp) hβ.1 (by linarith [hβ.2]) hmBr hmBr'
      (f := fun x => deriv u x + m x * conj (u x) + 2 * c x * (u x).im) (by fun_prop)
      (by linarith) hC₂.le (fun x => by simp) hrL
    calc _ ≤ _ := add_le_add h1 h2
      _ = (2 + 4 * K ^ 2) * ((2 + C₁ + C₂) * (L * E)) := by ring
      _ ≤ (2 + 4 * K ^ 2) * ((2 * (1 + C₁ + C₂)) * (L * E)) := by gcongr; linarith
      _ = _ := by ring
  · have h1 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
        ((u b).im - (u a).im) ^ 2 ≤ (b - a) * E := by
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
        (fun x _ => (him.differentiable one_ne_zero x).hasDerivAt)
        ((him.continuous_deriv le_rfl).intervalIntegrable _ _)
      rw [← h2]
      refine (sq_integral_le hab (him.continuous_deriv le_rfl)).trans
        (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hab))
      refine le_trans ?_ (show E₂ ≤ E by linarith)
      refine (intervalIntegral.integral_mono_on hab
        (((him.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _)
        ((hu'.norm.pow 2).intervalIntegrable _ _) fun x _ => ?_).trans
        (intervalIntegral.integral_mono_interval ha hab hb (.of_forall fun x => sq_nonneg _)
          ((hu'.norm.pow 2).intervalIntegrable _ _))
      change deriv (fun x => (u x).im) x ^ 2 ≤ ‖deriv u x‖ ^ 2
      rw [hdim, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_im_le_norm _) 2
    have h2 : ∀ y ∈ ({0, 1} : Set ℝ), (u y).im ^ 2 ≤ (C₁ + C₂) * (L * E) := by
      rintro y (rfl | rfl)
      · exact (hlL 0 ⟨hα.2, le_rfl⟩).trans (by gcongr; linarith)
      · exact (hrL 1 ⟨le_rfl, hβ.1⟩).trans (by gcongr; linarith)
    have h3 {y z : ℝ} (hy : y ∈ ({0, 1} : Set ℝ)) (hz : 0 ≤ z)
        (h4 : ((u x).im - (u y).im) ^ 2 ≤ z * E) :
        (u x).im ^ 2 ≤ 2 * (2 + 4 * K ^ 2) * (1 + C₁ + C₂) * ((L + z) * E) := by
      have h5 : 0 ≤ z * E := mul_nonneg hz (by positivity)
      calc _ ≤ 2 * ((C₁ + C₂) * (L * E) + z * E) := by
            linarith [h2 y hy, sq_nonneg ((u x).im - 2 * (u y).im)]
        _ ≤ 2 * ((1 + C₁ + C₂) * (L * E + z * E)) := by
            linarith [mul_nonneg (add_pos hC₁ hC₂).le h5]
        _ ≤ (2 + 4 * K ^ 2) * (2 * ((1 + C₁ + C₂) * (L * E + z * E))) :=
            le_mul_of_one_le_left (by positivity) (by linarith)
        _ = _ := by ring
    rcases le_total x (1 - x) with h4 | h4
    · rw [min_eq_left h4]
      exact h3 (y := 0) (by simp) hx.1 (by simpa using h1 le_rfl hx.1 hx.2)
    · rw [min_eq_right h4]
      refine h3 (y := 1) (by simp) (by linarith [hx.2]) ?_
      rw [← neg_sub, neg_sq]
      exact h1 hx.1 hx.2 le_rfl
  · have h1 := norm_sq_le_integral hu hx (ε := 1) (by simp)
    rw [one_mul, inv_one, one_mul] at h1
    have h2 : 0 ≤ ∫ y in 0..1, ‖u y‖ ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
    have h3 : 0 ≤ E := by positivity
    calc _ ≤ 2 * (1 * (E + ∫ y in 0..1, ‖u y‖ ^ 2)) := by linarith
      _ ≤ 2 * ((2 + 4 * K ^ 2) * (1 + C₁ + C₂) * (E + ∫ y in 0..1, ‖u y‖ ^ 2)) := by
          gcongr
          exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
      _ = _ := by ring

end SeibergWitten.DiscSurface
