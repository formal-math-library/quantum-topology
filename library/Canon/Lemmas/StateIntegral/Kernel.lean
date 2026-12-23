import Canon.StateIntegral.Dilogarithm
import Canon.Lemmas.Analysis.StripResidue
import Canon.Lemmas.StateIntegral.SinhPairIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The integrand of Faddeev's quantum dilogarithm

Bounds for the kernel whose line integral is the logarithm of `Complex.faddeevPhi`, its
integrability along horizontal lines, and the holomorphy of the quantum dilogarithm on its strip.
-/

open MeasureTheory Filter Topology
open scoped Real

noncomputable section

namespace StateIntegral

/-- The integrand of the logarithm of the quantum dilogarithm, as a function of `z` and `w`. -/
def phiKernel (b : ℝ) (z w : ℂ) : ℂ :=
  Complex.exp (-2 * Complex.I * z * w) / (4 * Complex.sinh (b * w) * Complex.sinh (w / b) * w)

/-- The squared absolute value of the complex hyperbolic sine. -/
theorem norm_sinh_sq (w : ℂ) :
    ‖Complex.sinh w‖ ^ 2 = Real.sinh w.re ^ 2 + Real.sin w.im ^ 2 := by
  have h' : ∀ u v : ℝ, Complex.sinh (u + v * Complex.I) =
      ⟨Real.sinh u * Real.cos v, Real.cosh u * Real.sin v⟩ := fun u v => by
    apply Complex.ext <;>
      simp [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
        ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  have h := h' w.re w.im
  rw [Complex.re_add_im] at h
  rw [h, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
  nlinarith [Real.cosh_sq w.re, Real.sin_sq_add_cos_sq w.im]

/-- The hyperbolic sine grows exponentially off the lines where it has zeros. -/
theorem abs_sin_im_mul_exp_le_norm_sinh (w : ℂ) :
    |Real.sin w.im| * Real.exp |w.re| / 2 ≤ ‖Complex.sinh w‖ := by
  have h1 : Real.exp |w.re| / 2 ≤ Real.cosh w.re := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.exp_pos (-|w.re|)
    linarith
  have h2 : |Real.sin w.im| * Real.cosh w.re ≤ ‖Complex.sinh w‖ := by
    refine (pow_le_pow_iff_left₀ (mul_nonneg (abs_nonneg _) (Real.cosh_pos _).le) (norm_nonneg _)
      two_ne_zero).1 ?_
    rw [norm_sinh_sq, mul_pow, sq_abs, Real.cosh_sq]
    nlinarith [Real.sin_sq_le_one w.im, sq_nonneg (Real.sinh w.re)]
  calc |Real.sin w.im| * Real.exp |w.re| / 2 = |Real.sin w.im| * (Real.exp |w.re| / 2) := by ring
    _ ≤ |Real.sin w.im| * Real.cosh w.re := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ _ := h2

/-- The real part of the exponent of the kernel. -/
theorem re_exponent (z w : ℂ) :
    (-2 * Complex.I * z * w).re = 2 * (z.re * w.im + z.im * w.re) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- A line `Im w = c` in the strip between the pole at the origin and the next poles. -/
def IsPhiHeight (b c : ℝ) : Prop :=
  c ≠ 0 ∧ |c| * b < π ∧ |c| / b < π

/-- The default height is an admissible height. -/
theorem isPhiHeight_default {b : ℝ} (hb : 0 < b) : IsPhiHeight b (π * min b b⁻¹ / 2) := by
  have hm : 0 < min b b⁻¹ := lt_min hb (inv_pos.2 hb)
  have h0 : 0 < π * min b b⁻¹ / 2 := by positivity
  refine ⟨h0.ne', ?_, ?_⟩ <;> rw [abs_of_pos h0]
  · have : min b b⁻¹ * b ≤ 1 := by
      calc min b b⁻¹ * b ≤ b⁻¹ * b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le
        _ = 1 := inv_mul_cancel₀ hb.ne'
    nlinarith [Real.pi_pos]
  · rw [div_lt_iff₀ hb]
    nlinarith [Real.pi_pos, min_le_left b b⁻¹]

/-- Admissible heights are closed under negation. -/
theorem IsPhiHeight.neg {b c : ℝ} (h : IsPhiHeight b c) : IsPhiHeight b (-c) :=
  ⟨neg_ne_zero.2 h.1, by rw [abs_neg]; exact h.2.1, by rw [abs_neg]; exact h.2.2⟩

/-- The sine of a non-zero number of absolute value less than `π` is non-zero. -/
theorem sin_abs_pos {x : ℝ} (h0 : x ≠ 0) (h1 : |x| < π) : 0 < |Real.sin x| := by
  rw [abs_pos]
  exact (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 h1).1 (abs_lt.1 h1).2).not.2 h0

/-- The kernel decays exponentially along an admissible line. -/
theorem norm_phiKernel_le {b c : ℝ} (hb : 0 < b) (hc : IsPhiHeight b c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : ℂ) (t : ℝ), ‖phiKernel b z (t + c * Complex.I)‖ ≤
      K * Real.exp (2 * z.re * c) * Real.exp (-(b + b⁻¹ - 2 * |z.im|) * |t|) := by
  have s1 : 0 < |Real.sin (b * c)| :=
    sin_abs_pos (mul_ne_zero hb.ne' hc.1) (by rw [abs_mul, abs_of_pos hb, mul_comm]; exact hc.2.1)
  have s2 : 0 < |Real.sin (c / b)| :=
    sin_abs_pos (div_ne_zero hc.1 hb.ne') (by rw [abs_div, abs_of_pos hb]; exact hc.2.2)
  have s3 : 0 < |c| := abs_pos.2 hc.1
  refine ⟨(|Real.sin (b * c)| * |Real.sin (c / b)| * |c|)⁻¹, by positivity, fun z t => ?_⟩
  set w : ℂ := t + c * Complex.I
  have d1 : |Real.sin (b * c)| * Real.exp (b * |t|) / 2 ≤ ‖Complex.sinh (b * w)‖ := by
    have := abs_sin_im_mul_exp_le_norm_sinh (b * w)
    simpa [w, abs_mul, abs_of_pos hb] using this
  have d2 : |Real.sin (c / b)| * Real.exp (|t| / b) / 2 ≤ ‖Complex.sinh (w / b)‖ := by
    have := abs_sin_im_mul_exp_le_norm_sinh (w / b)
    simpa [w, Complex.div_ofReal_re, Complex.div_ofReal_im, abs_div, abs_of_pos hb] using this
  have d3 : |c| ≤ ‖w‖ := by simpa [w] using Complex.abs_im_le_norm w
  set D : ℝ := |Real.sin (b * c)| * |Real.sin (c / b)| * |c| * Real.exp ((b + b⁻¹) * |t|)
  have hD : D ≤ ‖4 * Complex.sinh (b * w) * Complex.sinh (w / b) * w‖ := by
    simp only [norm_mul, RCLike.norm_ofNat]
    calc D = 4 * (|Real.sin (b * c)| * Real.exp (b * |t|) / 2) *
          (|Real.sin (c / b)| * Real.exp (|t| / b) / 2) * |c| := by
          simp only [D, add_mul, Real.exp_add, div_eq_inv_mul]; ring
      _ ≤ _ := by gcongr
  rw [phiKernel, norm_div, Complex.norm_exp, re_exponent]
  have hw : w.re = t ∧ w.im = c := by simp [w]
  rw [hw.1, hw.2]
  refine (div_le_div₀ (Real.exp_pos _).le
    (Real.exp_le_exp.2 (?_ : _ ≤ 2 * z.re * c + 2 * |z.im| * |t|)) (by positivity) hD).trans
    (le_of_eq ?_)
  · nlinarith [le_abs_self (z.im * t), abs_mul z.im t]
  · have e : -(b + b⁻¹ - 2 * |z.im|) * |t| = 2 * |z.im| * |t| - (b + b⁻¹) * |t| := by ring
    rw [e, Real.exp_sub, Real.exp_add]
    simp only [D]
    field_simp

/-- The denominator of the kernel does not vanish on an admissible line. -/
theorem phiKernel_denom_ne_zero {b c : ℝ} (hb : 0 < b) (hc : IsPhiHeight b c) (t : ℝ) :
    4 * Complex.sinh (b * (t + c * Complex.I)) * Complex.sinh ((t + c * Complex.I) / b) *
      (t + c * Complex.I) ≠ 0 := by
  have hs : ∀ v : ℂ, v.im ≠ 0 → |v.im| < π → Complex.sinh v ≠ 0 := fun v h0 h1 h => by
    have := abs_sin_im_mul_exp_le_norm_sinh v
    rw [h, norm_zero] at this
    nlinarith [sin_abs_pos h0 h1, Real.exp_pos |v.re|]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hs _ ?_ ?_)) (hs _ ?_ ?_)) ?_
  · simp [hc.1, hb.ne']
  · simpa [abs_mul, abs_of_pos hb, mul_comm] using hc.2.1
  · simp [Complex.div_ofReal_im, hc.1, hb.ne']
  · simpa [Complex.div_ofReal_im, abs_div, abs_of_pos hb] using hc.2.2
  · exact fun h => hc.1 (by simpa using congrArg Complex.im h)

/-- The kernel is continuous along an admissible line. -/
theorem continuous_phiKernel {b c : ℝ} (hb : 0 < b) (hc : IsPhiHeight b c) (z : ℂ) :
    Continuous fun t : ℝ => phiKernel b z (t + c * Complex.I) :=
  Continuous.div (by fun_prop) (by fun_prop) (phiKernel_denom_ne_zero hb hc)

/-- A two-sided decaying exponential is integrable. -/
theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable fun t : ℝ => Real.exp (-a * |t|) := by
  have h := (integrable_of_norm_le_exp_neg_abs
    (g := fun t : ℝ => ((Real.exp (-a * |t|) : ℝ) : ℂ)) (by fun_prop) (C := 1) ha
    fun t _ => le_of_eq (by rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, one_mul])).norm
  simpa only [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] using h

/-- The kernel is integrable along an admissible line for an argument in the strip. -/
theorem integrable_phiKernel {b c : ℝ} (hb : 0 < b) (hc : IsPhiHeight b c) {z : ℂ}
    (hz : |z.im| < (b + b⁻¹) / 2) :
    Integrable fun t : ℝ => phiKernel b z (t + c * Complex.I) := by
  obtain ⟨K, -, hK⟩ := norm_phiKernel_le hb hc
  exact ((integrable_exp_neg_mul_abs (by linarith : 0 < b + b⁻¹ - 2 * |z.im|)).const_mul _).mono'
    (continuous_phiKernel hb hc z).aestronglyMeasurable (Eventually.of_forall fun t => hK z t)

/-- In the strip Faddeev's function is the exponential of the integral of the kernel. -/
theorem faddeevPhi_eq {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < (b + b⁻¹) / 2) :
    Complex.faddeevPhi b z =
      Complex.exp (∫ t : ℝ, phiKernel b z (t + (π * min b b⁻¹ / 2 : ℝ) * Complex.I)) := by
  simp only [Complex.faddeevPhi, phiKernel, abs_of_pos hb]
  rw [if_pos ⟨hb, hz⟩]

/-- Faddeev's function does not vanish in the strip. -/
theorem faddeevPhi_ne_zero {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < (b + b⁻¹) / 2) :
    Complex.faddeevPhi b z ≠ 0 := by
  rw [faddeevPhi_eq hb hz]
  exact Complex.exp_ne_zero _

/-- The real hyperbolic sine is at least a quarter of the exponential for arguments at least one. -/
theorem quarter_exp_le_sinh {u : ℝ} (hu : 1 ≤ u) : Real.exp u / 4 ≤ Real.sinh u := by
  have h1 : 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  rw [Real.sinh_eq]
  nlinarith [Real.exp_pos (-u)]

/-- Far from the imaginary axis the kernel decays uniformly on horizontal strips. -/
theorem norm_phiKernel_le_of_one_le {b Y : ℝ} (hb : 0 < b) (z : ℂ) {w : ℂ} (hy : |w.im| ≤ Y)
    (h1 : 1 ≤ b * |w.re|) (h2 : 1 ≤ |w.re| / b) (h3 : 1 ≤ |w.re|) :
    ‖phiKernel b z w‖ ≤
      4 * Real.exp (2 * |z.re| * Y) * Real.exp (-(b + b⁻¹ - 2 * |z.im|) * |w.re|) := by
  have d1 : Real.exp (b * |w.re|) / 4 ≤ ‖Complex.sinh (b * w)‖ := by
    refine (quarter_exp_le_sinh h1).trans (le_trans (le_of_eq ?_) (abs_sinh_re_le_norm_sinh _))
    rw [Real.abs_sinh, Complex.re_ofReal_mul, abs_mul, abs_of_pos hb]
  have d2 : Real.exp (|w.re| / b) / 4 ≤ ‖Complex.sinh (w / b)‖ := by
    refine (quarter_exp_le_sinh h2).trans (le_trans (le_of_eq ?_) (abs_sinh_re_le_norm_sinh _))
    rw [Real.abs_sinh, Complex.div_ofReal_re, abs_div, abs_of_pos hb]
  have d3 : 1 ≤ ‖w‖ := h3.trans (Complex.abs_re_le_norm w)
  have hD : Real.exp ((b + b⁻¹) * |w.re|) / 4 ≤
      ‖4 * Complex.sinh (b * w) * Complex.sinh (w / b) * w‖ := by
    simp only [norm_mul, RCLike.norm_ofNat]
    calc Real.exp ((b + b⁻¹) * |w.re|) / 4
        = 4 * (Real.exp (b * |w.re|) / 4) * (Real.exp (|w.re| / b) / 4) * 1 := by
          rw [add_mul, Real.exp_add, div_eq_inv_mul |w.re| b]; ring
      _ ≤ _ := by gcongr
  rw [phiKernel, norm_div, Complex.norm_exp, re_exponent]
  refine (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2
    (?_ : _ ≤ 2 * |z.re| * Y + 2 * |z.im| * |w.re|)) (by positivity) hD).trans (le_of_eq ?_)
  · nlinarith [le_abs_self (z.re * w.im), abs_mul z.re w.im, le_abs_self (z.im * w.re),
      abs_mul z.im w.re, mul_le_mul_of_nonneg_left hy (abs_nonneg z.re)]
  · have e : -(b + b⁻¹ - 2 * |z.im|) * |w.re| =
        2 * |z.im| * |w.re| - (b + b⁻¹) * |w.re| := by ring
    rw [e, Real.exp_sub, Real.exp_add]
    ring

/-- The hyperbolic sine vanishes only at zero for imaginary part less than `π` in absolute value. -/
theorem sinh_ne_zero_of_abs_im_lt {v : ℂ} (hv : v ≠ 0) (h : |v.im| < π) :
    Complex.sinh v ≠ 0 := fun h0 => by
  have h' := norm_sinh_sq v
  rw [h0, norm_zero] at h'
  obtain ⟨hre, him⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1
    (by simpa using h'.symm : Real.sinh v.re ^ 2 + Real.sin v.im ^ 2 = 0)
  refine hv (Complex.ext ?_ ?_)
  · simpa using hre
  · exact (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 h).1 (abs_lt.1 h).2).1 (by simpa using him)

/-- The kernel is differentiable away from its poles near the real axis. -/
theorem differentiableAt_phiKernel {b : ℝ} (hb : 0 < b) (z : ℂ) {w : ℂ} (hw : w ≠ 0)
    (h1 : |w.im| * b < π) (h2 : |w.im| / b < π) : DifferentiableAt ℂ (phiKernel b z) w := by
  have hs : Complex.sinh (b * w) ≠ 0 := sinh_ne_zero_of_abs_im_lt
    (mul_ne_zero (by exact_mod_cast hb.ne') hw)
    (by simpa [abs_mul, abs_of_pos hb, mul_comm] using h1)
  have ht : Complex.sinh (w / b) ≠ 0 := sinh_ne_zero_of_abs_im_lt
    (div_ne_zero hw (by exact_mod_cast hb.ne'))
    (by simpa [Complex.div_ofReal_im, abs_div, abs_of_pos hb] using h2)
  unfold phiKernel
  fun_prop (disch := simp [hs, ht, hw])

/-- The bound at the two ends of a horizontal strip in which the kernel is holomorphic. -/
theorem exists_tendsto_bound_phiKernel {b : ℝ} (hb : 0 < b) {z : ℂ}
    (hz : |z.im| < (b + b⁻¹) / 2) (Y : ℝ) :
    ∃ B : ℝ → ℝ, Tendsto B atTop (𝓝 0) ∧ ∀ᶠ R : ℝ in atTop, ∀ y : ℝ, |y| ≤ Y →
      ‖phiKernel b z (R + y * Complex.I)‖ ≤ B R ∧
        ‖phiKernel b z (-R + y * Complex.I)‖ ≤ B R := by
  set δ : ℝ := b + b⁻¹ - 2 * |z.im| with hδ
  have hδ0 : 0 < δ := by linarith
  refine ⟨fun R => 4 * Real.exp (2 * |z.re| * Y) * Real.exp (-δ * R), ?_, ?_⟩
  · simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ0))).const_mul
      (4 * Real.exp (2 * |z.re| * Y))
  · filter_upwards [eventually_ge_atTop (max 1 (max b b⁻¹))] with R hR y hy
    obtain ⟨hR1, hR2⟩ := max_le_iff.1 hR
    obtain ⟨hR3, hR4⟩ := max_le_iff.1 hR2
    have hb1 : 1 ≤ b * R := by
      calc (1 : ℝ) = b * b⁻¹ := (mul_inv_cancel₀ hb.ne').symm
        _ ≤ b * R := mul_le_mul_of_nonneg_left hR4 hb.le
    have key : ∀ w : ℂ, |w.re| = R → w.im = y → ‖phiKernel b z w‖ ≤
        4 * Real.exp (2 * |z.re| * Y) * Real.exp (-δ * R) := fun w hre him => by
      have := norm_phiKernel_le_of_one_le hb z (w := w) (Y := Y) (by rw [him]; exact hy)
        (by rw [hre]; exact hb1) (by rw [hre, le_div_iff₀ hb]; linarith) (by rw [hre]; exact hR1)
      rwa [hre] at this
    have hR0 : 0 ≤ R := by linarith
    exact ⟨key _ (by simp [abs_of_nonneg hR0]) (by simp),
      key _ (by simp [abs_of_nonneg hR0]) (by simp)⟩

/-- Two admissible positive heights give the same integral of the kernel. -/
theorem integral_phiKernel_height_eq_of_lt {b c c' : ℝ} (hb : 0 < b) (hc : 0 < c) (hcc : c < c')
    (h' : IsPhiHeight b c') {z : ℂ} (hz : |z.im| < (b + b⁻¹) / 2) :
    ∫ t : ℝ, phiKernel b z (t + c * Complex.I) = ∫ t : ℝ, phiKernel b z (t + c' * Complex.I) := by
  obtain ⟨-, h1, h2⟩ := h'
  rw [abs_of_pos (hc.trans hcc)] at h1 h2
  have hi : IsPhiHeight b c := ⟨hc.ne',
    lt_of_le_of_lt (by rw [abs_of_pos hc]; gcongr) h1,
    lt_of_le_of_lt (by rw [abs_of_pos hc]; gcongr) h2⟩
  have hi' : IsPhiHeight b c' := ⟨(hc.trans hcc).ne', by rwa [abs_of_pos (hc.trans hcc)],
    by rwa [abs_of_pos (hc.trans hcc)]⟩
  obtain ⟨B, hB, hbd⟩ := exists_tendsto_bound_phiKernel hb hz c'
  have h := Complex.integral_lineDiff_eq_sum_residues (f := phiKernel b z) (S := ∅)
    (c := fun _ => 0) (d := fun _ => 0) hcc (by simp) (fun w hw _ => by
      refine differentiableAt_phiKernel hb z (fun h0 => ?_) ?_ ?_
      · have := hw.1
        rw [h0, Complex.zero_im] at this
        linarith
      · exact lt_of_le_of_lt (by rw [abs_of_pos (hc.trans_le hw.1)]; gcongr; exact hw.2) h1
      · exact lt_of_le_of_lt (by rw [abs_of_pos (hc.trans_le hw.1)]; gcongr; exact hw.2) h2)
    (by simp) (integrable_phiKernel hb hi hz) (integrable_phiKernel hb hi' hz) hB
    (hbd.mono fun R hR y hy => hR y (abs_le.2 ⟨by linarith [hy.1], hy.2⟩))
  simpa [sub_eq_zero] using h

/-- The line integral does not depend on a height above the origin. -/
theorem integral_phiKernel_height_eq {b c c' : ℝ} (hb : 0 < b) (hc : IsPhiHeight b c) (h0 : 0 < c)
    (hc' : IsPhiHeight b c') (h0' : 0 < c') {z : ℂ} (hz : |z.im| < (b + b⁻¹) / 2) :
    ∫ t : ℝ, phiKernel b z (t + c * Complex.I) = ∫ t : ℝ, phiKernel b z (t + c' * Complex.I) := by
  rcases lt_trichotomy c c' with h | rfl | h
  · exact integral_phiKernel_height_eq_of_lt hb h0 h hc' hz
  · rfl
  · exact (integral_phiKernel_height_eq_of_lt hb h0' h hc hz).symm

/-- Any admissible positive height computes Faddeev's function in the strip. -/
theorem faddeevPhi_eq_of_height {b c : ℝ} (hb : 0 < b) (hc : IsPhiHeight b c) (h0 : 0 < c) {z : ℂ}
    (hz : |z.im| < (b + b⁻¹) / 2) :
    Complex.faddeevPhi b z = Complex.exp (∫ t : ℝ, phiKernel b z (t + c * Complex.I)) := by
  have hm : 0 < π * min b b⁻¹ / 2 := by
    have : 0 < min b b⁻¹ := lt_min hb (inv_pos.2 hb)
    positivity
  rw [faddeevPhi_eq hb hz,
    integral_phiKernel_height_eq hb (isPhiHeight_default hb) hm hc h0 hz]

/-- The strip of the integral formula is open. -/
theorem isOpen_phiStrip (b : ℝ) : IsOpen {z : ℂ | |z.im| < (b + b⁻¹) / 2} :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

/-- The line integral of the kernel is holomorphic on the strip, with derivative the integral of
the derivative of the kernel. -/
theorem hasDerivAt_integral_phiKernel {b c : ℝ} (hb : 0 < b) (hc : IsPhiHeight b c) {z₀ : ℂ}
    (hz : |z₀.im| < (b + b⁻¹) / 2) :
    HasDerivAt (fun z => ∫ t : ℝ, phiKernel b z (t + c * Complex.I))
      (-Complex.I / 2 * ∫ t : ℝ, Complex.exp (-2 * Complex.I * z₀ * (t + c * Complex.I)) /
        (Complex.sinh (b * (t + c * Complex.I)) * Complex.sinh ((t + c * Complex.I) / b))) z₀ := by
  obtain ⟨K, hK0, hK⟩ := norm_phiKernel_le hb hc
  set δ : ℝ := (b + b⁻¹ - 2 * |z₀.im|) / 4 with hδ
  have hδ0 : 0 < δ := by linarith
  set C : ℝ := 2 * (|c| + δ⁻¹) * K * Real.exp (2 * (|z₀.re| + δ) * |c|) with hC
  have hw0 : ∀ t : ℝ, (t : ℂ) + c * Complex.I ≠ 0 := fun t h =>
    hc.1 (by simpa using congrArg Complex.im h)
  have e : (fun t : ℝ => -Complex.I / 2 *
      (Complex.exp (-2 * Complex.I * z₀ * (t + c * Complex.I)) /
        (Complex.sinh (b * (t + c * Complex.I)) * Complex.sinh ((t + c * Complex.I) / b)))) =
      fun t : ℝ => -2 * Complex.I * (t + c * Complex.I) * phiKernel b z₀ (t + c * Complex.I) := by
    funext t
    simp only [phiKernel]
    have hw := hw0 t
    generalize (t : ℂ) + c * Complex.I = w at hw ⊢
    generalize Complex.sinh (b * w) = σ
    generalize Complex.sinh (w / b) = τ
    field_simp
    ring
  rw [← integral_const_mul, e]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ0)
    (F' := fun z t =>
      -2 * Complex.I * (t + c * Complex.I) * phiKernel b z (t + c * Complex.I))
    (bound := fun t => C * Real.exp (-δ * |t|))
    (Eventually.of_forall fun z => (continuous_phiKernel hb hc z).aestronglyMeasurable)
    (integrable_phiKernel hb hc hz)
    (Continuous.aestronglyMeasurable ((by fun_prop : Continuous fun t : ℝ =>
      -2 * Complex.I * ((t : ℂ) + c * Complex.I)).mul (continuous_phiKernel hb hc z₀)))
    (Eventually.of_forall fun t z hzs => ?_)
    ((integrable_exp_neg_mul_abs hδ0).const_mul C)
    (Eventually.of_forall fun t z _ => ?_)).2
  · have hd : ‖z - z₀‖ < δ := mem_ball_iff_norm.1 hzs
    have hre : |z.re| ≤ |z₀.re| + δ := by
      have := (Complex.abs_re_le_norm (z - z₀)).trans hd.le
      rw [Complex.sub_re] at this
      linarith [abs_sub_abs_le_abs_sub z.re z₀.re]
    have him : |z.im| ≤ |z₀.im| + δ := by
      have := (Complex.abs_im_le_norm (z - z₀)).trans hd.le
      rw [Complex.sub_im] at this
      linarith [abs_sub_abs_le_abs_sub z.im z₀.im]
    have hw : ‖(t : ℂ) + c * Complex.I‖ ≤ (|c| + δ⁻¹) * Real.exp (δ * |t|) := by
      have h1 : |t| ≤ δ⁻¹ * Real.exp (δ * |t|) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hδ0]
        linarith [Real.add_one_le_exp (δ * |t|)]
      have h2 : |c| ≤ |c| * Real.exp (δ * |t|) :=
        le_mul_of_one_le_right (abs_nonneg c) (Real.one_le_exp (by positivity))
      calc ‖(t : ℂ) + c * Complex.I‖ ≤ |t| + |c| := by
            refine (norm_add_le _ _).trans ?_
            simp
        _ ≤ _ := by linarith
    have hexp : Real.exp (2 * z.re * c) ≤ Real.exp (2 * (|z₀.re| + δ) * |c|) := by
      refine Real.exp_le_exp.2 ?_
      nlinarith [le_abs_self (z.re * c), abs_mul z.re c, abs_nonneg c]
    have hdec : Real.exp (-(b + b⁻¹ - 2 * |z.im|) * |t|) ≤ Real.exp (-(2 * δ) * |t|) := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (abs_nonneg t))
      linarith
    calc ‖-2 * Complex.I * (t + c * Complex.I) * phiKernel b z (t + c * Complex.I)‖
        = 2 * ‖(t : ℂ) + c * Complex.I‖ * ‖phiKernel b z (t + c * Complex.I)‖ := by simp
      _ ≤ 2 * ((|c| + δ⁻¹) * Real.exp (δ * |t|)) * (K * Real.exp (2 * (|z₀.re| + δ) * |c|) *
            Real.exp (-(2 * δ) * |t|)) := by
          gcongr
          exact (hK z t).trans (by gcongr)
      _ = C * Real.exp (-δ * |t|) := by
          have : Real.exp (-δ * |t|) = Real.exp (δ * |t|) * Real.exp (-(2 * δ) * |t|) := by
            rw [← Real.exp_add]; ring_nf
          rw [this, hC]; ring
  · have h : HasDerivAt (fun z : ℂ => -2 * Complex.I * z * (t + c * Complex.I))
        (-2 * Complex.I * (t + c * Complex.I)) z := by
      simpa using ((hasDerivAt_id z).const_mul (-2 * Complex.I)).mul_const
        ((t : ℂ) + c * Complex.I)
    refine (h.cexp.div_const _).congr_deriv ?_
    simp only [phiKernel]
    ring

/-- Faddeev's function is differentiable in the strip. -/
theorem differentiableAt_faddeevPhi {b : ℝ} (hb : 0 < b) {z₀ : ℂ}
    (hz : |z₀.im| < (b + b⁻¹) / 2) : DifferentiableAt ℂ (Complex.faddeevPhi b) z₀ := by
  refine (hasDerivAt_integral_phiKernel hb (isPhiHeight_default hb) hz).differentiableAt.cexp
    |>.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_phiStrip b).mem_nhds hz] with z hz using faddeevPhi_eq hb hz

end StateIntegral
