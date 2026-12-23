import Canon.Other.Proofs.Lemmas.Analysis.StripShift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Faddeev's integral for the quantum dilogarithm at a root of unity

For a level `N` the function `qdilog N`, an integral along a horizontal line, is holomorphic on
the strip `0 < Re t < 1` and satisfies
`qdilog N (t - 1/(2N)) - qdilog N (t + 1/(2N)) = log (1 - exp (2 π i t))`. It interpolates the
finite products `(q)_m` at `q = exp (2 π i / N)` and is `N` times the classical function
`dilog`, up to `O(1/N)`.

## Main results

* `Canon.QuantumDilog.logIntegral_eq`
* `Canon.QuantumDilog.qdilog_sub`
* `Canon.QuantumDilog.prod_one_sub_eq`
* `Canon.QuantumDilog.norm_qdilog_sub_le`
-/

noncomputable section

open Complex MeasureTheory Filter Topology

namespace Canon.QuantumDilog

/-- The point `s + i π / 2` of the contour. -/
def contour (s : ℝ) : ℂ := s + Real.pi / 2 * I

/-- The integral of `exp ((2 t - 1) x) h` along the contour. -/
def sechIntegral (h : ℝ → ℂ) (t : ℂ) : ℂ := ∫ s : ℝ, exp ((2 * t - 1) * contour s) * h s

/-- The weight of Faddeev's integral of level `N`. -/
def qdilogWeight (N : ℕ) (s : ℝ) : ℂ :=
  (4 * contour s * sinh (contour s) * sinh (contour s / N))⁻¹

/-- The weight of the classical limit. -/
def dilogWeight (s : ℝ) : ℂ := (4 * contour s ^ 2 * sinh (contour s))⁻¹

/-- The weight of the integral form of the logarithm. -/
def logWeight (s : ℝ) : ℂ := -(2 * contour s * sinh (contour s))⁻¹

/-- Faddeev's quantum dilogarithm of level `N`, on the strip `0 < Re t < 1`. -/
def qdilog (N : ℕ) (t : ℂ) : ℂ := sechIntegral (qdilogWeight N) t

/-- The classical dilogarithm, in the normalisation that arises from `qdilog`. -/
def dilog (t : ℂ) : ℂ := sechIntegral dilogWeight t

/-- The contour avoids the origin. -/
theorem contour_ne_zero (s : ℝ) : contour s ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp [contour, Real.pi_ne_zero] at this

/-- The length of a point of the contour. -/
theorem norm_contour_le (s : ℝ) : ‖contour s‖ ≤ |s| + 2 := by
  refine (norm_add_le _ _).trans ?_
  simp [abs_of_pos Real.pi_pos]
  linarith [Real.pi_lt_d2]

/-- A point of the contour is at distance at least `1` from the origin. -/
theorem one_le_norm_contour (s : ℝ) : 1 ≤ ‖contour s‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp [contour, abs_of_pos (half_pos Real.pi_pos)]
  linarith [Real.pi_gt_three]

/-- On the contour the hyperbolic sine is `i cosh s`. -/
theorem sinh_contour (s : ℝ) : sinh (contour s) = I * (Real.cosh s : ℝ) := by
  rw [contour, sinh_add, sinh_mul_I, cosh_mul_I, cos_pi_div_two, sin_pi_div_two, ofReal_cosh]
  ring

/-- The hyperbolic cosine of a real number is nonzero. -/
theorem cosh_ofReal_ne_zero (s : ℝ) : cosh (s : ℂ) ≠ 0 := by
  rw [← ofReal_cosh]
  exact ofReal_ne_zero.2 (Real.cosh_pos s).ne'

/-- The imaginary part bounds the hyperbolic sine from below. -/
theorem abs_sin_im_le_norm_sinh (w : ℂ) : |Real.sin w.im| ≤ ‖sinh w‖ := by
  have h : (sinh w).im = Real.cosh w.re * Real.sin w.im := by
    conv_lhs => rw [← re_add_im w, sinh_add, sinh_mul_I, cosh_mul_I]
    simp [← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [h, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _)
    ((Real.one_le_cosh _).trans (le_abs_self _))

/-- The divided hyperbolic sine is bounded below by the reciprocal of the level. -/
theorem inv_le_norm_sinh_contour_div {N : ℕ} (hN : 0 < N) (s : ℝ) :
    (N : ℝ)⁻¹ ≤ ‖sinh (contour s / N)‖ := by
  refine le_trans ?_ (abs_sin_im_le_norm_sinh _)
  have e : (contour s / N).im = Real.pi / 2 / N := by simp [contour, Complex.div_natCast_im]
  have h1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have h := Real.mul_le_sin (x := Real.pi / 2 / N) (by positivity)
    (div_le_self (by positivity) h1)
  rw [e]
  refine le_trans (le_of_eq ?_) (h.trans (le_abs_self _))
  field_simp

/-- The exponential of minus the absolute value is integrable. -/
theorem integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable fun s : ℝ => Real.exp (-(c * |s|)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic hc 0).congr_fun (fun s hs => ?_) measurableSet_Iic
    rw [Set.mem_Iic] at hs
    simp only [abs_of_nonpos hs]
    ring_nf
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) 0).congr_fun (fun s hs => ?_)
      measurableSet_Ioi
    rw [Set.mem_Ioi] at hs
    simp only [abs_of_pos hs]
    ring_nf

/-- The modulus of the exponential factor. -/
theorem norm_exp_contour (t : ℂ) (s : ℝ) :
    ‖exp ((2 * t - 1) * contour s)‖ = Real.exp ((2 * t.re - 1) * s - Real.pi * t.im) := by
  rw [norm_exp]
  congr 1
  simp [contour]
  ring

/-- The bound of the integrand on a closed strip inside `0 < Re t < 1`. -/
theorem norm_integrand_le {h : ℝ → ℂ} {C : ℝ} (hC : ∀ s, ‖h s‖ ≤ C / Real.cosh s) {δ B : ℝ}
    {t : ℂ} (hre : δ ≤ t.re) (hre' : t.re ≤ 1 - δ) (him : -B ≤ t.im) (s : ℝ) :
    ‖exp ((2 * t - 1) * contour s) * h s‖ ≤
      2 * C * Real.exp (Real.pi * B) * Real.exp (-(2 * δ * |s|)) := by
  have hcosh : Real.exp |s| / 2 ≤ Real.cosh s := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_pos (-|s|)]
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0)
    simpa using this
  rw [norm_mul, norm_exp_contour]
  have h1 : (2 * t.re - 1) * s ≤ (1 - 2 * δ) * |s| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg s)
  calc Real.exp ((2 * t.re - 1) * s - Real.pi * t.im) * ‖h s‖
      ≤ Real.exp ((1 - 2 * δ) * |s| + Real.pi * B) * (C / (Real.exp |s| / 2)) := by
        refine mul_le_mul (Real.exp_le_exp.2 ?_) ((hC s).trans ?_) (norm_nonneg _)
          (Real.exp_pos _).le
        · have := mul_le_mul_of_nonneg_left him Real.pi_pos.le
          linarith
        · exact div_le_div_of_nonneg_left hC0 (by positivity) hcosh
    _ = _ := by
        rw [show (1 - 2 * δ) * |s| + Real.pi * B = Real.pi * B + |s| + -(2 * δ * |s|) by ring,
          Real.exp_add, Real.exp_add]
        field_simp

variable {h : ℝ → ℂ} {C : ℝ}

/-- The integral converges on the strip. -/
theorem integrable_integrand (hc : Continuous h) (hC : ∀ s, ‖h s‖ ≤ C / Real.cosh s) {t : ℂ}
    (ht : 0 < t.re) (ht' : t.re < 1) :
    Integrable fun s : ℝ => exp ((2 * t - 1) * contour s) * h s := by
  set δ := min t.re (1 - t.re)
  have hδ : 0 < δ := lt_min ht (by linarith)
  refine Integrable.mono' ((integrable_exp_neg_mul_abs (show 0 < 2 * δ by linarith)).const_mul
      (2 * C * Real.exp (Real.pi * -t.im))) (by unfold contour; fun_prop)
    (Eventually.of_forall fun s => norm_integrand_le hC (min_le_left _ _)
      (by linarith [min_le_right t.re (1 - t.re)]) (by simp) s)

/-- Differentiation multiplies the weight by `2 x`. -/
theorem hasDerivAt_sechIntegral (hc : Continuous h) (hC : ∀ s, ‖h s‖ ≤ C / Real.cosh s) {t : ℂ}
    (ht : 0 < t.re) (ht' : t.re < 1) :
    HasDerivAt (sechIntegral h) (sechIntegral (fun s => 2 * contour s * h s) t) t := by
  set δ := min t.re (1 - t.re) / 2 with hδdef
  have hδ : 0 < δ := half_pos (lt_min ht (by linarith))
  have h1 := min_le_left t.re (1 - t.re)
  have h2 := min_le_right t.re (1 - t.re)
  set B := |t.im| + δ
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w s => exp ((2 * w - 1) * contour s) * h s)
    (F' := fun w s => exp ((2 * w - 1) * contour s) * (2 * contour s * h s))
    (bound := fun s => 4 * (2 / δ + 1) * C * Real.exp (Real.pi * B) * Real.exp (-(δ * |s|)) * 2)
    (Metric.ball_mem_nhds t hδ)
    (Eventually.of_forall fun w => by unfold contour; fun_prop) (integrable_integrand hc hC ht ht')
    (by unfold contour; fun_prop) ?_ (((integrable_exp_neg_mul_abs hδ).const_mul _).mul_const 2)
    ?_).2
  · refine Eventually.of_forall fun s w hw => ?_
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hr := abs_le.1 ((Complex.abs_re_le_norm (w - t)).trans hw.le)
    have hi := abs_le.1 ((Complex.abs_im_le_norm (w - t)).trans hw.le)
    rw [sub_re] at hr
    rw [sub_im] at hi
    have hb := norm_integrand_le hC (δ := δ) (B := B) (t := w) (by linarith [hδdef])
      (by linarith [hδdef]) (by simp only [B]; linarith [neg_abs_le t.im]) s
    have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
    have hlin : |s| + 2 ≤ (2 / δ + 1) * 2 * Real.exp (δ * |s|) := by
      have h3 := Real.add_one_le_exp (δ * |s|)
      rw [show (2 / δ + 1) * 2 * Real.exp (δ * |s|) =
        (4 * Real.exp (δ * |s|)) / δ + 2 * Real.exp (δ * |s|) by ring]
      have h4 : |s| ≤ 4 * Real.exp (δ * |s|) / δ := by
        rw [le_div_iff₀ hδ]
        nlinarith [Real.exp_pos (δ * |s|)]
      linarith [Real.one_le_exp (show 0 ≤ δ * |s| by positivity)]
    calc ‖exp ((2 * w - 1) * contour s) * (2 * contour s * h s)‖
        = 2 * ‖contour s‖ * ‖exp ((2 * w - 1) * contour s) * h s‖ := by
          simp only [norm_mul, Complex.norm_two]; ring
      _ ≤ 2 * ((2 / δ + 1) * 2 * Real.exp (δ * |s|)) *
            (2 * C * Real.exp (Real.pi * B) * Real.exp (-(2 * δ * |s|))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ((norm_contour_le s).trans hlin) zero_le_two) hb
            (norm_nonneg _) (by positivity)
      _ = _ := by
          rw [show -(δ * |s|) = δ * |s| + -(2 * δ * |s|) by ring, Real.exp_add]
          ring
  · refine Eventually.of_forall fun s w _ => ?_
    refine (((((hasDerivAt_id w).const_mul (2 : ℂ)).sub_const 1).mul_const (contour
        s)).cexp.mul_const
      (h s)).congr_deriv ?_
    simp only [id, mul_one]
    ring

/-- The weight of Faddeev's integral is continuous and decays like `sech`. -/
theorem qdilogWeight_props {N : ℕ} (hN : 0 < N) :
    Continuous (qdilogWeight N) ∧ ∀ s, ‖qdilogWeight N s‖ ≤ (N : ℝ) / Real.cosh s := by
  have hne : ∀ s, 4 * contour s * sinh (contour s) * sinh (contour s / N) ≠ 0 := fun s => by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (contour_ne_zero s)) ?_) ?_
    · rw [sinh_contour]
      exact mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (Real.cosh_pos s).ne')
    · exact norm_pos_iff.1 ((inv_pos.2 (Nat.cast_pos.2 hN)).trans_le
        (inv_le_norm_sinh_contour_div hN s))
  refine ⟨Continuous.inv₀ (by unfold contour; fun_prop) hne, fun s => ?_⟩
  rw [qdilogWeight, norm_inv, norm_mul, norm_mul, norm_mul, sinh_contour, norm_mul, norm_I,
    one_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos s),
    show ‖(4 : ℂ)‖ = 4 by norm_num]
  rw [inv_le_iff_one_le_mul₀' (by
    have := (inv_pos.2 (Nat.cast_pos.2 hN : (0 : ℝ) < N)).trans_le (inv_le_norm_sinh_contour_div hN
        s)
    have := one_le_norm_contour s
    positivity)]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 := inv_le_norm_sinh_contour_div hN s
  have h2 := one_le_norm_contour s
  rw [inv_le_iff_one_le_mul₀ hN'] at h1
  have h3 := Real.cosh_pos s
  field_simp
  nlinarith

/-- The weight of the classical limit is continuous and decays like `sech`. -/
theorem dilogWeight_props : Continuous dilogWeight ∧ ∀ s, ‖dilogWeight s‖ ≤ 1 / Real.cosh s := by
  refine ⟨Continuous.inv₀ (by unfold contour; fun_prop) fun s => ?_, fun s => ?_⟩
  · rw [sinh_contour]
    simp [contour_ne_zero, cosh_ofReal_ne_zero]
  rw [dilogWeight, norm_inv, norm_mul, norm_mul, norm_pow, sinh_contour, norm_mul, norm_I,
    one_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos s),
    show ‖(4 : ℂ)‖ = 4 by norm_num, one_div]
  refine inv_anti₀ (Real.cosh_pos s) (le_mul_of_one_le_left (Real.cosh_pos s).le ?_)
  nlinarith [one_le_norm_contour s]

/-- The weight of the logarithm is continuous and decays like `sech`. -/
theorem logWeight_props : Continuous logWeight ∧ ∀ s, ‖logWeight s‖ ≤ 1 / Real.cosh s := by
  refine ⟨(Continuous.inv₀ (by unfold contour; fun_prop) fun s => ?_).neg, fun s => ?_⟩
  · rw [sinh_contour]
    simp [contour_ne_zero, cosh_ofReal_ne_zero]
  rw [logWeight, norm_neg, norm_inv, norm_mul, norm_mul, sinh_contour, norm_mul, norm_I,
    one_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos s), Complex.norm_two, one_div]
  exact inv_anti₀ (Real.cosh_pos s)
    (le_mul_of_one_le_left (Real.cosh_pos s).le (by linarith [one_le_norm_contour s]))

/-- The integral of the hyperbolic secant. -/
theorem integral_one_div_cosh : ∫ s : ℝ, 1 / Real.cosh s = Real.pi := by
  have hd : ∀ s : ℝ, HasDerivAt (fun x => 2 * Real.arctan (Real.exp x)) (1 / Real.cosh s) s := by
    intro s
    refine (((Real.hasDerivAt_exp s).arctan).const_mul 2).congr_deriv ?_
    rw [Real.cosh_eq, Real.exp_neg]
    have := Real.exp_pos s
    field_simp
    ring
  have hi : Integrable fun s : ℝ => 1 / Real.cosh s := by
    refine ((integrable_exp_neg_mul_abs one_pos).const_mul 2).mono'
      (Continuous.div continuous_const Real.continuous_cosh
        fun s => (Real.cosh_pos s).ne').aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_iff₀ (Real.cosh_pos s),
      ← Real.cosh_abs, Real.cosh_eq, one_mul, Real.exp_neg]
    have := Real.exp_pos |s|
    field_simp
    nlinarith
  have hbot : Tendsto (fun x => 2 * Real.arctan (Real.exp x)) atBot (𝓝 0) := by
    simpa using ((Real.continuous_arctan.tendsto 0).comp Real.tendsto_exp_atBot).const_mul 2
  have htop : Tendsto (fun x => 2 * Real.arctan (Real.exp x)) atTop (𝓝 Real.pi) := by
    have := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      Real.tendsto_exp_atTop).const_mul 2
    simpa [mul_div_cancel₀] using this
  rw [integral_of_hasDerivAt_of_tendsto hd hi hbot htop, sub_zero]

/-- The bilateral Laplace transform of the hyperbolic secant. -/
theorem integral_exp_mul_div_cosh {a : ℂ} (ha : |a.re| < 1) :
    ∫ s : ℝ, exp (a * s) / cosh s = Real.pi / cos (Real.pi * a / 2) := by
  set S : Finset ℂ := {(Real.pi / 2 : ℂ) * I}
  have hbound : ∀ {b : ℂ}, |b.re| < 1 → ∀ x y : ℝ, (y = 0 ∨ y = Real.pi ∨ (0 ≤ y ∧ y ≤ Real.pi ∧
      1 ≤ |x|)) → ‖exp (b * (x + y * I)) / cosh (x + y * I)‖ ≤
        4 * Real.exp (Real.pi * |b.im|) * Real.exp (-((1 - |b.re|) * |x|)) := by
    intro b hb x y hy
    have hy' : 0 ≤ y ∧ y ≤ Real.pi := by
      rcases hy with rfl | rfl | h
      exacts [⟨le_rfl, Real.pi_pos.le⟩, ⟨Real.pi_pos.le, le_rfl⟩, ⟨h.1, h.2.1⟩]
    have hn : ‖exp (b * (x + y * I))‖ ≤
        Real.exp (|b.re| * |x| + Real.pi * |b.im|) := by
      rw [norm_exp]
      refine Real.exp_le_exp.2 ?_
      simp
      have := le_abs_self (b.re * x)
      rw [abs_mul] at this
      have h2 : -(b.im * y) ≤ Real.pi * |b.im| := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, abs_of_nonneg hy'.1, mul_comm]
        exact mul_le_mul_of_nonneg_right hy'.2 (abs_nonneg _)
      linarith
    have hd : Real.exp |x| / 4 ≤ ‖cosh ((x : ℂ) + y * I)‖ := by
      have e1 : cosh ((x : ℂ) + y * I) =
          (Real.cosh x * Real.cos y : ℝ) + (Real.sinh x * Real.sin y : ℝ) * I := by
        rw [cosh_add, cosh_mul_I, sinh_mul_I]
        push_cast
        ring
      rw [e1, Complex.norm_add_mul_I]
      refine Real.le_sqrt_of_sq_le ?_
      have hc : Real.exp |x| / 2 ≤ Real.cosh x := by
        rw [← Real.cosh_abs, Real.cosh_eq]
        linarith [Real.exp_pos (-|x|)]
      rcases hy with rfl | rfl | ⟨-, -, hx⟩
      · rw [Real.cos_zero, Real.sin_zero]
        nlinarith [Real.exp_pos |x|]
      · rw [Real.cos_pi, Real.sin_pi]
        nlinarith [Real.exp_pos |x|]
      · have hs : Real.exp |x| / 4 ≤ |Real.sinh x| := by
          rw [Real.abs_sinh, Real.sinh_eq]
          have h2 : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
          linarith [Real.add_one_le_exp |x|]
        have hs2 : (Real.exp |x| / 4) ^ 2 ≤ Real.sinh x ^ 2 := by
          rw [← sq_abs (Real.sinh x)]
          exact pow_le_pow_left₀ (by positivity) hs 2
        nlinarith [Real.sin_sq_add_cos_sq y, Real.cosh_sq x, sq_nonneg (Real.cos y)]
    rw [norm_div]
    calc ‖exp (b * (x + y * I))‖ / ‖cosh ((x : ℂ) + y * I)‖
        ≤ Real.exp (|b.re| * |x| + Real.pi * |b.im|) / (Real.exp |x| / 4) :=
          div_le_div₀ (Real.exp_pos _).le hn (by positivity) hd
      _ = _ := by
          rw [show -((1 - |b.re|) * |x|) = |b.re| * |x| - |x| by ring, Real.exp_add, Real.exp_sub]
          field_simp
  have hz : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ Real.pi → cosh z = 0 → z ∈ S := by
    intro z h1 h2 h
    have h' : cos (z * I) = 0 := by rw [cos_mul_I, h]
    obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 h'
    have hre := congrArg Complex.re hk
    have him := congrArg Complex.im hk
    simp at hre him
    have hk' : k = -1 := by
      have hb1 : 2 * (k : ℝ) + 1 ≤ 0 := by nlinarith [Real.pi_pos]
      have hb2 : -2 ≤ 2 * (k : ℝ) + 1 := by nlinarith [Real.pi_pos]
      have c1 : 2 * k + 1 ≤ 0 := by exact_mod_cast hb1
      have c2 : -2 ≤ 2 * k + 1 := by exact_mod_cast hb2
      omega
    rw [hk'] at hre
    push_cast at hre
    exact Finset.mem_singleton.2 (Complex.ext (by simp [him]) (by simp; linarith))
  have hsimple : ∀ c ∈ S, cosh c = 0 ∧ deriv cosh c ≠ 0 := fun c hc => by
    obtain rfl := Finset.mem_singleton.1 hc
    simp [cosh_mul_I, sinh_mul_I]
  have hlim : ∀ {b : ℂ}, |b.re| < 1 → ∀ κ : ℂ,
      Tendsto (rectIntegral (fun z => κ * exp (b * z) / cosh z) 0 Real.pi) atTop
      (𝓝 ((1 + exp (b * (Real.pi * I))) * κ * ∫ s : ℝ, exp (b * s) / cosh s)) := by
    intro b hb κ
    have hi : Integrable fun s : ℝ => exp (b * s) / cosh s := by
      refine ((integrable_exp_neg_mul_abs (sub_pos.2 hb)).const_mul _).mono'
        (Continuous.div (by fun_prop) (by fun_prop) fun s => by
          rw [← ofReal_cosh]; exact ofReal_ne_zero.2 (Real.cosh_pos s).ne').aestronglyMeasurable
        (Eventually.of_forall fun s => by simpa using hbound hb s 0 (Or.inl rfl))
    have htop : ∀ x : ℝ, κ * exp (b * (x + Real.pi * I)) / cosh (x + Real.pi * I) =
        -(exp (b * (Real.pi * I)) * κ) * (exp (b * x) / cosh x) := fun x => by
      rw [cosh_add, cosh_mul_I, sinh_mul_I, cos_pi, sin_pi, mul_add, exp_add]
      ring_nf
    have hbot : ∀ x : ℝ, κ * exp (b * ((x : ℂ) + (0 : ℝ) * I)) / cosh ((x : ℂ) + (0 : ℝ) * I) =
        κ * (exp (b * x) / cosh x) := fun x => by simp [mul_div_assoc]
    have h := tendsto_rectIntegral (f := fun z => κ * exp (b * z) / cosh z) (a := 0)
      (b := Real.pi) (by simpa only [hbot] using hi.const_mul κ)
      (by simpa only [htop] using hi.const_mul _)
      (B := fun x => ‖κ‖ * (4 * Real.exp (Real.pi * |b.im|) * Real.exp (-((1 - |b.re|) * |x|))))
      ?_ ?_
    · simp only [hbot, htop, integral_const_mul] at h
      convert h using 2
      ring
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx y hy
      rw [Set.uIoc_of_le Real.pi_pos.le, Set.mem_Ioc] at hy
      constructor
      · rw [mul_div_assoc, norm_mul]
        exact mul_le_mul_of_nonneg_left (hbound hb x y
          (Or.inr (Or.inr ⟨hy.1.le, hy.2, hx.trans (le_abs_self x)⟩))) (norm_nonneg κ)
      · rw [mul_div_assoc, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg κ)
        simpa using hbound hb (-x) y
          (Or.inr (Or.inr ⟨hy.1.le, hy.2, by simpa using hx.trans (le_abs_self x)⟩))
    · have h2 : Tendsto (fun x : ℝ => -((1 - |b.re|) * |x|)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_abs_atTop_atTop.const_mul_atTop (sub_pos.2 hb))
      simpa using ((Real.tendsto_exp_atBot.comp h2).const_mul _).const_mul ‖κ‖
  have key := lineIntegral_sub_eq_of_residues_eq (g₁ := fun z => 1 * exp (a * z))
    (g₂ := fun z => exp (a * ((Real.pi / 2 : ℂ) * I)) * exp (0 * z)) (by fun_prop) (by fun_prop)
    differentiable_cosh (S := S) Real.pi_pos.le
    (fun c hc => by
      obtain rfl := Finset.mem_singleton.1 hc
      simp [Real.pi_pos])
    hz hsimple (fun c hc => by obtain rfl := Finset.mem_singleton.1 hc; simp)
    (hlim ha 1) (hlim (b := 0) (by simp) _)
  have h0 : ∫ s : ℝ, exp ((0 : ℂ) * s) / cosh s = Real.pi := by
    rw [← integral_one_div_cosh, ← integral_complex_ofReal]
    push_cast
    simp
  rw [h0, zero_mul, exp_zero, mul_one] at key
  set A := exp (a * ((Real.pi / 2 : ℂ) * I)) with hA
  have hA2 : exp (a * (Real.pi * I)) = A * A := by rw [hA, ← exp_add]; ring_nf
  have hc : cos (Real.pi * a / 2) * (2 * A) = 1 + A * A := by
    rw [cos, show ((Real.pi : ℂ) * a / 2) * I = a * ((Real.pi / 2 : ℂ) * I) by ring,
      show -((Real.pi : ℂ) * a / 2) * I = -(a * ((Real.pi / 2 : ℂ) * I)) by ring, exp_neg, ← hA]
    have := exp_ne_zero (a * ((Real.pi / 2 : ℂ) * I))
    rw [← hA] at this
    field_simp
    ring
  have hcne : cos (Real.pi * a / 2) ≠ 0 := fun h => by
    obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 h
    have hre := congrArg Complex.re hk
    simp at hre
    have hab := abs_lt.1 ha
    have h1 : (-1 : ℝ) < 2 * k + 1 := by nlinarith [Real.pi_pos]
    have h2 : 2 * (k : ℝ) + 1 < 1 := by nlinarith [Real.pi_pos]
    have c1 : -1 < 2 * k + 1 := by exact_mod_cast h1
    have c2 : 2 * k + 1 < 1 := by exact_mod_cast h2
    omega
  rw [eq_div_iff hcne]
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (exp_ne_zero (a * ((Real.pi / 2 : ℂ) * I))))
  rw [← hA]
  rw [hA2] at key
  linear_combination key + (∫ s : ℝ, exp (a * s) / cosh s) * hc

/-- On the strip `0 < Re w < 1` the argument of the logarithm stays off the negative axis. -/
theorem one_sub_exp_mem_slitPlane (w : ℂ) (h1 : 0 < w.re) (h2 : w.re < 1) :
    1 - exp (2 * Real.pi * I * w) ∈ slitPlane := by
  rcases eq_or_ne (Real.sin (2 * Real.pi * w.re)) 0 with h | h
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
    have h3 : (k : ℝ) < 2 ∧ (0 : ℝ) < k := by constructor <;> nlinarith [Real.pi_pos]
    have c1 : k < 2 := by exact_mod_cast h3.1
    have c2 : 0 < k := by exact_mod_cast h3.2
    obtain rfl : k = 1 := by omega
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have e : 2 * Real.pi * w.re = Real.pi := by push_cast at hk; linarith
    simp [Complex.exp_re, e]
    positivity
  · refine mem_slitPlane_iff.2 (Or.inr ?_)
    simp [Complex.exp_im, h]

/-- The integral of the weight of the logarithm is the principal logarithm. -/
theorem logIntegral_eq {t : ℂ} (ht : 0 < t.re) (ht' : t.re < 1) :
    sechIntegral logWeight t = log (1 - exp (2 * Real.pi * I * t)) := by
  set a := t.re
  have hw := logWeight_props
  have hslit := @one_sub_exp_mem_slitPlane
  set F : ℝ → ℂ := fun y =>
    sechIntegral logWeight (a + y * I) - log (1 - exp (2 * Real.pi * I * (a + y * I)))
  have hder : ∀ y, HasDerivAt F 0 y := fun y => by
    set w : ℂ := a + y * I with hwdef
    have hre : w.re = a := by simp [hwdef]
    have h1 := hasDerivAt_sechIntegral hw.1 hw.2 (t := w) (by rw [hre]; exact ht)
      (by rw [hre]; exact ht')
    have h2 : HasDerivAt (fun u => log (1 - exp (2 * Real.pi * I * u)))
        (-(exp (2 * Real.pi * I * w) * (2 * Real.pi * I)) / (1 - exp (2 * Real.pi * I * w))) w := by
      have h3 : HasDerivAt (fun u => 1 - exp (2 * Real.pi * I * u))
          (-(exp (2 * Real.pi * I * w) * (2 * Real.pi * I))) w := by
        simpa using (((hasDerivAt_id w).const_mul (2 * Real.pi * I)).cexp).const_sub 1
      exact h3.clog (hslit w (by rw [hre]; exact ht) (by rw [hre]; exact ht'))
    have heq : sechIntegral (fun s => 2 * contour s * logWeight s) w =
        -(exp (2 * Real.pi * I * w) * (2 * Real.pi * I)) / (1 - exp (2 * Real.pi * I * w)) := by
      have e : ∀ s : ℝ, exp ((2 * w - 1) * contour s) * (2 * contour s * logWeight s) =
          I * exp ((2 * w - 1) * (Real.pi / 2 * I)) * (exp ((2 * w - 1) * s) / cosh s) := fun s =>
              by
        have hc := contour_ne_zero s
        have hcs : cosh (s : ℂ) ≠ 0 := by
          rw [← ofReal_cosh]; exact ofReal_ne_zero.2 (Real.cosh_pos s).ne'
        rw [logWeight, sinh_contour, ofReal_cosh]
        rw [show (2 * w - 1) * contour s = (2 * w - 1) * s + (2 * w - 1) * (Real.pi / 2 * I) by
          rw [contour]; ring, exp_add]
        field_simp
        rw [I_sq]
      have hb : |(2 * w - 1).re| < 1 := by
        simp [hre, abs_lt]
        constructor <;> linarith
      rw [sechIntegral, integral_congr_ae (Eventually.of_forall e), integral_const_mul,
        integral_exp_mul_div_cosh hb]
      have hz : exp (2 * Real.pi * I * w) = exp ((Real.pi : ℂ) * w * I) * exp ((Real.pi : ℂ) * w *
          I) := by
        rw [← exp_add]; ring_nf
      have hden := slitPlane_ne_zero (hslit w (by rw [hre]; exact ht) (by rw [hre]; exact ht'))
      rw [show (Real.pi : ℂ) * (2 * w - 1) / 2 = Real.pi * w - Real.pi / 2 by ring, cos_sub,
        cos_pi_div_two, sin_pi_div_two, sin,
        show (2 * w - 1) * ((Real.pi : ℂ) / 2 * I) = Real.pi * w * I - Real.pi / 2 * I by ring,
        exp_sub, exp_pi_div_two_mul_I, neg_mul, exp_neg, hz]
      rw [hz] at hden
      have := exp_ne_zero ((Real.pi : ℂ) * w * I)
      field_simp
      ring_nf
      rw [show I - I * exp (I * Real.pi * w) ^ 2 = I * (1 - exp (I * Real.pi * w) ^ 2) by ring,
        mul_inv, inv_I]
      ring
    have h3 : HasDerivAt (fun y : ℝ => (a : ℂ) + y * I) I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (a : ℂ)
    have h4 := ((h1.congr_deriv heq).sub h2)
    rw [sub_self] at h4
    simpa [F, Function.comp_def] using h4.scomp_of_eq y h3 hwdef.symm
  have hconst : ∀ y, F y = F t.im := fun y =>
    is_const_of_deriv_eq_zero (fun x => (hder x).differentiableAt) (fun x => (hder x).deriv) y t.im
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun y : ℝ => Real.exp (-(Real.pi * y))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop Real.pi_pos))
    have h1 : Tendsto (fun y : ℝ => sechIntegral logWeight (a + y * I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun y => Real.exp (-(Real.pi * y)) *
        ∫ s : ℝ, Real.exp ((2 * a - 1) * s) * ‖logWeight s‖) (fun y => ?_)
        (by simpa using hexp.mul_const _)
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [norm_mul, norm_exp_contour]
      simp
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    have h2 : Tendsto (fun y : ℝ => exp (2 * Real.pi * I * (a + y * I))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun y => le_of_eq ?_)
        (by simpa using hexp.mul hexp : Tendsto
          (fun y : ℝ => Real.exp (-(Real.pi * y)) * Real.exp (-(Real.pi * y))) atTop (𝓝 0))
      rw [norm_exp, ← Real.exp_add]
      congr 1
      simp
      ring
    have h3 := ((continuousAt_clog (show (1 - 0 : ℂ) ∈ slitPlane by simp)).tendsto.comp
      (h2.const_sub 1))
    simpa [F] using h1.sub h3
  have h0 : F t.im = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun y => (hconst y).symm) hlim
  simpa [F, a, re_add_im, sub_eq_zero] using h0

/-- The difference equation of the quantum dilogarithm. -/
theorem qdilog_sub {N : ℕ} (hN : 0 < N) {t : ℂ} (h1 : 1 / (2 * (N : ℝ)) < t.re)
    (h2 : t.re < 1 - 1 / (2 * (N : ℝ))) :
    qdilog N (t - 1 / (2 * N)) - qdilog N (t + 1 / (2 * N)) =
      log (1 - exp (2 * Real.pi * I * t)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have he : 0 < 1 / (2 * (N : ℝ)) := by positivity
  have hc : (1 / (2 * (N : ℂ))) = ((1 / (2 * (N : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
  obtain ⟨hw, hb⟩ := qdilogWeight_props hN
  rw [← logIntegral_eq (he.trans h1) (by linarith), qdilog, qdilog, sechIntegral, sechIntegral,
    sechIntegral, ← integral_sub
      (integrable_integrand hw hb (by rw [hc]; simp only [sub_re, ofReal_re]; linarith)
        (by rw [hc]; simp only [sub_re, ofReal_re]; linarith))
      (integrable_integrand hw hb (by rw [hc]; simp only [add_re, ofReal_re]; linarith)
        (by rw [hc]; simp only [add_re, ofReal_re]; linarith))]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [qdilogWeight, logWeight]
  rw [show (2 * (t - 1 / (2 * N)) - 1) * contour s = (2 * t - 1) * contour s + -(contour s / N) by
      field_simp; ring,
    show (2 * (t + 1 / (2 * N)) - 1) * contour s = (2 * t - 1) * contour s + contour s / N by
      field_simp; ring, exp_add, exp_add]
  have hs : sinh (contour s / N) ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hN').trans_le
    (inv_le_norm_sinh_contour_div hN s))
  have hs2 : sinh (contour s) ≠ 0 := by
    rw [sinh_contour]
    exact mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (Real.cosh_pos s).ne')
  have := contour_ne_zero s
  field_simp
  rw [sinh.eq_def (contour s / N)]
  ring

/-- The finite product `(q)_m` at `q = exp (2 π i / N)` in terms of the quantum dilogarithm. -/
theorem prod_one_sub_eq {N m : ℕ} (hm : m < N) :
    ∏ j ∈ Finset.range m, (1 - exp (2 * Real.pi * I / N) ^ (j + 1)) =
      exp (qdilog N (1 / (2 * N)) - qdilog N ((2 * m + 1) / (2 * N))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hN : 0 < N := by omega
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hre : (((m + 1 : ℕ) : ℂ) / N).re = ((m + 1 : ℕ) : ℝ) / N := by
      rw [show ((m + 1 : ℕ) : ℂ) / N = ((((m + 1 : ℕ) : ℝ) / N : ℝ) : ℂ) by push_cast; rfl,
          ofReal_re]
    have h := qdilog_sub hN (t := ((m + 1 : ℕ) : ℂ) / N) (by
        rw [hre, div_lt_div_iff₀ (by positivity) hNR]
        push_cast
        nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by
        rw [hre, lt_sub_iff_add_lt, div_add_div _ _ hNR.ne' (by positivity),
          div_lt_one (by positivity)]
        have : ((m + 1 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hm
        nlinarith)
    rw [show ((m + 1 : ℕ) : ℂ) / N - 1 / (2 * N) = (2 * m + 1) / (2 * N) by
        push_cast; field_simp; ring,
      show ((m + 1 : ℕ) : ℂ) / N + 1 / (2 * N) = (2 * (m + 1 : ℕ) + 1) / (2 * N) by
        field_simp] at h
    have hne : (1 : ℂ) - exp (2 * Real.pi * I * (((m + 1 : ℕ) : ℂ) / N)) ≠ 0 := fun h0 => by
      obtain ⟨k, hk⟩ := exp_eq_one_iff.1 (sub_eq_zero.1 h0).symm
      have : ((m + 1 : ℕ) : ℂ) = k * N := by
        rw [show (k : ℂ) * (2 * Real.pi * I) = 2 * Real.pi * I * k by ring,
          mul_right_inj' two_pi_I_ne_zero, div_eq_iff hN'] at hk
        exact hk
      have h5 : (m : ℤ) + 1 = k * N := by exact_mod_cast this
      have h7 : (m : ℤ) + 1 < N := by exact_mod_cast hm
      rcases le_or_gt k 0 with h6 | h6 <;> nlinarith
    rw [Finset.prod_range_succ, ih (by omega), ← exp_nat_mul,
      show ((m + 1 : ℕ) : ℂ) * (2 * Real.pi * I / N) = 2 * Real.pi * I * ((m + 1 : ℕ) / N) by ring,
      ← exp_log hne, ← h, ← exp_add]
    push_cast
    ring_nf

/-- Near the origin the reciprocal of `sinh` differs from that of the argument by `O(|w|)`. -/
theorem norm_inv_sinh_sub_inv_le {w : ℂ} (hw : w ≠ 0) (him : |w.im| ≤ Real.pi / 4) :
    ‖(sinh w)⁻¹ - w⁻¹‖ ≤ 12 * ‖w‖ := by
  have hmul : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖sinh u - u‖ ≤ ‖u‖ ^ 3 / 2 := fun u hu => by
    have h1 := Complex.exp_bound hu (show 0 < 3 by norm_num)
    have h2 := Complex.exp_bound (x := -u) (by rwa [norm_neg]) (show 0 < 3 by norm_num)
    have e : sinh u - u = ((exp u - (1 + u + u ^ 2 / 2)) - (exp (-u) - (1 + -u + (-u) ^ 2 / 2))) / 2
        := by
      rw [sinh]; ring
    simp [Finset.sum_range_succ, Nat.factorial] at h1 h2
    rw [e, norm_div, Complex.norm_two, div_le_iff₀ two_pos]
    refine (norm_sub_le _ _).trans ?_
    rw [show (-u) ^ 2 = u ^ 2 by ring]
    norm_num at h1 h2 ⊢
    ring_nf at h1 h2 ⊢
    nlinarith [pow_nonneg (norm_nonneg u) 3]
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  rcases le_total ‖w‖ 1 with hw1 | hw1
  · have hd := hmul w hw1
    have hlow : ‖w‖ / 2 ≤ ‖sinh w‖ := by
      have h3 : ‖w‖ ^ 3 ≤ ‖w‖ := pow_le_of_le_one (norm_nonneg w) hw1 (by norm_num)
      have := norm_sub_norm_le w (sinh w)
      rw [norm_sub_rev] at this
      linarith
    have hs : sinh w ≠ 0 := norm_pos_iff.1 ((half_pos hn).trans_le hlow)
    rw [inv_sub_inv hs hw, norm_div, norm_mul, norm_sub_rev,
      div_le_iff₀ (mul_pos ((half_pos hn).trans_le hlow) hn)]
    nlinarith [mul_le_mul_of_nonneg_left hlow (sq_nonneg ‖w‖)]
  · have hre : (1 : ℝ) / 2 ≤ |w.re| := by
      have h1 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [Complex.sq_norm, normSq_apply]; ring
      have h2 : w.im ^ 2 ≤ (Real.pi / 4) ^ 2 := by
        rw [← sq_abs w.im]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
      have h3 : (Real.pi / 4) ^ 2 ≤ (3 / 4 : ℝ) := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      nlinarith [sq_abs w.re, abs_nonneg w.re]
    have hs : (1 : ℝ) / 2 ≤ ‖sinh w‖ := by
      refine le_trans (le_trans hre (Real.self_le_sinh_iff.2 (abs_nonneg _))) ?_
      rw [sinh, norm_div, Complex.norm_two, Real.sinh_eq]
      refine div_le_div_of_nonneg_right ?_ zero_le_two
      rcases le_total 0 w.re with h | h
      · rw [abs_of_nonneg h]; simpa [norm_exp] using norm_sub_norm_le (exp w) (exp (-w))
      · rw [abs_of_nonpos h, neg_neg, norm_sub_rev]
        simpa [norm_exp] using norm_sub_norm_le (exp (-w)) (exp w)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_inv, norm_inv]
    have h1 : ‖sinh w‖⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by simpa using hs)
    have h2 : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
    linarith

/-- The quantum dilogarithm of level `N` is `N` times the classical one up to `O(1/N)`. -/
theorem norm_qdilog_sub_le {δ : ℝ} (hδ : 0 < δ) (B : ℝ) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ t : ℂ, δ ≤ t.re → t.re ≤ 1 - δ → -B ≤ t.im →
      ‖qdilog N t - N * dilog t‖ ≤ C / N := by
  refine ⟨∫ s : ℝ, 2 * 3 * Real.exp (Real.pi * B) * Real.exp (-(2 * δ * |s|)),
    fun N hN t h1 h2 h3 => ?_⟩
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  obtain ⟨hw, hb⟩ := qdilogWeight_props hN0
  rw [qdilog, dilog, sechIntegral, sechIntegral, ← integral_const_mul,
    ← integral_sub (integrable_integrand hw hb (hδ.trans_le h1) (by linarith))
      ((integrable_integrand dilogWeight_props.1 dilogWeight_props.2 (hδ.trans_le h1)
        (by linarith)).const_mul _), ← integral_div]
  refine (norm_integral_le_of_norm_le ((((integrable_exp_neg_mul_abs
    (show 0 < 2 * δ by linarith)).const_mul (2 * 3 * Real.exp (Real.pi * B)))).div_const (N : ℝ))
    (Eventually.of_forall fun s => ?_))
  have hkey : ∀ r : ℝ, ‖qdilogWeight N r - (N : ℂ) * dilogWeight r‖ ≤ (3 / N) / Real.cosh r := by
    intro r
    set x := contour r with hx
    have hx0 := contour_ne_zero r
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0.ne'
    have him : |(x / N).im| ≤ Real.pi / 4 := by
      rw [hx, Complex.div_natCast_im]
      have e : (contour r).im = Real.pi / 2 := by simp [contour]
      rw [e, abs_of_pos (by positivity), div_le_div_iff₀ hN' (by norm_num)]
      nlinarith [Real.pi_pos, (Nat.ofNat_le_cast.2 hN : (2 : ℝ) ≤ N)]
    have hdiff := norm_inv_sinh_sub_inv_le (div_ne_zero hx0 hNC) him
    have e : qdilogWeight N r - (N : ℂ) * dilogWeight r =
        (4 * x * sinh x)⁻¹ * ((sinh (x / N))⁻¹ - (x / N)⁻¹) := by
      simp only [qdilogWeight, dilogWeight, ← hx]
      rw [mul_sub, ← mul_inv, ← mul_inv, mul_comm (N : ℂ), ← div_eq_inv_mul]
      congr 1
      field_simp
    rw [e, norm_mul, norm_inv, norm_mul, norm_mul, hx, sinh_contour, norm_mul, norm_I, one_mul,
      norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos r), ← hx,
      show ‖(4 : ℂ)‖ = 4 by norm_num]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    refine (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans (le_of_eq ?_)
    rw [norm_div, Complex.norm_natCast]
    have := Real.cosh_pos r
    field_simp
    ring
  have hmain := norm_integrand_le hkey h1 h2 h3 s
  refine le_trans (le_of_eq ?_) (hmain.trans (le_of_eq ?_))
  · ring_nf
  · ring

end Canon.QuantumDilog

end
