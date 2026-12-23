import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Parameter
import Canon.Lemmas.StateIntegral.BetaIntegrand
import Canon.Lemmas.StateIntegral.Kernel
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The exponential rates of the integrand of `5₂`

The kernel `exp (πi(z² - ξ²)) / (Φ(z + ξ) Φ(z - ξ) Φ(z))` at heights `σ` of `z` and `δ` of `ξ`,
in units of the half width `h` of the strip, times `exp (-2πhλξ)`, is bounded by the exponential
of `2πh` times a piecewise linear function of the real parts, which is affine in the heights.

## Main results

* `QuantisationTheory.FiveTwo.waveRate_segment_le`: negativity propagates along segments of heights.
* `QuantisationTheory.FiveTwo.exists_norm_waveKernel_le`: the bound.
-/

noncomputable section

open MeasureTheory Complex StateIntegral
open scoped Real

namespace QuantisationTheory.FiveTwo

/-- The kernel `exp (πi(z² - ξ²)) / (Φ(z + ξ) Φ(z - ξ) Φ(z))`. -/
def waveKernel (Φ : ℂ → ℂ) (ξ z : ℂ) : ℂ :=
  exp (π * I * (z ^ 2 - ξ ^ 2)) / (Φ (z + ξ) * Φ (z - ξ) * Φ z)

/-- The piecewise linear exponent of the kernel, in units of `2π` times the half width. -/
def waveRate (σ δ lam t x : ℝ) : ℝ :=
  δ * x - σ * t - lam * x + (σ + δ) * max (t + x) 0 + (σ - δ) * max (t - x) 0 + σ * max t 0

/-- The exponent is affine in the heights. -/
theorem waveRate_segment (σ δ σ' δ' lam t x s : ℝ) :
    waveRate (σ + s * (σ' - σ)) (δ + s * (δ' - δ)) lam t x =
      (1 - s) * waveRate σ δ lam t x + s * waveRate σ' δ' lam t x := by
  unfold waveRate
  ring

/-- A bound at both ends of a segment of heights holds along the segment. -/
theorem waveRate_segment_le {σ δ σ' δ' lam t x s B : ℝ} (h : waveRate σ δ lam t x ≤ B)
    (h' : waveRate σ' δ' lam t x ≤ B) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    waveRate (σ + s * (σ' - σ)) (δ + s * (δ' - δ)) lam t x ≤ B := by
  rw [waveRate_segment]
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left h' h0]

/-- The exponent moves by at most a constant times a displacement of the heights. -/
theorem waveRate_sub_le (σ δ σ' δ' lam t x : ℝ) :
    waveRate σ' δ' lam t x - waveRate σ δ lam t x ≤
      4 * (|σ' - σ| + |δ' - δ|) * (|t| + |x|) := by
  set u := σ' - σ
  set v := δ' - δ
  have e : waveRate σ' δ' lam t x - waveRate σ δ lam t x =
      u * (max (t + x) 0 + max (t - x) 0 + max t 0 - t) +
        v * (x + max (t + x) 0 - max (t - x) 0) := by
    unfold waveRate
    ring
  have h1 : max (t + x) 0 ≤ |t| + |x| :=
    max_le (add_le_add (le_abs_self t) (le_abs_self x)) (by positivity)
  have h2 : max (t - x) 0 ≤ |t| + |x| :=
    max_le (by linarith [le_abs_self t, neg_abs_le x]) (by positivity)
  have h3 : max t 0 ≤ |t| := max_le (le_abs_self t) (abs_nonneg t)
  have hA : |max (t + x) 0 + max (t - x) 0 + max t 0 - t| ≤ 4 * (|t| + |x|) := by
    rw [abs_le]
    constructor <;>
      linarith [le_max_right (t + x) 0, le_max_right (t - x) 0, le_max_right t 0, le_abs_self t,
        neg_abs_le t, abs_nonneg x, abs_nonneg t]
  have hB : |x + max (t + x) 0 - max (t - x) 0| ≤ 4 * (|t| + |x|) := by
    rw [abs_le]
    constructor <;>
      linarith [le_max_right (t + x) 0, le_max_right (t - x) 0, le_abs_self x, neg_abs_le x,
        abs_nonneg x, abs_nonneg t]
  rw [e]
  nlinarith [le_abs_self (u * (max (t + x) 0 + max (t - x) 0 + max t 0 - t)),
    le_abs_self (v * (x + max (t + x) 0 - max (t - x) 0)), abs_mul u
    (max (t + x) 0 + max (t - x) 0 + max t 0 - t), abs_mul v
    (x + max (t + x) 0 - max (t - x) 0), mul_le_mul_of_nonneg_left hA (abs_nonneg u),
    mul_le_mul_of_nonneg_left hB (abs_nonneg v)]

/-- On a horizontal line `-1 < σ < 0` the exponent is negative off the origin for `|λ| < -σ`. -/
theorem waveRate_horizontal_le {σ lam : ℝ} (h : |lam| < -σ) (t x : ℝ) :
    waveRate σ 0 lam t x ≤ -((-σ - |lam|) / 2 * (|t| + |x|)) := by
  set P := max (t + x) 0 + max (t - x) 0 + max t 0 - t with hP
  have e : waveRate σ 0 lam t x = σ * P - lam * x := by
    unfold waveRate
    ring
  have ht : |t| ≤ P := by
    rw [abs_le]
    constructor <;>
      linarith [le_max_right (t + x) 0, le_max_right (t - x) 0, le_max_right t 0,
        le_max_left (t + x) 0, le_max_left (t - x) 0, le_max_left t 0]
  have hx : |x| ≤ P := by
    rw [abs_le]
    constructor <;>
      linarith [le_max_right (t + x) 0, le_max_right (t - x) 0, le_max_right t 0,
        le_max_left (t + x) 0, le_max_left (t - x) 0, le_max_left t 0]
  rw [e]
  have hx' := mul_le_mul_of_nonneg_left hx (abs_nonneg lam)
  have hl := neg_abs_le (lam * x)
  rw [abs_mul] at hl
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ -σ - |lam| by linarith) (show (0 : ℝ) ≤ 2 * P - |t| - |x| by
    linarith)]

/-- The exponentials of negative multiples of `|t| + |x|` are integrable on the plane. -/
theorem integrable_exp_neg_abs_add_abs {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-κ * (|p.1| + |p.2|))) (volume.prod volume) := by
  refine (((integrable_exp_neg_mul_abs hκ).mul_prod (integrable_exp_neg_mul_abs hκ))).congr
    (Filter.Eventually.of_forall fun p => ?_)
  simp only [← Real.exp_add]
  congr 1
  ring

/-- The kernel is bounded by the exponential of its rate on closed substrips. -/
theorem exists_norm_waveKernel_le {b : ℂ} {Y : ℝ} (hb : IsParameter b) (hY : Y < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (lam σ δ t x : ℝ), |σ + δ| ≤ Y → |σ - δ| ≤ Y → |σ| ≤ Y →
      ‖waveKernel (faddeevPhiC b) ((x : ℂ) + halfWidth b * δ * I)
          ((t : ℂ) + halfWidth b * σ * I) *
        exp (-(2 * π * halfWidth b * lam * ((x : ℂ) + halfWidth b * δ * I)))‖ ≤
        K * Real.exp (2 * π * halfWidth b * waveRate σ δ lam t x) := by
  set h := halfWidth b with hh
  have h0 : 0 < h := hb.halfWidth_pos
  obtain ⟨K, hK0, hK⟩ := hb.exists_bound_faddeevPhiC (Y := Y * h) (by nlinarith)
  refine ⟨K * K * K, by positivity, fun lam σ δ t x h1 h2 h3 => ?_⟩
  have him : ∀ a : ℝ, |a| ≤ Y → ∀ r : ℝ, |((r : ℂ) + h * a * I).im| ≤ Y * h := fun a ha r => by
    simp only [add_im, ofReal_im, mul_im, mul_re, ofReal_re, I_re, I_im, mul_one, mul_zero,
      zero_mul, add_zero, sub_zero, zero_add]
    rw [abs_mul, abs_of_pos h0, mul_comm]
    exact mul_le_mul_of_nonneg_right ha h0.le
  have b1 := (hK _ (him _ h1 (t + x))).2
  have b2 := (hK _ (him _ h2 (t - x))).2
  have b3 := (hK _ (him _ h3 t)).2
  simp only [add_re, ofReal_re, add_im, ofReal_im, mul_im, mul_re, I_re, I_im, mul_one, mul_zero,
    zero_mul, add_zero, sub_zero, zero_add] at b1 b2 b3
  set z : ℂ := (t : ℂ) + h * σ * I
  set ξ : ℂ := (x : ℂ) + h * δ * I
  have e1 : z + ξ = ((t + x : ℝ) : ℂ) + h * (σ + δ : ℝ) * I := by
    simp only [z, ξ]; push_cast; ring
  have e2 : z - ξ = ((t - x : ℝ) : ℂ) + h * (σ - δ : ℝ) * I := by
    simp only [z, ξ]; push_cast; ring
  have hexp : ∀ w : ℂ, ‖exp w‖ = Real.exp w.re := norm_exp
  rw [waveKernel, div_eq_mul_inv, mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul,
    hexp, hexp, e1, e2]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul b1 b2
    (norm_nonneg _) (by positivity)) b3 (norm_nonneg _) (by positivity)) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [show ∀ a b c d k e : ℝ, a * (k * b * (k * c) * (k * d)) * e = k * k * k * (a * b * c * d * e)
    from fun a b c d k e => by ring]
  simp only [← Real.exp_add]
  congr 2
  simp [z, ξ, waveRate, pow_two, mul_re, mul_im]
  ring

end QuantisationTheory.FiveTwo

end
