import Canon.Lemmas.AndersenKashaev.ParameterBounds
import Canon.Lemmas.AndersenKashaev.Strip
import Canon.Lemmas.AndersenKashaev.Weight
import Canon.Lemmas.Published5.SchwartzAction.BoundedFamily
import Canon.Lemmas.StateIntegral.BetaIntegrand
import Canon.StateIntegral.FockGoncharovLine

/-!
# The quantum dilogarithm in its strip and as a function of the parameter

The quantum dilogarithm `Φ^ħ` of Fock and Goncharov extends from the real line to a strip, where it
grows no faster than a power of `1 + exp z` and satisfies a functional equation in the step `2πiħ`.
With values in the bounded functions on the line, `Φ^(s² ħ)(s y)` is analytic in `s > 0`.

## Main results

* `Published5.SchwartzAction.fockGoncharovPhi_add_nat`,
  `Published5.SchwartzAction.fockGoncharovPhi_sub_nat`: the functional equation.
* `Published5.SchwartzAction.exists_dilogarithm_family`: the translates into the strip.
* `Published5.SchwartzAction.exists_parameter_family`: the dependence on the parameter.
* `Published5.SchwartzAction.fockGoncharovPhiLine_inv`: the duality `ħ ↔ 1 / ħ`.
-/

open Complex FurtherTheory StateIntegral Filter Topology
open scoped Real BoundedContinuousFunction

noncomputable section

namespace Published5.SchwartzAction

variable {ħ : ℝ}

/-- The imaginary part of the argument of Faddeev's function. -/
theorem abs_im_div (hħ : 0 < ħ) (z : ℂ) :
    |(z / (2 * π * √ħ)).im| = |z.im| / (2 * π * √ħ) := by
  have hb := Real.sqrt_pos.2 hħ
  have h : (2 * π * √ħ : ℂ) = ((2 * π * √ħ : ℝ) : ℂ) := by push_cast; ring
  rw [h, div_ofReal_im, abs_div, abs_of_pos (by positivity : 0 < 2 * π * √ħ)]

/-- Half the width of the strip of Faddeev's function. -/
theorem phiHalfWidth_sqrt (hħ : 0 < ħ) :
    phiHalfWidth √ħ = π * (1 + ħ) / (2 * π * √ħ) := by
  have hb := Real.sqrt_pos.2 hħ
  have := Real.sq_sqrt hħ.le
  rw [phiHalfWidth]
  field_simp
  linarith

/-- On the real line the function on the plane is the function on the line. -/
theorem fockGoncharovPhi_ofReal (hħ : 0 < ħ) (y : ℝ) :
    fockGoncharovPhi ħ y = fockGoncharovPhiLine ħ y := by
  have hb := Real.sqrt_pos.2 hħ
  have e : (y : ℂ) / (2 * π * √ħ) = ((y / (2 * π * √ħ) : ℝ) : ℂ) := by push_cast; ring
  rw [fockGoncharovPhi, e, Complex.inv_eq_conj (norm_faddeevPhi_real hb _)]
  simp [fockGoncharovPhiLine, faddeevPhiLine, hb.ne']

/-- The quantum dilogarithm is holomorphic in its strip. -/
theorem differentiableAt_fockGoncharovPhi (hħ : 0 < ħ) {z : ℂ} (hz : |z.im| < π * (1 + ħ)) :
    DifferentiableAt ℂ (fockGoncharovPhi ħ) z := by
  have hb := Real.sqrt_pos.2 hħ
  have h : |(z / (2 * π * √ħ)).im| < phiHalfWidth √ħ := by
    rw [abs_im_div hħ, phiHalfWidth_sqrt hħ]
    gcongr
  exact ((differentiableAt_faddeevPhi' hb h).comp z (by fun_prop :
    DifferentiableAt ℂ (fun z : ℂ => z / (2 * π * √ħ)) z)).inv (faddeevPhi_ne_zero' hb h)

/-- The functional equation of the quantum dilogarithm in its strip. -/
theorem fockGoncharovPhi_add (hħ : 0 < ħ) {z : ℂ} (hz : |z.im + π * ħ| < π) :
    fockGoncharovPhi ħ (z + 2 * π * ħ * I) =
      (1 + exp (π * ħ * I) * exp z) * fockGoncharovPhi ħ z := by
  have hb := Real.sqrt_pos.2 hħ
  have hbC : (√ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hbb : (√ħ : ℂ) * √ħ = ħ := by exact_mod_cast Real.mul_self_sqrt hħ.le
  set w : ℂ := (z + π * ħ * I) / (2 * π * √ħ) with hw
  have h1 : |w.im| < (√ħ)⁻¹ / 2 := by
    rw [hw, abs_im_div hħ]
    have : (z + π * ħ * I).im = z.im + π * ħ := by simp
    rw [this]
    calc |z.im + π * ħ| / (2 * π * √ħ) < π / (2 * π * √ħ) := by gcongr
      _ = _ := by field_simp
  have h2 := faddeevPhi_sub_half_mul hb h1
  have e1 : w - √ħ / 2 * I = z / (2 * π * √ħ) := by
    rw [hw, ← hbb]
    field_simp
    ring
  have e2 : w + √ħ / 2 * I = (z + 2 * π * ħ * I) / (2 * π * √ħ) := by
    rw [hw, ← hbb]
    field_simp
    ring
  have e3 : exp (2 * π * √ħ * w) = exp (π * ħ * I) * exp z := by
    rw [hw, ← exp_add]
    congr 1
    field_simp
    ring
  rw [e1, e2, e3] at h2
  have h3 : (1 + exp (π * ħ * I) * exp z) ≠ 0 := fun h => by
    rw [h, zero_mul] at h2
    refine faddeevPhi_ne_zero' hb ?_ h2
    rw [abs_im_div hħ, phiHalfWidth_sqrt hħ]
    gcongr
    have := mul_pos Real.pi_pos hħ
    rw [abs_lt] at hz ⊢
    constructor <;> linarith
  rw [fockGoncharovPhi, fockGoncharovPhi, h2, mul_inv, mul_inv_cancel_left₀ h3]

/-- The quantum dilogarithm at a translate by a positive multiple of the step. -/
theorem fockGoncharovPhi_add_nat (hħ : 0 < ħ) (y : ℝ) {n : ℕ} (hn : 2 * n * ħ ≤ 1) :
    fockGoncharovPhi ħ (y + 2 * π * ħ * n * I) =
      (∏ a ∈ Finset.range n, (1 + exp (π * ħ * I) ^ (2 * a + 1) * exp y)) *
        fockGoncharovPhi ħ y := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn
    have h1 : |((y : ℂ) + 2 * π * ħ * n * I).im + π * ħ| < π := by
      have e : ((y : ℂ) + 2 * π * ħ * n * I).im = 2 * π * ħ * n := by simp
      rw [e, abs_of_pos (by positivity)]
      nlinarith [Real.pi_pos]
    have h2 := fockGoncharovPhi_add hħ h1
    rw [ih (by linarith)] at h2
    rw [Finset.prod_range_succ]
    have e1 : (y : ℂ) + 2 * π * ħ * (n + 1 : ℕ) * I = y + 2 * π * ħ * n * I + 2 * π * ħ * I := by
      push_cast; ring
    have e2 : exp (π * ħ * I) * exp (y + 2 * π * ħ * n * I) =
        exp (π * ħ * I) ^ (2 * n + 1) * exp y := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add]
      congr 1
      push_cast
      ring
    rw [e1, h2, e2]
    ring

/-- The quantum dilogarithm at a translate by a negative multiple of the step. -/
theorem fockGoncharovPhi_sub_nat (hħ : 0 < ħ) (y : ℝ) {n : ℕ} (hn : 2 * n * ħ ≤ 1) :
    (∏ a ∈ Finset.range n, (1 + (exp (π * ħ * I) ^ (2 * a + 1))⁻¹ * exp y)) *
        fockGoncharovPhi ħ (y - 2 * π * ħ * n * I) = fockGoncharovPhi ħ y := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn
    have h1 : |((y : ℂ) - 2 * π * ħ * (n + 1 : ℕ) * I).im + π * ħ| < π := by
      have e : ((y : ℂ) - 2 * π * ħ * (n + 1 : ℕ) * I).im = -(2 * π * ħ * (n + 1 : ℕ)) := by simp
      rw [e, abs_lt]
      push_cast
      constructor <;> nlinarith [Real.pi_pos, mul_pos Real.pi_pos hħ]
    have h2 := fockGoncharovPhi_add hħ h1
    rw [Finset.prod_range_succ, ← ih (by linarith)]
    have e1 : (y : ℂ) - 2 * π * ħ * (n + 1 : ℕ) * I + 2 * π * ħ * I = y - 2 * π * ħ * n * I := by
      push_cast; ring
    have e2 : exp (π * ħ * I) * exp (y - 2 * π * ħ * (n + 1 : ℕ) * I) =
        (exp (π * ħ * I) ^ (2 * n + 1))⁻¹ * exp y := by
      rw [← exp_nat_mul, ← exp_neg, ← exp_add, ← exp_add]
      congr 1
      push_cast
      ring
    rw [e1, e2] at h2
    rw [h2]
    ring

/-- The growth of the quantum dilogarithm in its strip. -/
theorem exists_norm_fockGoncharovPhi_le (hħ : 0 < ħ) {Y : ℝ} (hY : Y < π * (1 + ħ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, |z.im| ≤ Y →
      ‖fockGoncharovPhi ħ z‖ ≤ K * Real.exp (max z.re 0 * (z.im / (2 * π * ħ))) := by
  have hb := Real.sqrt_pos.2 hħ
  have hY' : Y / (2 * π * √ħ) < phiHalfWidth √ħ := by
    rw [phiHalfWidth_sqrt hħ]
    gcongr
  obtain ⟨K, hK0, hK⟩ := exists_bound_faddeevPhi_strip hb hY'
  refine ⟨K, hK0, fun z hz => ((hK (z / (2 * π * √ħ)) ?_).2).trans_eq ?_⟩
  · rw [abs_im_div hħ]
    gcongr
  · have h : (2 * π * √ħ : ℂ) = ((2 * π * √ħ : ℝ) : ℂ) := by push_cast; ring
    have hpos : 0 < 2 * π * √ħ := by positivity
    rw [h, div_ofReal_im, div_ofReal_re]
    congr 2
    have h1 : max (z.re / (2 * π * √ħ)) 0 = max z.re 0 / (2 * π * √ħ) := by
      rw [← max_div_div_right hpos.le, zero_div]
    rw [h1]
    have := Real.sq_sqrt hħ.le
    field_simp
    rw [this]
    ring

/-- On the strip of half width `π / 2` the function `1 + exp z` is at least `exp (max (Re z) 0)`. -/
theorem exp_max_le_norm_one_add_exp {z : ℂ} (hz : |z.im| ≤ π / 2) :
    Real.exp (max z.re 0) ≤ ‖1 + exp z‖ := by
  have hcos : 0 ≤ Real.cos z.im := Real.cos_nonneg_of_mem_Icc (abs_le.1 hz)
  have h1 : ‖1 + exp z‖ ^ 2 = 1 + 2 * (Real.exp z.re * Real.cos z.im) + Real.exp z.re ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, exp_re, exp_im]
    nlinarith [Real.sin_sq_add_cos_sq z.im]
  have h2 := mul_nonneg (Real.exp_pos z.re).le hcos
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h1]
  rcases le_total z.re 0 with h | h
  · rw [max_eq_right h, Real.exp_zero]
    nlinarith [sq_nonneg (Real.exp z.re)]
  · rw [max_eq_left h]
    linarith

/-- Divided by a power of `1 + exp z`, the quantum dilogarithm is bounded in a strip, and its
translates are a holomorphic family of bounded functions. -/
theorem exists_dilogarithm_family (hħ : 0 < ħ) {N : ℕ} {Y : ℝ} (hY : Y ≤ π / 2)
    (hN : Y ≤ 2 * π * ħ * N) :
    ∃ f : ℂ → ℝ →ᵇ ℂ, DifferentiableOn ℂ f {w | |w.im| < Y} ∧ ∀ w : ℂ, |w.im| < Y → ∀ x : ℝ,
      f w x = fockGoncharovPhi ħ (x + w) / (1 + exp (x + w)) ^ N := by
  have hπ := Real.pi_pos
  have hY' : Y < π * (1 + ħ) := by nlinarith [mul_pos hπ hħ]
  obtain ⟨K, hK0, hK⟩ := exists_norm_fockGoncharovPhi_le hħ hY'
  have hne : ∀ z : ℂ, |z.im| < Y → 0 < ‖1 + exp z‖ := fun z hz =>
    (Real.exp_pos _).trans_le (exp_max_le_norm_one_add_exp (hz.le.trans hY))
  refine BoundedContinuousFunction.exists_differentiableOn_translate (C := K)
    (h := fun z => fockGoncharovPhi ħ z / (1 + exp z) ^ N) (fun z hz => ?_) fun z hz => ?_
  · have h1 : DifferentiableAt ℂ (fun z => (1 + exp z) ^ N) z := by fun_prop
    exact ((differentiableAt_fockGoncharovPhi hħ (lt_trans hz hY')).fun_div h1
      (pow_ne_zero N (norm_pos_iff.1 (hne z hz)))).differentiableWithinAt
  · rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (hne z hz) _)]
    refine (hK z hz.le).trans (mul_le_mul_of_nonneg_left ?_ hK0.le)
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le
      (exp_max_le_norm_one_add_exp (hz.le.trans hY)) N)
    rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
    rw [div_le_iff₀ (by positivity)]
    have := (abs_lt.1 hz).2
    linarith

/-- The quantum dilogarithm on the line in terms of the logarithm of Faddeev's function. -/
theorem fockGoncharovPhiLine_eq_exp (hħ : 0 < ħ) (y : ℝ) :
    fockGoncharovPhiLine ħ y =
      exp (-faddeevPhiLog (√ħ : ℝ) ((y / (2 * π * √ħ) : ℝ) : ℂ)) := by
  have hb := Real.sqrt_pos.2 hħ
  have e : (y : ℂ) / (2 * π * √ħ) = ((y / (2 * π * √ħ) : ℝ) : ℂ) := by push_cast; ring
  have h0 : |((y / (2 * π * √ħ) : ℝ) : ℂ).im| < (√ħ + (√ħ)⁻¹) / 2 := by
    rw [ofReal_im, abs_zero]
    positivity
  rw [← fockGoncharovPhi_ofReal hħ, fockGoncharovPhi, e, faddeevPhi_eq hb h0, exp_neg,
    AndersenKashaev.faddeevPhiLog_ofReal hb h0, phiLog]

/-- The duality `ħ ↔ 1 / ħ` of the quantum dilogarithm on the line. -/
theorem fockGoncharovPhiLine_inv (hħ : 0 < ħ) (y : ℝ) :
    fockGoncharovPhiLine ħ⁻¹ (ħ⁻¹ * y) = fockGoncharovPhiLine ħ y := by
  have hb := Real.sqrt_pos.2 hħ
  rw [fockGoncharovPhiLine_eq_exp hħ, fockGoncharovPhiLine_eq_exp (inv_pos.2 hħ), Real.sqrt_inv,
    ofReal_inv, AndersenKashaev.faddeevPhiLog_inv]
  have e : ħ⁻¹ * y / (2 * π * (√ħ)⁻¹) = y / (2 * π * √ħ) := by
    have := Real.sq_sqrt hħ.le
    field_simp
    rw [this, mul_comm]
  rw [e]

/-- The quantum dilogarithm `Φ^(s² ħ)(s y)` is an analytic function of `s` with values in the
bounded functions of `y`. -/
theorem exists_parameter_family (hħ : 0 < ħ) :
    ∃ f : ℂ → ℝ →ᵇ ℂ, DifferentiableOn ℂ f {s | 0 < s.re} ∧ ∀ s : ℝ, 0 < s → ∀ y : ℝ,
      f s y = fockGoncharovPhiLine (s ^ 2 * ħ) (s * y) := by
  have hb := Real.sqrt_pos.2 hħ
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hre : ∀ s : ℂ, 0 < s.re → 0 < (s * (√ħ : ℝ)).re := fun s hs => by
    rw [re_mul_ofReal]; positivity
  have hw : ∀ s : ℂ, 0 < s.re → ∀ y : ℝ,
      |((y : ℂ)).im| < AndersenKashaev.width (s * (√ħ : ℝ)) / 2 := fun s hs y => by
    rw [ofReal_im, abs_zero]
    exact half_pos (AndersenKashaev.width_pos (hre s hs))
  suffices h : ∃ f : ℂ → ℝ →ᵇ ℂ, DifferentiableOn ℂ f {s | 0 < s.re} ∧
      ∀ s ∈ {s : ℂ | 0 < s.re}, ∀ y : ℝ,
        f s y = exp (-faddeevPhiLog (s * (√ħ : ℝ)) ((y / (2 * π * √ħ) : ℝ) : ℂ)) by
    obtain ⟨f, hf, hf'⟩ := h
    refine ⟨f, hf, fun s hs y => ?_⟩
    have e : s * y / (2 * π * (s * √ħ)) = y / (2 * π * √ħ) := by field_simp
    rw [hf' s (by simpa using hs), fockGoncharovPhiLine_eq_exp (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le, e, ofReal_mul]
  refine BoundedContinuousFunction.exists_differentiableOn hU (fun s hs => ?_) (fun y s hs => ?_)
    fun s hs => ?_
  · have hcont : Continuous fun y : ℝ => faddeevPhiLog (s * (√ħ : ℝ)) y :=
      continuous_iff_continuousAt.2 fun y =>
        ((AndersenKashaev.hasDerivAt_logPhi (hre s hs)
          (AndersenKashaev.isHeight_default (hre s hs)).2 (hw s hs y)).continuousAt).comp
            continuous_ofReal.continuousAt
    exact (hcont.comp (by fun_prop : Continuous fun y : ℝ => y / (2 * π * √ħ))).neg.cexp
  · have h1 := AndersenKashaev.differentiableAt_faddeevPhiLog (hre s hs)
      (ζ := fun _ => ((y / (2 * π * √ħ) : ℝ) : ℂ)) (fun _ _ => differentiableAt_const _)
      (hw s hs _)
    exact ((h1.comp s (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => s * (√ħ : ℝ)) s)).neg.cexp)
      |>.differentiableWithinAt
  · obtain ⟨ε, C, hε, hC⟩ := AndersenKashaev.exists_abs_re_faddeevPhiLog_le_nhds (hre s hs)
      zero_lt_one
    refine ⟨Real.exp C, ?_⟩
    have hcont : ContinuousAt (fun s : ℂ => s * (√ħ : ℝ)) s := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hε)] with v hv y
    have h := (hC _ hv).2 ((y / (2 * π * √ħ) : ℝ) : ℂ)
      (by rw [ofReal_im, abs_zero, zero_mul])
    rw [ofReal_im, mul_zero, add_zero] at h
    rw [norm_exp, neg_re, Real.exp_le_exp]
    exact (neg_le_abs _).trans h

end Published5.SchwartzAction
