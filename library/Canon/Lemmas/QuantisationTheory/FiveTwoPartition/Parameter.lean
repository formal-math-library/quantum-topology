import Canon.Lemmas.AndersenKashaev.ParameterBounds
import Canon.Lemmas.AndersenKashaev.Strip
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Weight

/-!
# The parameters with positive `ℏ`

The parameters of the Teichmüller TQFT are the `b` with `0 < re b` and `b + b⁻¹` real, that is the
positive reals and the right half of the unit circle.  For these the quantum dilogarithm on the
strip `|Im z| < h`, `2h = b + b⁻¹`, behaves as for positive `b`: conjugation inverts it, the
inversion formula holds and it is bounded on closed substrips.

## Main results

* `QuantisationTheory.FiveTwo.IsParameter`: the parameters.
* `QuantisationTheory.FiveTwo.dilogAt`: the values `Φ_b(r + ihs)`, with their properties.
-/

noncomputable section

open Complex AndersenKashaev
open scoped Real ComplexConjugate

namespace QuantisationTheory.FiveTwo

/-- Half of the width of the strip of `Φ_b`. -/
def halfWidth (b : ℂ) : ℝ :=
  width b / 2

/-- The parameters with positive `ℏ = (b + b⁻¹) ^ (-2)`. -/
structure IsParameter (b : ℂ) : Prop where
  /-- The real part is positive. -/
  re_pos : 0 < b.re
  /-- The sum with the inverse is real. -/
  im_add_inv : (b + b⁻¹).im = 0

/-- The value `Φ_b(r + ihs)`. -/
def dilogAt (b : ℂ) (r s : ℝ) : ℂ :=
  faddeevPhiC b (r + halfWidth b * s * I)

/-- The phase of `Φ_b(0) ^ 2`. -/
def originPhase (b : ℂ) : ℝ :=
  π * ((2 * halfWidth b) ^ 2 - 2) / 12

variable {b z : ℂ}

/-- A positive number is a parameter. -/
theorem isParameter_ofReal {r : ℝ} (hr : 0 < r) : IsParameter (r : ℂ) :=
  ⟨by simpa using hr, by simp [← ofReal_inv]⟩

namespace IsParameter

variable (hb : IsParameter b)

include hb

/-- The half width is positive. -/
theorem halfWidth_pos : 0 < halfWidth b :=
  div_pos (width_pos hb.re_pos) two_pos

/-- The sum with the inverse is the width. -/
theorem add_inv_eq : b + b⁻¹ = ((2 * halfWidth b : ℝ) : ℂ) := by
  refine Complex.ext ?_ ?_
  · simp [halfWidth, width, mul_div_cancel₀]
  · rw [hb.im_add_inv, ofReal_im]

/-- The parameter is real or of modulus one. -/
theorem im_eq_zero_or_normSq_eq_one : b.im = 0 ∨ normSq b = 1 :=
  (parameter_cases (mul_pos two_pos hb.halfWidth_pos) hb.add_inv_eq).2.2

/-- Conjugating the parameter does not change the logarithm. -/
theorem faddeevPhiLog_conj (z : ℂ) : faddeevPhiLog (conj b) z = faddeevPhiLog b z := by
  rcases hb.im_eq_zero_or_normSq_eq_one with him | hn
  · rw [conj_eq_iff_im.2 him]
  · have : conj b = b⁻¹ := by simp [inv_def, hn]
    rw [this, AndersenKashaev.faddeevPhiLog_inv]

/-- On the strip the function is the exponential of the line integral. -/
theorem faddeevPhiC_eq (hz : |z.im| < halfWidth b) :
    faddeevPhiC b z = exp (faddeevPhiLog b z) :=
  faddeevPhiC_eq_exp_faddeevPhiLog hb.re_pos hz

/-- The function has no zero on the strip. -/
theorem faddeevPhiC_ne_zero (hz : |z.im| < halfWidth b) : faddeevPhiC b z ≠ 0 := by
  rw [hb.faddeevPhiC_eq hz]
  exact exp_ne_zero _

/-- The function is holomorphic on the strip. -/
theorem differentiableAt_faddeevPhiC (hz : |z.im| < halfWidth b) :
    DifferentiableAt ℂ (faddeevPhiC b) z :=
  (QuantumTeichmuller.differentiableAt_faddeevPhiC_strip (mul_pos two_pos hb.halfWidth_pos)
    hb.add_inv_eq (z := z) (by linarith)).1

/-- Conjugation inverts. -/
theorem conj_faddeevPhiC (hz : |z.im| < halfWidth b) :
    conj (faddeevPhiC b z) = (faddeevPhiC b (conj z))⁻¹ := by
  rw [hb.faddeevPhiC_eq hz, hb.faddeevPhiC_eq (by simpa using hz), ← exp_conj,
    conj_faddeevPhiLog, hb.faddeevPhiLog_conj, exp_neg]

/-- The bounds on closed substrips: on the right the function behaves as `exp (πiz²)`. -/
theorem exists_bound_faddeevPhiC {Y : ℝ} (hY : Y < halfWidth b) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, |z.im| ≤ Y →
      ‖faddeevPhiC b z‖ ≤ K * Real.exp (-(2 * π * max z.re 0 * z.im)) ∧
        ‖(faddeevPhiC b z)⁻¹‖ ≤ K * Real.exp (2 * π * max z.re 0 * z.im) := by
  obtain ⟨d0, hd⟩ := isHeight_default hb.re_pos
  obtain ⟨C, hC⟩ := exists_abs_re_logPhi_add_le hb.re_pos hd d0 (Y := Y) hY
  refine ⟨Real.exp C, Real.exp_pos _, fun z hz => ?_⟩
  have h := abs_le.1 (hC z hz)
  rw [hb.faddeevPhiC_eq (hz.trans_lt hY), ← exp_neg, norm_exp, norm_exp, ← Real.exp_add,
    ← Real.exp_add, faddeevPhiLog_eq_logPhi, neg_re]
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

/-- The points `r + ihs` with `|s| < 1` are in the strip. -/
theorem abs_im_lt {r s : ℝ} (hs : |s| < 1) :
    |((r : ℂ) + halfWidth b * s * I).im| < halfWidth b := by
  have h := hb.halfWidth_pos
  simp only [add_im, ofReal_im, mul_im, mul_re, ofReal_re, I_re, I_im, mul_one, mul_zero,
    zero_mul, add_zero, sub_zero, zero_add]
  rw [abs_mul, abs_of_pos h]
  exact mul_lt_of_lt_one_right h hs

/-- The values in the strip do not vanish. -/
theorem dilogAt_ne_zero {r s : ℝ} (hs : |s| < 1) : dilogAt b r s ≠ 0 :=
  hb.faddeevPhiC_ne_zero (hb.abs_im_lt hs)

/-- Conjugation inverts and reflects. -/
theorem conj_dilogAt {r s : ℝ} (hs : |s| < 1) :
    conj (dilogAt b r s) = (dilogAt b r (-s))⁻¹ := by
  rw [dilogAt, hb.conj_faddeevPhiC (hb.abs_im_lt hs), dilogAt]
  simp [map_add, map_mul, conj_ofReal]

/-- The square of the width in terms of the squares of the parameter and its inverse. -/
theorem sq_add_inv_sq : b ^ 2 + (b ^ 2)⁻¹ = (((2 * halfWidth b) ^ 2 - 2 : ℝ) : ℂ) := by
  have h : b ≠ 0 := AndersenKashaev.ne_zero_of_re_pos hb.re_pos
  rw [ofReal_sub, ofReal_pow, ← hb.add_inv_eq, ofReal_ofNat, ← inv_pow]
  linear_combination (-2 : ℂ) * mul_inv_cancel₀ h

/-- The inversion formula on the strip. -/
theorem faddeevPhiC_mul_neg (hz : |z.im| < halfWidth b) :
    faddeevPhiC b z * faddeevPhiC b (-z) =
      exp (I * (originPhase b : ℝ)) * exp (π * I * z ^ 2) := by
  set U : Set ℂ := {w | |w.im| < halfWidth b} with hUdef
  set D : ℂ → ℂ := fun w => faddeevPhiC b w * faddeevPhiC b (-w) -
    exp (I * (originPhase b : ℝ)) * exp (π * I * w ^ 2) with hD
  suffices D z = 0 from sub_eq_zero.1 this
  have hUo : IsOpen U := isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have hUc : Convex ℝ U := by
    have : U = {w : ℂ | -halfWidth b < w.im} ∩ {w | w.im < halfWidth b} := by
      ext w
      simp [hUdef, abs_lt]
    rw [this]
    exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  have han : AnalyticOnNhd ℂ D U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => DifferentiableAt.differentiableWithinAt ?_)
      hUo
    exact ((hb.differentiableAt_faddeevPhiC hw).mul ((hb.differentiableAt_faddeevPhiC
      (show |(-w).im| < halfWidth b by rw [neg_im, abs_neg]; exact hw)).comp w
      differentiableAt_id.neg)).sub (by fun_prop)
  have h0 := hb.halfWidth_pos
  refine han.eqOn_zero_of_preconnected_of_frequently_eq_zero hUc.isPreconnected (z₀ := 0)
    (by simpa [hUdef] using h0) ?_ hz
  refine (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Filter.Tendsto (fun r : ℝ => (r : ℂ))
    (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ)).frequently ?_
  · exact ((continuous_ofReal.tendsto' 0 0 ofReal_zero)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using (ne_of_gt (show (0 : ℝ) < r from hr))
  · refine (Filter.Eventually.of_forall fun r : ℝ => ?_).frequently
    simp only [hD, AndersenKashaev.faddeevPhiC_mul_neg hb.re_pos r, sub_eq_zero]
    congr 1
    rw [hb.sq_add_inv_sq, originPhase]
    push_cast
    ring_nf

/-- The inversion formula at `r + ihs`. -/
theorem dilogAt_mul_neg {r s : ℝ} (hs : |s| < 1) :
    dilogAt b r s * dilogAt b (-r) (-s) = exp (I * (originPhase b : ℝ)) *
      exp (π * I * r ^ 2 - 2 * π * halfWidth b * r * s -
        π * I * halfWidth b ^ 2 * s ^ 2) := by
  rw [dilogAt, dilogAt, show ((-r : ℝ) : ℂ) + halfWidth b * (-s : ℝ) * I =
    -((r : ℂ) + halfWidth b * s * I) by push_cast; ring,
    hb.faddeevPhiC_mul_neg (hb.abs_im_lt hs)]
  congr 2
  ring_nf
  simp [I_sq, mul_assoc]
  ring

end IsParameter

end QuantisationTheory.FiveTwo

end
