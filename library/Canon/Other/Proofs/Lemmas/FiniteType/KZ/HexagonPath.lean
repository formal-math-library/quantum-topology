import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The path used in the proof of the hexagon relation

The segment `hexagonPath` from `1 / 2` to the fixed point `exp (π I / 3)` of `z ↦ 1 - z⁻¹`, its
image `hexagonImage` under that map, and a branch of the logarithm along the image. The segments
from `0` to either path avoid `1`.
-/

namespace Canon.KZ

open Complex

/-- The vertical segment from `1 / 2` to `exp (π I / 3)`. -/
noncomputable def hexagonPath (s : ℝ) : ℂ := 1 / 2 + s * (Real.sqrt 3 / 2) * I

theorem hexagonPath_re (s : ℝ) : (hexagonPath s).re = 1 / 2 := by simp [hexagonPath]

theorem hexagonPath_im (s : ℝ) : (hexagonPath s).im = s * (Real.sqrt 3 / 2) := by
  simp [hexagonPath]

theorem hexagonPath_zero : hexagonPath 0 = 1 / 2 := by simp [hexagonPath]

theorem hexagonPath_ne_zero (s : ℝ) : hexagonPath s ≠ 0 := fun h => by
  simpa [hexagonPath_re] using congrArg Complex.re h

theorem hexagonPath_sub_one_ne_zero (s : ℝ) : hexagonPath s - 1 ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp [hexagonPath_re] at this
  norm_num at this

theorem hexagonPath_mem_slitPlane (s : ℝ) : hexagonPath s ∈ slitPlane :=
  Or.inl (by rw [hexagonPath_re]; norm_num)

theorem hasDerivAt_hexagonPath (s : ℝ) :
    HasDerivAt hexagonPath ((Real.sqrt 3 / 2) * I) s := by
  unfold hexagonPath
  simpa [mul_assoc] using (((hasDerivAt_id s).ofReal_comp.mul_const
    ((Real.sqrt 3 / 2 : ℂ) * I)).const_add (1 / 2 : ℂ))

theorem hexagonPath_one_quadratic : hexagonPath 1 * hexagonPath 1 = hexagonPath 1 - 1 := by
  have h : (Real.sqrt 3 : ℂ) * Real.sqrt 3 = 3 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [hexagonPath, ofReal_one]
  linear_combination (1 / 4 : ℂ) * I * I * h + (3 / 4 : ℂ) * I_mul_I

/-- The image of `hexagonPath` under `z ↦ 1 - z⁻¹`. -/
noncomputable def hexagonImage (s : ℝ) : ℂ := 1 - (hexagonPath s)⁻¹

theorem hexagonImage_zero : hexagonImage 0 = -1 := by
  simp [hexagonImage, hexagonPath_zero]; norm_num

theorem hexagonImage_one : hexagonImage 1 = hexagonPath 1 := by
  have h := hexagonPath_ne_zero 1
  unfold hexagonImage
  field_simp
  linear_combination -hexagonPath_one_quadratic

theorem hexagonImage_ne_zero (s : ℝ) : hexagonImage s ≠ 0 := by
  intro h
  have h0 := hexagonPath_ne_zero s
  apply hexagonPath_sub_one_ne_zero s
  unfold hexagonImage at h
  field_simp at h
  linear_combination h

theorem hexagonPath_segment (s : ℝ) {t : ℝ} (ht : t < 2) : (t : ℂ) * hexagonPath s - 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [hexagonPath_re] at this
  linarith

theorem hexagonImage_segment (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) * hexagonImage s - 1 ≠ 0 := by
  intro h
  have h0 := hexagonPath_ne_zero s
  have e : (t : ℂ) * (hexagonPath s - 1) = hexagonPath s := by
    unfold hexagonImage at h
    field_simp at h
    linear_combination h
  have := congrArg Complex.re e
  simp [hexagonPath_re] at this
  linarith

theorem hasDerivAt_hexagonImage (s : ℝ) :
    HasDerivAt hexagonImage ((Real.sqrt 3 / 2) * I / hexagonPath s ^ 2) s := by
  have h := ((hasDerivAt_hexagonPath s).inv (hexagonPath_ne_zero s)).const_sub 1
  rw [neg_div, neg_neg] at h
  exact h

theorem neg_hexagonImage_mem_slitPlane (s : ℝ) : -hexagonImage s ∈ slitPlane := by
  rcases eq_or_ne s 0 with rfl | h
  · simp [hexagonImage_zero, one_mem_slitPlane]
  · refine Or.inr ?_
    simp [hexagonImage, hexagonPath_im, h, hexagonPath_ne_zero]

/-- The branch of the logarithm along `hexagonImage` that is `π I` at the start. -/
noncomputable def hexagonImageLog (s : ℝ) : ℂ := Complex.log (-hexagonImage s) + Real.pi * I

theorem hexagonImageLog_zero : hexagonImageLog 0 = Real.pi * I := by
  simp [hexagonImageLog, hexagonImage_zero]

theorem hexagonImageLog_one : hexagonImageLog 1 = Complex.log (hexagonPath 1) := by
  have him : 0 < (hexagonPath 1).im := by rw [hexagonPath_im]; positivity
  rw [hexagonImageLog, hexagonImage_one, Complex.log, Complex.log,
    arg_neg_eq_arg_sub_pi_of_im_pos him, norm_neg]
  push_cast
  ring

theorem hasDerivAt_hexagonImageLog (s : ℝ) :
    HasDerivAt hexagonImageLog
      ((Real.sqrt 3 / 2) * I / hexagonPath s ^ 2 / hexagonImage s) s := by
  have h := ((hasDerivAt_hexagonImage s).neg.clog_real (neg_hexagonImage_mem_slitPlane s))
  simp only [Pi.neg_apply, neg_div_neg_eq] at h
  exact h.add_const ((Real.pi : ℂ) * I)

end Canon.KZ
