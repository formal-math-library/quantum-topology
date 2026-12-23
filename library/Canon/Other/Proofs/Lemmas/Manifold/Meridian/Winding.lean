import Canon.Other.Proofs.Lemmas.Topology.LoopWinding
import Canon.Other.Proofs.Manifold.LinearOrientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Winding of a transverse function round a meridian circle

A function on space with values in the plane that vanishes only on the vertical axis and whose
differential at the origin carries the horizontal plane to the plane preserving orientation winds
once along the unit circle of the horizontal plane.
-/

noncomputable section

open Complex Filter Real
open scoped Topology

namespace Canon

/-- The unit circle of the horizontal plane in space, of period one. -/
def horizontalCircle (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0]

lemma continuous_horizontalCircle : Continuous horizontalCircle := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

lemma periodic_horizontalCircle : Function.Periodic horizontalCircle 1 := fun t => by
  simp [horizontalCircle, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma norm_horizontalCircle (t : ℝ) : ‖horizontalCircle t‖ = 1 := by
  simp [horizontalCircle, EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- An orientation-preserving linear map of the plane carries the circle to a loop of winding
one. -/
lemma hasLogShift_ellipse {u v : ℂ} (h : 0 < ((starRingEnd ℂ) u * v).im) :
    HasLogShift (fun t => (Real.cos (2 * π * t) : ℂ) * u + (Real.sin (2 * π * t) : ℂ) * v) 1 := by
  set a : ℂ := (u - I * v) / 2 with ha
  set b : ℂ := (u + I * v) / 2 with hb
  have hlt : ‖b‖ < ‖a‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ha, hb]
    simp [normSq_apply] at h ⊢
    nlinarith
  have ha0 : a ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (norm_nonneg _) hlt)
  have hg : ∀ t : ℝ, 1 + b / a * exp (-2 * t * (2 * π * I)) ∈ slitPlane := fun t => by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have hn : ‖b / a * exp (-2 * t * (2 * π * I))‖ < 1 := by
      rw [norm_mul, norm_div, Complex.norm_exp]
      simpa using (div_lt_one (norm_pos_iff.2 ha0)).2 hlt
    have := (abs_re_le_norm (b / a * exp (-2 * t * (2 * π * I)))).trans_lt hn
    simp only [add_re, one_re]
    linarith [(abs_lt.1 this).1]
  have hp : Function.Periodic (fun t : ℝ => 1 + b / a * exp (-2 * t * (2 * π * I))) 1 :=
    fun t => by
    have : -2 * ((t + 1 : ℝ) : ℂ) * (2 * π * I) =
        -2 * (t : ℂ) * (2 * π * I) + ((-2 : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
    show 1 + b / a * _ = 1 + b / a * _
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have key := ((hasLogShift_exp 0 1).const_mul ha0).mul_slitPlane (by fun_prop) hp hg
  convert key using 1
  funext t
  have e1 : exp (0 + (t : ℂ) * (((1 : ℤ) : ℂ) * (2 * π * I))) =
      Real.cos (2 * π * t) + Real.sin (2 * π * t) * I := by
    rw [show (0 : ℂ) + (t : ℂ) * (((1 : ℤ) : ℂ) * (2 * π * I)) = ((2 * π * t : ℝ) : ℂ) * I by
      push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have e2 : exp (-2 * (t : ℂ) * (2 * π * I)) *
      exp (0 + (t : ℂ) * (((1 : ℤ) : ℂ) * (2 * π * I))) =
      Real.cos (2 * π * t) - Real.sin (2 * π * t) * I := by
    rw [← Complex.exp_add, show -2 * (t : ℂ) * (2 * π * I) +
      (0 + (t : ℂ) * (((1 : ℤ) : ℂ) * (2 * π * I))) = ((-(2 * π * t) : ℝ) : ℂ) * I by
        push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  calc (Real.cos (2 * π * t) : ℂ) * u + (Real.sin (2 * π * t) : ℂ) * v
      = a * (Real.cos (2 * π * t) + Real.sin (2 * π * t) * I) +
        b * (Real.cos (2 * π * t) - Real.sin (2 * π * t) * I) := by
        rw [ha, hb]; linear_combination ((Real.sin (2 * π * t) : ℂ) * v) * I_sq
    _ = _ := by rw [← e2, ← e1]; field_simp

/-- A function that vanishes only on the vertical axis and is differentiable at the origin, with
the horizontal part of the differential orientation-preserving, winds once round the axis. -/
theorem hasLogShift_horizontalCircle {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ} (hc : Continuous f) (hd : HasFDerivAt f L 0)
    (h0 : f 0 = 0) (hz : ∀ x, f x = 0 → x 0 = 0 ∧ x 1 = 0)
    (hL : 0 < ((starRingEnd ℂ) (L !₂[1, 0, 0]) * L !₂[0, 1, 0]).im) :
    HasLogShift (fun t => f (horizontalCircle t)) 1 := by
  have hlin : ∀ t, L (horizontalCircle t) = (Real.cos (2 * π * t) : ℂ) * L !₂[1, 0, 0] +
      (Real.sin (2 * π * t) : ℂ) * L !₂[0, 1, 0] := fun t => by
    rw [show horizontalCircle t = Real.cos (2 * π * t) • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))
        + Real.sin (2 * π * t) • !₂[0, 1, 0] by
      ext i; fin_cases i <;> simp [horizontalCircle], map_add, map_smul, map_smul]
    simp [Complex.real_smul]
  have hw : HasLogShift (fun t => L (horizontalCircle t)) 1 := by
    simpa only [hlin] using hasLogShift_ellipse hL
  let R : EuclideanSpace ℝ (Fin 3) → ℂ := fun h => ‖h‖⁻¹ • (f h - L h)
  have hR : Continuous R := by
    rw [continuous_iff_continuousAt]
    intro h
    rcases eq_or_ne h 0 with rfl | hh
    · have := hasFDerivAt_iff_tendsto.1 hd
      simp only [h0, sub_zero] at this
      rw [ContinuousAt, show R 0 = 0 by simp [R], tendsto_zero_iff_norm_tendsto_zero]
      simpa [R, norm_smul, Real.norm_eq_abs] using this
    · exact ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hh)).smul
        (hc.continuousAt.sub L.continuous.continuousAt))
  let s' : ℝ → ℝ := fun s => max 0 (min 1 s)
  let F : ℝ → ℝ → ℂ := fun s t =>
    L (horizontalCircle t) + R (s' s • horizontalCircle t)
  have hFc : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun p : ℝ × ℝ => horizontalCircle p.2 :=
      continuous_horizontalCircle.comp continuous_snd
    exact (L.continuous.comp h1).add
      (hR.comp ((by fun_prop : Continuous fun p : ℝ × ℝ => s' p.1).smul h1))
  have hFp : ∀ s, Function.Periodic (F s) 1 := fun s t => by
    simp only [F, periodic_horizontalCircle t]
  have hF0 : ∀ s t, F s t ≠ 0 := fun s t => by
    rcases eq_or_ne (s' s) 0 with h | h
    · simp only [F, h, zero_smul, R, norm_zero, inv_zero, add_zero]
      obtain ⟨θ, -, hθ, -⟩ := hw
      exact ne_of_eq_of_ne (hθ t).symm (Complex.exp_ne_zero _)
    · have hpos : 0 < s' s := lt_of_le_of_ne (le_max_left _ _) h.symm
      have hne : f (s' s • horizontalCircle t) ≠ 0 := fun e => by
        obtain ⟨e0, e1⟩ := hz _ e
        simp [horizontalCircle, h] at e0 e1
        have := Real.sin_sq_add_cos_sq (2 * π * t)
        simp [e0, e1] at this
      simp only [F, R, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, norm_horizontalCircle,
        mul_one,
        map_smul, smul_sub, smul_smul, inv_mul_cancel₀ h, one_smul]
      simpa using smul_ne_zero (inv_ne_zero h) hne
  have ha : HasLogShift (F 0) 1 := by
    simpa [F, R, s'] using hw
  have := hasLogShift_of_homotopy hFc hFp hF0 ha 1
  simpa [F, R, s', norm_horizontalCircle] using this

end Canon

end
