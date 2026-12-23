import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.SinLog
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The potential at `v` and at `1 - v`

`sinPotential v + sinPotential (1 - v)` is constant, with real part `- log 2`.
-/

noncomputable section

open Complex Filter Topology MeasureTheory

namespace QuantumGroup.SixJAsymptotic

/-- On the real interval the logarithm is real. -/
theorem sinLog_ofReal {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    sinLog x = (Real.log (Real.sin (Real.pi * x)) : ℂ) := by
  have hx : (x : ℂ) ∈ unitStrip := show |(x : ℂ).re| < 1 by
    rw [ofReal_re, abs_of_pos h0]; exact h1
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
  have him : (sinLog x).im = 0 := by
    rw [sinLog_im (by simpa using h0.le) (by simpa using h1) (by simp) hx0, sineAngle, ofReal_re,
      ofReal_im, ofReal_zero, mul_zero, zero_mul, add_zero, ← ofReal_mul, ← ofReal_sin,
      arg_ofReal_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (mul_le_of_le_one_right Real.pi_pos.le h1.le))]
  have e := congrArg Complex.re (exp_sinLog hx hx0)
  rw [exp_re, him, Real.cos_zero, mul_one, ← ofReal_mul, ← ofReal_sin, ofReal_re] at e
  exact Complex.ext (by rw [ofReal_re, ← e, Real.log_exp]) (by rw [him, ofReal_im])

/-- The potential at the midpoint. -/
theorem sinRate_half : sinRate (1 / 2 : ℂ) = -Real.log 2 / 2 := by
  have hcont : ContinuousOn (fun x : ℝ => sinRate x) (Set.Icc 0 (1 / 2)) :=
    continuousOn_sinRate.comp continuous_ofReal.continuousOn fun x hx =>
      show |(x : ℂ).re| < 1 by rw [ofReal_re, abs_of_nonneg hx.1]; linarith [hx.2]
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun x : ℝ => sinRate x) (Real.log (Real.sin (Real.pi * x))) x := fun x hx => by
    have h := (hasDerivAt_sinPotential (v := (x : ℂ))
      (show |(x : ℂ).re| < 1 by rw [ofReal_re, abs_of_pos hx.1]; linarith [hx.2])
      (Or.inl (by simpa using hx.1))).comp_ofReal
    exact (reCLM.hasFDerivAt.comp_hasDerivAt x h).congr_deriv
      (by simp [sinLog_ofReal hx.1 (show x < 1 by linarith [hx.2])])
  have hint : IntervalIntegrable (fun x => Real.log (Real.sin (Real.pi * x))) volume 0 (1 / 2) := by
    have := (intervalIntegrable_log_sin (a := 0) (b := Real.pi / 2)).comp_mul_left (c := Real.pi)
    simpa [Function.comp_def, div_right_comm, Real.pi_ne_zero] using this
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv hint
  rw [intervalIntegral.integral_comp_mul_left (fun y => Real.log (Real.sin y)) Real.pi_ne_zero,
    mul_zero, show Real.pi * (1 / 2) = Real.pi / 2 by ring, integral_log_sin_zero_pi_div_two,
    smul_eq_mul] at key
  have h0 : sinRate ((0 : ℝ) : ℂ) = 0 := by simp [sinRate, sinPotential, sincPrim, sinPrimTerm]
  rw [h0, sub_zero] at key
  push_cast at key
  rw [← key]
  field_simp

/-- **Reflection at `1 / 2`.** -/
theorem sinRate_one_sub {v : ℂ} (h0 : 0 < v.re) (h1 : v.re < 1) (h2 : 0 ≤ v.im) :
    sinRate (1 - v) = -Real.log 2 - sinRate v := by
  set S : Set ℂ := (re ⁻¹' Set.Ioo 0 1) ∩ (im ⁻¹' Set.Ici 0)
  have hS : Convex ℝ S := ((convex_Ioo 0 1).linear_preimage reLm).inter
    ((convex_Ici 0).linear_preimage imLm)
  have hd : ∀ w ∈ S, HasDerivWithinAt (fun z => sinPotential z + sinPotential (1 - z)) 0 S w := by
    rintro w ⟨⟨a0, a1⟩, b0 : 0 ≤ w.im⟩
    have hw : w ∈ unitStrip ∧ w ∈ slitPlane :=
      ⟨show |w.re| < 1 by rw [abs_of_pos a0]; exact a1, Or.inl a0⟩
    have hw' : 1 - w ∈ unitStrip ∧ 1 - w ∈ slitPlane :=
      ⟨show |(1 - w).re| < 1 by rw [sub_re, one_re, abs_of_pos (sub_pos.2 a1)]; linarith,
        Or.inl (by rw [sub_re, one_re]; linarith)⟩
    have hz : sinLog (1 - w) = sinLog w := by
      have hne : w ≠ 0 := slitPlane_ne_zero hw.2
      have hne' : 1 - w ≠ 0 := slitPlane_ne_zero hw'.2
      apply Complex.ext
      · have e := congrArg (‖·‖) (show exp (sinLog (1 - w)) = exp (sinLog w) by
          rw [exp_sinLog hw.1 hne, exp_sinLog hw'.1 hne', mul_sub, mul_one, sin_pi_sub])
        simpa [norm_exp] using e
      · have hu : (starRingEnd ℂ) (1 - w) ∈ unitStrip ∧ (starRingEnd ℂ) (1 - w) ∈ slitPlane :=
          ⟨show |((starRingEnd ℂ) (1 - w)).re| < 1 by
            rw [conj_re, sub_re, one_re, abs_of_pos (sub_pos.2 a1)]; linarith,
          Or.inl (by rw [conj_re, sub_re, one_re]; linarith)⟩
        rw [show 1 - w = (starRingEnd ℂ) ((starRingEnd ℂ) (1 - w)) from (conj_conj _).symm,
          (sinLog_conj hu.1 hu.2).1, conj_im, sinLog_im (by simp; linarith) (by simp; linarith)
            (by simp; linarith) (fun h => hne' (by simpa using congrArg (starRingEnd ℂ) h)), sinLog_im a0.le a1 b0 hne]
        simp [sineAngle_one_sub ⟨a0.le, a1⟩ a0]
    refine (((hasDerivAt_sinPotential hw.1 hw.2).add
      ((hasDerivAt_sinPotential hw'.1 hw'.2).comp w ((hasDerivAt_id w).const_sub 1))).congr_deriv
      ?_).hasDerivWithinAt
    rw [hz]
    ring
  have key := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0) (fun _ _ => by simp)
    (show (1 / 2 : ℂ) ∈ S by simp [S]; norm_num) (show v ∈ S from ⟨⟨h0, h1⟩, h2⟩)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at key
  have := congrArg Complex.re key
  simp only [add_re] at this
  norm_num at this
  have hh := sinRate_half
  simp only [sinRate] at hh ⊢
  norm_num at hh
  linarith

end QuantumGroup.SixJAsymptotic
