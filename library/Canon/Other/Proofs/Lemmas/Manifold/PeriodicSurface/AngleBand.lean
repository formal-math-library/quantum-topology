import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.RealDeriv

/-!
# An angular form confined to a band

A closed real one-form on the punctured plane which is a multiple of the angle near the origin
and is carried by a band above it: it vanishes off a vertical strip and below the origin.

## Main results

* `Canon.exists_bandForm`
-/

noncomputable section

open Set Filter Complex
open scoped ContDiff Topology

namespace Canon

/-- A smooth step from zero to one across `(-1, 1)`. -/
def bandStep (x : ℝ) : ℝ := Real.smoothTransition ((x + 1) / 2)

theorem contDiff_bandStep : ContDiff ℝ ∞ bandStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

theorem bandStep_of_le {x : ℝ} (hx : x ≤ -1) : bandStep x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem bandStep_of_ge {x : ℝ} (hx : 1 ≤ x) : bandStep x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem deriv_bandStep_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) : deriv bandStep x = 0 := by
  rcases lt_abs.1 hx with h | h
  · have : bandStep =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      eventually_of_mem (Ioi_mem_nhds h) fun y hy ↦ bandStep_of_ge (le_of_lt hy)
    simp [this.deriv_eq]
  · have : bandStep =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (Iio_mem_nhds (by linarith : x < -1)) fun y hy ↦
        bandStep_of_le (le_of_lt hy)
    simp [this.deriv_eq]

private theorem hasFDerivAt_arg_mul {c z : ℂ} (h : c * z ∈ slitPlane) :
    HasFDerivAt (fun y ↦ arg (c * y)) (imCLM.comp (z⁻¹ • (1 : ℂ →L[ℝ] ℂ))) z := by
  obtain ⟨hc, hz⟩ := mul_ne_zero_iff.1 (slitPlane_ne_zero h)
  have h1 : HasFDerivAt (fun y : ℂ ↦ c * y) (c • (1 : ℂ →L[ℝ] ℂ)) z :=
    (hasFDerivAt_id z).const_mul c
  have h2 := imCLM.hasFDerivAt.comp z ((hasStrictFDerivAt_log_real h).hasFDerivAt.comp z h1)
  rw [show (imCLM ∘ log ∘ fun y ↦ c * y) = fun y ↦ arg (c * y) from
    funext fun y ↦ log_im _] at h2
  refine h2.congr_fderiv ?_
  ext w
  show ((c * z)⁻¹ * (c * w)).im = (z⁻¹ * w).im
  congr 1
  field_simp

private theorem contDiffAt_arg_mul {c z : ℂ} (h : c * z ∈ slitPlane) :
    ContDiffAt ℝ ∞ (fun y ↦ arg (c * y)) z := by
  have h1 := (imCLM.contDiff (n := ∞)).contDiffAt.comp z
    (((contDiffAt_log h (n := ∞)).restrict_scalars ℝ).comp z
      ((contDiff_id (𝕜 := ℝ)).const_smul c).contDiffAt)
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (log_im _).symm)

/-- A closed one-form on the punctured plane, minus the angle over `2π` in the unit disc, carried by
the strip of half-width two above the origin, where it is the differential of the step. -/
theorem exists_bandForm : ∃ ν : ℂ → ℂ →L[ℝ] ℝ,
    (∀ z, normSq z < 1 → ∀ w, ν z w = -(w / z).im / (2 * Real.pi)) ∧
    (∀ z : ℂ, 2 ≤ |z.re| ∨ z.im ≤ -2 → ν z = 0) ∧
    (∀ z : ℂ, 2 ≤ z.im → ∀ w, ν z w = deriv bandStep z.re * w.re) ∧
    ∀ z ≠ 0, ∃ (U : Set ℂ) (Φ : ℂ → ℝ), IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Φ U ∧
      ∀ y ∈ U, fderiv ℝ Φ y = ν y := by
  let T : ℂ → ℝ := fun z ↦ 2 * Real.pi * (1 - bandStep z.re) - Real.pi
  let q₁ : ℂ → ℝ := fun z ↦ arg (-I * z) - T z
  let q₂ : ℂ → ℝ := fun z ↦ arg (I * z)
  let q : ℂ → ℝ := fun z ↦ if 0 < z.im then q₁ z else q₂ z
  let χ : ℂ → ℝ := fun z ↦ Real.smoothTransition (normSq z - 2)
  let G : ℂ → ℝ := fun z ↦ χ z * q z
  have hslit : ∀ z : ℂ, z.im < 0 ∨ 1 < |z.re| → I * z ∈ slitPlane := by
    intro z hz
    rw [mem_slitPlane_iff]
    rcases hz with hz | hz
    · exact .inl (by simp; linarith)
    · exact .inr (by simp; intro h; simp [h] at hz; linarith)
  have hU1 : ∀ z : ℂ, 0 < z.im → -I * z ∈ slitPlane := fun z hz ↦
    mem_slitPlane_iff.2 (.inl (by simpa using hz))
  have hq₁ : ∀ z : ℂ, 0 < z.im → q =ᶠ[𝓝 z] q₁ := fun z hz ↦
    eventually_of_mem ((isOpen_lt continuous_const continuous_im).mem_nhds hz) fun y hy ↦
      if_pos hy
  have hq₂ : ∀ z : ℂ, z.im < 0 ∨ 1 < |z.re| → q =ᶠ[𝓝 z] q₂ := by
    intro z hz
    refine eventually_of_mem (((isOpen_lt continuous_im continuous_const).union
      (isOpen_lt continuous_const continuous_re.abs)).mem_nhds hz) fun y hy ↦ ?_
    simp only [q]
    split_ifs with hy0
    · have hy1 : 1 < |y.re| := hy.resolve_left (not_lt.2 hy0.le)
      simp only [q₁, q₂, T]
      rw [show I * y = -(-I * y) by ring]
      rcases lt_abs.1 hy1 with h | h
      · rw [arg_neg_eq_arg_add_pi_of_im_neg (by simp; linarith), bandStep_of_ge h.le]
        ring
      · rw [arg_neg_eq_arg_sub_pi_of_im_pos (by simp; linarith), bandStep_of_le (by linarith)]
        ring
    · rfl
  have hregion : ∀ z : ℂ, 1 < normSq z → 0 < z.im ∨ (z.im < 0 ∨ 1 < |z.re|) := by
    intro z hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact .inr (.inl h)
    · refine .inr (.inr ?_)
      rw [normSq_apply, h, ← abs_mul_abs_self z.re] at hz
      nlinarith [abs_nonneg z.re]
    · exact .inl h
  have hT : ∀ z : ℂ, HasFDerivAt T ((-(2 * Real.pi) * deriv bandStep z.re) • reCLM) z := by
    intro z
    have h := ((contDiff_bandStep.differentiable (by simp)).differentiableAt.hasDerivAt
      (x := z.re)).comp_hasFDerivAt z reCLM.hasFDerivAt
    have h' := ((h.const_sub 1).const_mul (2 * Real.pi)).sub_const Real.pi
    refine h'.congr_fderiv ?_
    ext w
    simp
    ring
  have hGzero : ∀ z : ℂ, normSq z < 2 → G =ᶠ[𝓝 z] fun _ ↦ 0 := fun z hz ↦
    eventually_of_mem ((isOpen_lt continuous_normSq continuous_const).mem_nhds hz) fun y hy ↦ by
      simp only [G, χ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (le_of_lt hy)), zero_mul]
  have hGone : ∀ z : ℂ, 3 < normSq z → G =ᶠ[𝓝 z] q := fun z hz ↦
    eventually_of_mem ((isOpen_lt continuous_const continuous_normSq).mem_nhds hz) fun y hy ↦ by
      have hy' : (3 : ℝ) < normSq y := hy
      simp only [G, χ, Real.smoothTransition.one_of_one_le (show 1 ≤ normSq y - 2 by linarith),
        one_mul]
  have hG : ContDiff ℝ ∞ G := by
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : normSq z < 2
    · exact contDiffAt_const.congr_of_eventuallyEq (hGzero z hz)
    have hχ : ContDiffAt ℝ ∞ χ z := by
      have : χ = fun z ↦ Real.smoothTransition (z.re * z.re + z.im * z.im - 2) := by
        funext z
        simp [χ, normSq_apply]
      rw [this]
      exact (Real.smoothTransition.contDiff.comp (((reCLM.contDiff.mul reCLM.contDiff).add
        (imCLM.contDiff.mul imCLM.contDiff)).sub contDiff_const)).contDiffAt
    refine hχ.mul ?_
    rcases hregion z (by linarith) with h | h
    · exact ((contDiffAt_arg_mul (hU1 z h)).sub ((contDiff_const.mul (contDiff_const.sub
        (contDiff_bandStep.comp reCLM.contDiff))).sub contDiff_const).contDiffAt
          ).congr_of_eventuallyEq
        (hq₁ z h)
    · exact (contDiffAt_arg_mul (hslit z h)).congr_of_eventuallyEq (hq₂ z h)
  refine ⟨fun z ↦ (-(2 * Real.pi)⁻¹) • (imCLM.comp (z⁻¹ • (1 : ℂ →L[ℝ] ℂ)) - fderiv ℝ G z),
    fun z hz w ↦ ?_, fun z hz ↦ ?_, fun z hz w ↦ ?_, fun z hz ↦ ?_⟩
  · show -(2 * Real.pi)⁻¹ * ((z⁻¹ * w).im - fderiv ℝ G z w) = _
    simp only [(hGzero z (by linarith)).fderiv_eq, fderiv_fun_const, Pi.zero_apply,
      div_eq_inv_mul w z,
      zero_apply, sub_zero]
    ring
  · have hn : 3 < normSq z := by
      rw [normSq_apply, ← abs_mul_abs_self z.re]
      rcases hz with h | h <;> nlinarith [abs_nonneg z.re]
    have h' : z.im < 0 ∨ 1 < |z.re| := by
      rcases hz with h | h
      · exact .inr (by linarith)
      · exact .inl (by linarith)
    simp [((hGone z hn).trans (hq₂ z h')).fderiv_eq, q₂,
      (hasFDerivAt_arg_mul (hslit z h')).fderiv]
  · have hn : 3 < normSq z := by
      rw [normSq_apply]
      nlinarith
    have h1 := (hasFDerivAt_arg_mul (hU1 z (by linarith))).sub (hT z)
    show -(2 * Real.pi)⁻¹ * ((z⁻¹ * w).im - fderiv ℝ G z w) = _
    rw [((hGone z hn).trans (hq₁ z (by linarith))).fderiv_eq, show fderiv ℝ q₁ z = _ from h1.fderiv]
    simp
    field_simp
  · obtain ⟨c, hc⟩ : ∃ c : ℂ, c * z ∈ slitPlane := ⟨z⁻¹, by simp [hz]⟩
    have hU : IsOpen {y : ℂ | c * y ∈ slitPlane} :=
      isOpen_slitPlane.preimage (continuous_const_mul c)
    refine ⟨{y | c * y ∈ slitPlane}, fun y ↦ -(2 * Real.pi)⁻¹ * (arg (c * y) - G y), hU, hc,
      contDiffOn_const.mul (ContDiffOn.sub (fun y hy ↦ (contDiffAt_arg_mul hy).contDiffWithinAt)
        hG.contDiffOn), fun y hy ↦ ?_⟩
    exact (((hasFDerivAt_arg_mul hy).sub
      ((hG.differentiable (by simp)) y).hasFDerivAt).const_mul (-(2 * Real.pi)⁻¹)).fderiv

end Canon

end
