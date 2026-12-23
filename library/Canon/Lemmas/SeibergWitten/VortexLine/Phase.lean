/-
The derivatives of the phases of complex functions.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The phase of a complex function

The phase of a complex function `f` is `f / |f|`. A phase `c` is a change of gauge, and the sum of
its derivative and of `i A c` measures how far it changes a connection by `A`.

## Main results

* `SeibergWitten.VortexLine.norm_fderiv_phase_le`: the phase of a function.
* `SeibergWitten.VortexLine.norm_fderiv_glue_le`: a phase between two phases.
-/

open Complex
open scoped ComplexConjugate Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} {p : E}

/-- The phase of a smooth function is smooth where the function does not vanish. -/
theorem contDiffAt_phase {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f p) (h0 : f p ≠ 0) :
    ContDiffAt ℝ n (fun x => f x / ‖f x‖) p := by
  simp only [div_eq_mul_inv]
  exact hf.mul ((ofRealCLM.contDiff.contDiffAt.comp p (hf.norm ℝ h0)).inv
    (ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)))

/-- The covariant derivative of the phase of a function. -/
theorem norm_fderiv_phase_le (hf : DifferentiableAt ℝ f p) (h0 : f p ≠ 0) (v : E) (A : ℝ) :
    ‖fderiv ℝ (fun x => f x / ‖f x‖) p v + I * A * (f p / ‖f p‖)‖ ≤
      ‖fderiv ℝ f p v + I * A * f p‖ / ‖f p‖ := by
  have hr0 : 0 < ‖f p‖ := norm_pos_iff.2 h0
  have hr : DifferentiableAt ℝ (fun x => (‖f x‖ : ℂ)) p :=
    ofRealCLM.differentiableAt.comp p (hf.norm ℝ h0)
  set u : E → ℂ := fun x => f x / ‖f x‖ with hu
  have hud : DifferentiableAt ℝ u p := by
    simp only [hu, div_eq_mul_inv]
    exact hf.mul (hr.inv (ofReal_ne_zero.2 hr0.ne'))
  have hf1 : f = fun x => (‖f x‖ : ℂ) * u x := funext fun x => by
    rcases eq_or_ne (f x) 0 with h | h
    · simp [hu, h]
    · rw [hu, mul_div_cancel₀ _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))]
  have hun : ‖u p‖ = 1 := by simp [hu, hr0.ne']
  have h1 : fderiv ℝ f p v = (fderiv ℝ (fun x => ‖f x‖) p v : ℂ) * u p +
      ‖f p‖ * fderiv ℝ u p v := by
    have h2 : fderiv ℝ (fun x => (‖f x‖ : ℂ)) p v = fderiv ℝ (fun x => ‖f x‖) p v :=
      congrArg (· v) (ofRealCLM.hasFDerivAt.comp p (hf.norm ℝ h0).hasFDerivAt).fderiv
    conv_lhs => rw [hf1]
    rw [fderiv_fun_mul hr hud]
    simp [h2]
    ring
  have h2 : (conj (u p) * fderiv ℝ u p v).re = 0 := by
    have h3 : (fun x => ‖u x‖ ^ 2) =ᶠ[𝓝 p] fun _ => 1 := by
      filter_upwards [hf.continuousAt.eventually_ne h0] with x hx
      simp [hu, hx]
    have h4 := congrArg (· v) (hud.hasFDerivAt.norm_sq.fderiv.symm.trans h3.fderiv_eq)
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, smul_apply] at h4
    simp at h4 ⊢
    linarith
  have h3 : u p * conj (u p) = 1 := by rw [mul_conj', hun]; norm_num
  have h4 : fderiv ℝ f p v + I * A * f p = u p * (fderiv ℝ (fun x => ‖f x‖) p v +
      ‖f p‖ * (conj (u p) * fderiv ℝ u p v + I * A)) := by
    linear_combination h1 + I * A * congrFun hf1 p - ‖f p‖ * fderiv ℝ u p v * h3
  have h5 : fderiv ℝ u p v + I * A * u p = u p * (conj (u p) * fderiv ℝ u p v + I * A) := by
    linear_combination -fderiv ℝ u p v * h3
  have h6 (x : ℂ) (hx : x.re = 0) : ‖x‖ = |x.im| := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hx]
    simp [Real.sqrt_sq_eq_abs]
  rw [show f p / ‖f p‖ = u p from rfl, h4, h5, norm_mul, norm_mul, hun, one_mul, one_mul,
    le_div_iff₀ hr0, h6 _ (by simpa using h2)]
  refine le_trans (le_of_eq ?_) (abs_im_le_norm _)
  simp only [add_im, ofReal_im, zero_add, im_ofReal_mul, abs_mul, abs_norm, mul_comm]

/-- The covariant derivative of a phase between two phases that are near each other. -/
theorem norm_fderiv_glue_le {c c' : E → ℂ} {χ : E → ℝ} {δ ε A : ℝ} {v : E}
    (hc : DifferentiableAt ℝ c p) (hc' : DifferentiableAt ℝ c' p) (hχ : DifferentiableAt ℝ χ p)
    (hn : ‖c p‖ = 1) (hχ0 : 0 ≤ χ p) (hχ1 : χ p ≤ 1) (hε : ‖c p - c' p‖ ≤ ε) (hε' : ε ≤ 1 / 2)
    (h : ‖fderiv ℝ c p v + I * A * c p‖ ≤ δ) (h' : ‖fderiv ℝ c' p v + I * A * c' p‖ ≤ δ) :
    1 / 2 ≤ ‖(1 - χ p) * c p + χ p * c' p‖ ∧
      ‖fderiv ℝ (fun x => ((1 - χ x) * c x + χ x * c' x) / ‖(1 - χ x) * c x + χ x * c' x‖) p v +
        I * A * (((1 - χ p) * c p + χ p * c' p) / ‖(1 - χ p) * c p + χ p * c' p‖)‖ ≤
          2 * (δ + ‖fderiv ℝ χ p v‖ * ε) := by
  set n : E → ℂ := fun x => (1 - χ x) * c x + χ x * c' x with hnd
  have h1 : 1 / 2 ≤ ‖n p‖ := by
    have h2 : c p = n p + χ p * (c p - c' p) := by
      simp only [hnd]
      ring
    have h3 : ‖(χ p : ℂ) * (c p - c' p)‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hχ0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hχ1).trans (hε.trans hε')
    have h4 := norm_add_le (n p) (χ p * (c p - c' p))
    rw [← h2, hn] at h4
    linarith
  have hχ' : DifferentiableAt ℝ (fun x => (χ x : ℂ)) p := ofRealCLM.differentiableAt.comp p hχ
  have hχd : fderiv ℝ (fun x => (χ x : ℂ)) p v = fderiv ℝ χ p v :=
    congrArg (· v) (ofRealCLM.hasFDerivAt.comp p hχ.hasFDerivAt).fderiv
  have hnd' : HasFDerivAt n _ p := ((hχ'.hasFDerivAt.const_sub 1).mul hc.hasFDerivAt).add
    (hχ'.hasFDerivAt.mul hc'.hasFDerivAt)
  have h2 : fderiv ℝ n p v + I * A * n p = (1 - χ p : ℝ) * (fderiv ℝ c p v + I * A * c p) +
      χ p * (fderiv ℝ c' p v + I * A * c' p) - fderiv ℝ χ p v * (c p - c' p) := by
    rw [hnd'.fderiv]
    simp [hχd, hnd]
    ring
  have h3 : ‖fderiv ℝ n p v + I * A * n p‖ ≤ δ + ‖fderiv ℝ χ p v‖ * ε := by
    rw [h2]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hχ0,
        Real.norm_of_nonneg (sub_nonneg.2 hχ1)]
      linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hχ1), mul_le_mul_of_nonneg_left h' hχ0]
    · rw [norm_mul, norm_real]
      exact mul_le_mul_of_nonneg_left hε (norm_nonneg _)
  refine ⟨h1, (norm_fderiv_phase_le hnd'.differentiableAt (norm_pos_iff.1 (by linarith))
    v A).trans ?_⟩
  rw [div_le_iff₀ (by linarith)]
  have h4 : 0 ≤ δ + ‖fderiv ℝ χ p v‖ * ε := (norm_nonneg _).trans h3
  nlinarith

/-- A phase between two phases that are near each other is near both. -/
theorem norm_glue_sub_le {x y : ℂ} {r ε : ℝ} (hx : ‖x‖ = 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (h : ‖x - y‖ ≤ ε) (h0 : (1 - r) * x + r * y ≠ 0) :
    ‖((1 - r) * x + r * y) / ‖(1 - r) * x + r * y‖ - x‖ ≤ 2 * ε := by
  set n : ℂ := (1 - r) * x + r * y with hn
  have h1 : ‖n - x‖ ≤ ε := by
    have h2 : n - x = -(r * (x - y)) := by
      rw [hn]
      ring
    rw [h2, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hr0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans h
  have h2 : ‖n / ‖n‖ - n‖ ≤ ε := by
    have h3 : n / ‖n‖ - n = n / ‖n‖ * (1 - ‖n‖ : ℝ) := by
      have h4 : (‖n‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
      push_cast
      field_simp
    rw [h3, norm_mul, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0), one_mul,
      norm_real, ← hx, norm_sub_rev]
    exact (abs_norm_sub_norm_le _ _).trans h1
  rw [← sub_add_sub_cancel _ n x, two_mul]
  exact (norm_add_le _ _).trans (add_le_add h2 h1)

end SeibergWitten.VortexLine
