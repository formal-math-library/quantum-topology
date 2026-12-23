/-
The difference of two fields P exp g in a linear tube.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeForm

/-!
# Differences of fields in a tube

The fields of `P exp g` for two functions `g` differ by the difference of the functions and its
derivatives.

## Main results

* `SeibergWitten.VortexEnd.norm_tubeForm_sub_le_add`: the connections.
* `SeibergWitten.VortexEnd.norm_tubeSpinor_sub_le`: the spinors.
-/

open Complex Polynomial SeibergWitten.PlaneVortex SeibergWitten.VortexSurface
open scoped Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ ν k ρ s : ℝ} {p : ℝ × ℂ} {c : ℂ × ℂ} {g g' : ℂ → ℂ → ℝ}

/-- **The connections** of two functions in a tube, with the derivatives along the fibres. -/
theorem norm_tubeForm_sub_le_add (hρ : 0 ≤ ρ) (hc : flatPoint ν ρ s p = c)
    (hg : DifferentiableAt ℝ (fun c : ℂ × ℂ => g c.1 c.2) c)
    (hg' : DifferentiableAt ℝ (fun c : ℂ × ℂ => g' c.1 c.2) c) :
    ‖tubeForm ν k ρ g s p - tubeForm ν k ρ g' s p‖ ≤
      4 * (‖fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2 - g' c.1 c.2) c‖ +
        ρ * ‖fderiv ℝ (fun w => g c.1 w - g' c.1 w) c.2‖) := by
  subst hc
  set c := flatPoint ν ρ s p
  have h1 := tubeForm_eq (k := k) hg
  have h2 := tubeForm_eq (k := k) hg'
  have h3 : fderiv ℝ (fun w => g c.1 w - g' c.1 w) c.2 =
      fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2 - g' c.1 c.2) c ∘L ContinuousLinearMap.inr ℝ ℂ ℂ :=
    (HasFDerivAt.comp (g := fun c : ℂ × ℂ => g c.1 c.2 - g' c.1 c.2) (f := fun w => (c.1, w)) c.2
      (hg.sub hg').hasFDerivAt (hasFDerivAt_prodMk_right c.1 c.2)).fderiv
  rw [h3, fderiv_fun_sub hg hg']
  set L := fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2) c
  set L' := fderiv ℝ (fun c : ℂ × ℂ => g' c.1 c.2) c
  have h4 (v : ℂ) (hv : ‖v‖ = 1) : (L (v, 0) - L' (v, 0)) ^ 2 ≤ ‖L - L'‖ ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    refine pow_le_pow_left₀ (norm_nonneg _) (((L - L').le_opNorm (v, 0)).trans_eq ?_) 2
    simp [hv]
  have h5 (w : ℂ) (hw : ‖w‖ = 1) : (L (0, w) - L' (0, w)) ^ 2 ≤
      ‖(L - L') ∘L ContinuousLinearMap.inr ℝ ℂ ℂ‖ ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    refine pow_le_pow_left₀ (norm_nonneg _) ((((L - L') ∘L
      ContinuousLinearMap.inr ℝ ℂ ℂ).le_opNorm w).trans_eq ?_) 2
    rw [hw, mul_one]
  have h6 : (exp (ν * p.1 * I)).re ^ 2 + (exp (ν * p.1 * I)).im ^ 2 = 1 := by
    rw [← ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_sq_add_sin_sq]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Quaternion.re_sub,
    Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, h1, h2]
  have h7 := h4 I (by simp)
  have h8 := h4 1 (by simp)
  have h9 := mul_le_mul_of_nonneg_left (h5 I (by simp)) (sq_nonneg ρ)
  have h10 := mul_le_mul_of_nonneg_left (h5 1 (by simp)) (sq_nonneg ρ)
  set M := ‖L - L'‖
  set N := ‖(L - L') ∘L ContinuousLinearMap.inr ℝ ℂ ℂ‖
  have h11 : 0 ≤ M * (ρ * N) := by positivity
  refine le_trans (le_of_eq ?_) (by linarith [sq_nonneg M, sq_nonneg (ρ * N)] :
    4 * ((L (I, 0) - L' (I, 0)) ^ 2 + (L (1, 0) - L' (1, 0)) ^ 2 +
      ρ ^ 2 * (L (0, I) - L' (0, I)) ^ 2 + ρ ^ 2 * (L (0, 1) - L' (0, 1)) ^ 2) ≤ _)
  simp
  linear_combination 4 * ρ ^ 2 * ((L (0, I) - L' (0, I)) ^ 2 + (L (0, 1) - L' (0, 1)) ^ 2) * h6

/-- **The spinors** of two functions in a tube. -/
theorem norm_tubeSpinor_sub_le (hρ : 0 ≤ ρ) {P : ℂ → ℂ[X]} (hc : flatPoint ν ρ s p = c)
    (h : |g c.1 c.2 - g' c.1 c.2| ≤ 1) :
    ‖tubeSpinor κ ν k ρ P g s p - tubeSpinor κ ν k ρ P g' s p‖ ≤
      ρ * √(2 * κ) * (2 * ‖endSection P g' c.1 c.2‖ * |g c.1 c.2 - g' c.1 c.2|) := by
  have h1 (z w : ℂ) : orbitSpinor z - orbitSpinor w = orbitSpinor (z - w) := by
    ext <;> simp [orbitSpinor_components]
    ring
  have h2 : ‖exp (k * p.1 * I)‖ = 1 := by rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  have h3 : endSection P g c.1 c.2 - endSection P g' c.1 c.2 =
      endSection P g' c.1 c.2 * (Real.exp (g c.1 c.2 - g' c.1 c.2) - 1 : ℝ) := by
    rw [endSection, endSection, Real.exp_sub]
    push_cast
    field_simp [exp_ne_zero]
  rw [tubeSpinor, tubeSpinor, hc, ← smul_sub, h1, ← mul_sub, h3, norm_smul, norm_orbitSpinor,
    Real.norm_of_nonneg (by positivity : 0 ≤ ρ * √(2 * κ)), norm_mul, h2, one_mul, norm_mul,
    norm_real]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le h) (norm_nonneg _)).trans_eq (by ring)

/-- The values of functions near the potentials. -/
theorem IsNearPotential.abs_sub_le {τ φ S ε : ℝ} {P : ℂ → ℂ[X]}
    (hg : IsNearPotential κ ρ τ φ S ε P g) (hρ : ρ ≠ 0) {b : ℂ} (hb : S < b.re) (w : ℂ) :
    |g b w - potential κ (P b) w| ≤ ε := by
  have h1 := hg.norm_le 0 b w (by norm_num) hb
  rwa [norm_iteratedFDeriv_zero, mul_div_cancel_left₀ b (ofReal_ne_zero.2 hρ)] at h1

end SeibergWitten.VortexEnd
