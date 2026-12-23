/-
A unit complex number that turns once around the knot and once around an axis.
-/
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumTube

/-!
# A phase on the space of orbits

The orbits of a weighted circle action on the 3-sphere are given by the orbit coordinate `ζ` in the
extended plane, with the torus knot at `ζ = 1` and the exceptional orbits at `0` and `∞`.  There is
a smooth unit complex number `P ζ` which is the direction of `(1 - ζ) / (1 + ζ)` near the knot, the
inverse direction of `ζ` near `0`, and `1` near `∞`.

## Main results

* `Manifold3.TorusKnotLens.exists_phase`: the phase.
-/

open scoped ContDiff
open Manifold3.WeightedAction Manifold3.TorusKnotSum

noncomputable section

namespace Manifold3.TorusKnotLens

/-- The number `2 Re ζ / (1 + ‖ζ‖²)` is small for small and for large `ζ`. -/
theorem abs_height_le (ζ : ℂ) : |2 * ζ.re / (1 + ‖ζ‖ ^ 2)| * ‖ζ‖ ≤ 2 ∧
    |2 * ζ.re / (1 + ‖ζ‖ ^ 2)| ≤ 2 * ‖ζ‖ := by
  have h := Complex.abs_re_le_norm ζ
  have h1 : 0 < 1 + ‖ζ‖ ^ 2 := by positivity
  rw [abs_div, abs_of_pos h1, abs_mul, abs_two]
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ h1]
    nlinarith [norm_nonneg ζ, abs_nonneg ζ.re]
  · rw [div_le_iff₀ h1]
    nlinarith [norm_nonneg ζ, abs_nonneg ζ.re, pow_nonneg (norm_nonneg ζ) 3]

/-- **The phase.**  A unit complex number that depends smoothly on `ζ ≠ 0, 1`: the direction of `d`
at `ζ = (1 - d) / (1 + d)` for `‖d‖ < κ`, the inverse direction of `ζ` near `0` and `1` near `∞`. -/
theorem exists_phase {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) : ∃ (P : ℂ → ℂ) (N : ℝ), 1 < N ∧
    (∀ ζ, ζ ≠ 0 → ζ ≠ 1 → ContDiffAt ℝ ∞ P ζ ∧ ‖P ζ‖ = 1) ∧
    (∀ d, d ≠ 0 → ‖d‖ < κ → P ((1 - d) / (1 + d)) = dir d) ∧
    (∀ ζ, ζ ≠ 0 → ‖ζ‖ ≤ N⁻¹ → P ζ = (dir ζ)⁻¹) ∧ ∀ ζ, N ≤ ‖ζ‖ → P ζ = 1 := by
  set M : ℝ := 4 / (1 - κ ^ 2) with hM
  have hκ : 0 < 1 - κ ^ 2 := by nlinarith
  have hM1 : 1 ≤ M := by
    rw [hM, le_div_iff₀ hκ]
    nlinarith
  have hM0 : 0 < M := by linarith
  set α : ℂ → ℝ := fun ζ => Real.smoothTransition (2 - ‖ζ‖ / M)
  set β : ℂ → ℝ := fun ζ => Real.smoothTransition (2 - (M * ‖ζ‖)⁻¹)
  set γ : ℂ → ℝ := fun ζ => Real.smoothTransition (M * (2 * ζ.re / (1 + ‖ζ‖ ^ 2)) - 1)
  set F : ℂ → ℂ := fun ζ => ((α ζ : ℂ) - β ζ * ζ) * (ζ + γ ζ)⁻¹ *
    Complex.exp (((Real.pi * (1 - α ζ) : ℝ) : ℂ) * Complex.I)
  have hα1 : ∀ ζ, ‖ζ‖ ≤ M → α ζ = 1 := fun ζ h => Real.smoothTransition.one_of_one_le (by
    have := (div_le_one hM0).2 h
    linarith)
  have hα0 : ∀ ζ, 2 * M ≤ ‖ζ‖ → α ζ = 0 := fun ζ h => Real.smoothTransition.zero_of_nonpos (by
    have := (le_div_iff₀ hM0).2 h
    linarith)
  have hβ1 : ∀ ζ, M⁻¹ ≤ ‖ζ‖ → β ζ = 1 := fun ζ h => Real.smoothTransition.one_of_one_le (by
    have h2 : 1 ≤ M * ‖ζ‖ := by
      rwa [inv_le_iff_one_le_mul₀ hM0, mul_comm] at h
    have := inv_le_one_of_one_le₀ h2
    linarith)
  have hβ0 : ∀ ζ, ζ ≠ 0 → ‖ζ‖ ≤ (2 * M)⁻¹ → β ζ = 0 := fun ζ h0 h =>
    Real.smoothTransition.zero_of_nonpos (by
      have h2 : M * ‖ζ‖ ≤ 2⁻¹ := by
        calc M * ‖ζ‖ ≤ M * (2 * M)⁻¹ := mul_le_mul_of_nonneg_left h hM0.le
          _ = 2⁻¹ := by field_simp
      have := inv_anti₀ (mul_pos hM0 (norm_pos_iff.2 h0)) h2
      rw [inv_inv] at this
      linarith)
  have hγ0 : ∀ ζ, M * |2 * ζ.re / (1 + ‖ζ‖ ^ 2)| ≤ 1 → γ ζ = 0 := fun ζ h =>
    Real.smoothTransition.zero_of_nonpos (by
      nlinarith [le_abs_self (2 * ζ.re / (1 + ‖ζ‖ ^ 2))])
  have hγre : ∀ ζ : ℂ, ζ.re ≤ 0 → γ ζ = 0 := fun ζ h =>
    Real.smoothTransition.zero_of_nonpos (by
      have : 2 * ζ.re / (1 + ‖ζ‖ ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      nlinarith)
  have hden : ∀ ζ, ζ ≠ 0 → ζ + γ ζ ≠ 0 := by
    intro ζ hζ h
    rcases le_or_gt ζ.re 0 with hre | hre
    · rw [hγre ζ hre, Complex.ofReal_zero, add_zero] at h
      exact hζ h
    · have h2 := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h2
      linarith [Real.smoothTransition.nonneg (M * (2 * ζ.re / (1 + ‖ζ‖ ^ 2)) - 1)]
  have hnum : ∀ ζ, ζ ≠ 1 → (α ζ : ℂ) - β ζ * ζ ≠ 0 := by
    intro ζ hζ1 h
    have hα : 0 ≤ α ζ := Real.smoothTransition.nonneg _
    have hβ : 0 ≤ β ζ := Real.smoothTransition.nonneg _
    have hα' : α ζ ≤ 1 := Real.smoothTransition.le_one _
    have hβ' : β ζ ≤ 1 := Real.smoothTransition.le_one _
    have hn : α ζ = β ζ * ‖ζ‖ := by
      have := congrArg (‖·‖) (sub_eq_zero.1 h)
      simpa [abs_of_nonneg hα, abs_of_nonneg hβ] using this
    rcases lt_trichotomy ‖ζ‖ 1 with hlt | heq | hgt
    · rw [hα1 ζ (by linarith)] at hn
      nlinarith [norm_nonneg ζ]
    · have h2 : β ζ = 1 := hβ1 ζ (by rw [heq]; exact inv_le_one_of_one_le₀ hM1)
      rw [hα1 ζ (by linarith), h2, Complex.ofReal_one, one_mul] at h
      exact hζ1 (sub_eq_zero.1 h).symm
    · rw [hβ1 ζ ((inv_le_one_of_one_le₀ hM1).trans hgt.le)] at hn
      linarith
  have hF : ∀ ζ, ζ ≠ 0 → ζ ≠ 1 → F ζ ≠ 0 := fun ζ h2 h3 =>
    mul_ne_zero (mul_ne_zero (hnum ζ h3) (inv_ne_zero (hden ζ h2))) (Complex.exp_ne_zero _)
  refine ⟨fun ζ => dir (F ζ), 2 * M, by linarith,
    fun ζ h2 h3 => ⟨?_, norm_dir (hF ζ h2 h3)⟩, ?_, ?_, ?_⟩
  · refine contDiffAt_dir_comp ?_ (hF ζ h2 h3)
    have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) ζ := contDiffAt_norm ℝ h2
    have cα : ContDiffAt ℝ ∞ α ζ := Real.smoothTransition.contDiffAt.comp ζ
      (contDiffAt_const.sub (hn.div_const _))
    have cβ : ContDiffAt ℝ ∞ β ζ := Real.smoothTransition.contDiffAt.comp ζ
      (contDiffAt_const.sub ((contDiffAt_const.mul hn).inv
        (mul_pos hM0 (norm_pos_iff.2 h2)).ne'))
    have cγ : ContDiffAt ℝ ∞ γ ζ := Real.smoothTransition.contDiffAt.comp ζ
      ((contDiffAt_const.mul ((contDiffAt_const.mul Complex.reCLM.contDiff.contDiffAt).div
        (contDiffAt_const.add (hn.pow 2)) (by positivity))).sub contDiffAt_const)
    have cR : ∀ f : ℂ → ℝ, ContDiffAt ℝ ∞ f ζ → ContDiffAt ℝ ∞ (fun z => (f z : ℂ)) ζ :=
      fun f hf => Complex.ofRealCLM.contDiff.contDiffAt.comp ζ hf
    exact (((cR _ cα).sub ((cR _ cβ).mul contDiffAt_id)).mul
      ((contDiffAt_id.add (cR _ cγ)).inv (hden ζ h2))).mul
        ((cR _ (contDiffAt_const.mul (contDiffAt_const.sub cα))).mul contDiffAt_const).cexp
  · intro d hd hdκ
    have hp := one_add_ne_zero (hdκ.trans h1)
    have hm := one_sub_ne_zero (hdκ.trans h1)
    set ζ := (1 - d) / (1 + d) with hζ
    have hnp : 0 < ‖1 + d‖ := norm_pos_iff.2 hp
    have hle : ‖ζ‖ ≤ M := by
      rw [hζ, norm_div, div_le_iff₀ hnp]
      have e1 : ‖1 - d‖ ≤ 1 + κ := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      have e2 : 1 - κ ≤ ‖1 + d‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-d)
        rw [norm_one, norm_neg, sub_neg_eq_add] at this
        linarith
      refine e1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left e2 hM0.le))
      rw [hM, div_mul_eq_mul_div, le_div_iff₀ hκ]
      nlinarith
    have hge : M⁻¹ ≤ ‖ζ‖ := by
      rw [hζ, norm_div, le_div_iff₀ hnp]
      have e1 : ‖1 + d‖ ≤ 1 + κ := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      have e2 : 1 - κ ≤ ‖1 - d‖ := by
        have := norm_sub_norm_le (1 : ℂ) d
        rw [norm_one] at this
        linarith
      refine le_trans (mul_le_mul_of_nonneg_left e1 (inv_pos.2 hM0).le) (le_trans ?_ e2)
      rw [hM, inv_div, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
      nlinarith
    have hre : 2 * ζ.re / (1 + ‖ζ‖ ^ 2) = (1 - ‖d‖ ^ 2) / (1 + ‖d‖ ^ 2) := by
      have e1 : ‖1 + d‖ ^ 2 = 1 + 2 * d.re + ‖d‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp
        ring
      have e2 : ‖1 - d‖ ^ 2 = 1 - 2 * d.re + ‖d‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp
        ring
      have e3 : ζ.re = (1 - ‖d‖ ^ 2) / ‖1 + d‖ ^ 2 := by
        rw [hζ, Complex.div_re, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply d]
        rw [← add_div]
        congr 1
        simp
        ring
      have e4 : (0 : ℝ) < ‖1 + d‖ ^ 2 := by positivity
      rw [e3, hζ, norm_div, div_pow, div_eq_div_iff (by positivity) (by positivity)]
      rw [← sub_eq_zero]
      have : ‖1 - d‖ ^ 2 = 2 * (1 + ‖d‖ ^ 2) - ‖1 + d‖ ^ 2 := by rw [e1, e2]; ring
      rw [this]
      field_simp
      ring
    have hγ : γ ζ = 1 := Real.smoothTransition.one_of_one_le (by
      rw [hre]
      have e1 : (1 - κ ^ 2) / 2 ≤ (1 - ‖d‖ ^ 2) / (1 + ‖d‖ ^ 2) := by
        have e0 : ‖d‖ ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (norm_nonneg d) hdκ.le 2
        rw [div_le_div_iff₀ two_pos (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.2 e0) (show 0 ≤ 2 - κ ^ 2 by linarith),
          sq_nonneg (κ ^ 2 - 1)]
      have e2 : M * ((1 - κ ^ 2) / 2) = 2 := by
        rw [hM]
        field_simp
        norm_num
      have := mul_le_mul_of_nonneg_left e1 hM0.le
      linarith)
    have hFd : F ζ = d := by
      simp only [F, hα1 ζ hle, hβ1 ζ hge, hγ]
      have e1 : ζ + ((1 : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_one, hζ, div_add_one hp]
        refine div_ne_zero ?_ hp
        ring_nf
        norm_num
      simp only [sub_self, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
        Complex.ofReal_one, one_mul]
      have := mobius_mobius (hdκ.trans h1)
      rw [← hζ] at this
      rw [← div_eq_mul_inv, add_comm]
      exact this
    show dir (F ζ) = dir d
    rw [hFd]
  · intro ζ hζ hle
    have hlM : ‖ζ‖ ≤ M := hle.trans ((inv_le_one_of_one_le₀ (by linarith)).trans hM1)
    have hγ : γ ζ = 0 := hγ0 ζ (by
      have h2 := (abs_height_le ζ).2
      calc M * |2 * ζ.re / (1 + ‖ζ‖ ^ 2)| ≤ M * (2 * (2 * M)⁻¹) := by
            refine mul_le_mul_of_nonneg_left (h2.trans ?_) hM0.le
            linarith
        _ = 1 := by field_simp)
    show dir (F ζ) = _
    simp only [F, hα1 ζ hlM, hβ0 ζ hζ hle, hγ, sub_self, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one, Complex.ofReal_one, one_mul, sub_zero, add_zero]
    rw [dir, dir, norm_inv, Complex.ofReal_inv, inv_div, div_inv_eq_mul, div_eq_mul_inv, mul_comm]
  · intro ζ hle
    have hζ : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
    have hγ : γ ζ = 0 := hγ0 ζ (by
      have h2 := (abs_height_le ζ).1
      nlinarith [abs_nonneg (2 * ζ.re / (1 + ‖ζ‖ ^ 2))])
    have hF1 : F ζ = 1 := by
      simp only [F, hα0 ζ hle, hβ1 ζ ((inv_le_one_of_one_le₀ hM1).trans (by linarith)), hγ]
      simp [hζ]
    show dir (F ζ) = 1
    rw [hF1, dir_of_norm_eq_one norm_one]

end Manifold3.TorusKnotLens
