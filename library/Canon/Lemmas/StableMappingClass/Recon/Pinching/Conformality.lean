/-
Linear maps of the plane that nearly preserve lengths have small dilatation.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Nearly conformal linear maps

A linear map of the plane of positive determinant whose squared lengths, up to one positive
factor, are within `δ` of those of the identity has dilatation at most `δ`.  Read in isothermal
frames this compares two metrics.

## Main results

* `StableMappingClass.Recon.dilatation_le_of_forms`: in frames isothermal for two forms.
-/

open Complex Function
open StableMappingClass.Moduli
open scoped ComplexConjugate

noncomputable section

namespace StableMappingClass.Recon

/-- A map nearly preserving lengths up to a factor, of positive determinant, has small
dilatation. -/
theorem dilatation_le_of_norm (L : ℂ →L[ℝ] ℂ) {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ)
    (hdet : 0 < L.det) (hlo : ∀ z, (1 - δ) * ‖z‖ ^ 2 ≤ s * ‖L z‖ ^ 2)
    (hhi : ∀ z, s * ‖L z‖ ^ 2 ≤ (1 + δ) * ‖z‖ ^ 2) :
    Bijective L ∧ ‖L 1 + I * L I‖ ≤ δ * ‖L 1 - I * L I‖ := by
  set a := wirtinger L 0
  set b := wirtingerBar L 0
  have hL : fderiv ℝ L 0 = L := L.fderiv
  have happ : ∀ v, L v = a * v + b * conj v := fun v => by
    conv_lhs => rw [← hL]
    exact fderiv_apply_eq L 0 v
  have hab : normSq b < normSq a := by
    have := det_fderiv L 0
    rw [hL] at this
    linarith
  have hbl : ‖b‖ ≤ ‖a‖ := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at hab
    nlinarith [norm_nonneg a, norm_nonneg b]
  have hbd : ‖b‖ ≤ δ * ‖a‖ := by
    rcases eq_or_ne b 0 with hb | hb
    · rw [hb, norm_zero]; positivity
    have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
    have ha0 : 0 < ‖a‖ := hb0.trans_le hbl
    set γ := a * conj b
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (conj γ) two_pos
    have hγ : ‖γ‖ = ‖a‖ * ‖b‖ := by simp [γ]
    have hz2 : ‖z‖ ^ 2 = ‖a‖ * ‖b‖ := by rw [← norm_pow, hz, RCLike.norm_conj, hγ]
    have hre : ∀ w : ℂ, ‖L w‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖w‖ ^ 2 + 2 * (γ * w ^ 2).re :=
      fun w => by
      rw [happ, ← normSq_eq_norm_sq, normSq_add, normSq_mul, normSq_mul, normSq_conj, map_mul,
        conj_conj, show a * w * (conj b * w) = γ * w ^ 2 by simp only [γ]; ring]
      simp only [normSq_eq_norm_sq]
      ring
    have hg : (γ * z ^ 2).re = (‖a‖ * ‖b‖) ^ 2 := by
      rw [hz, mul_conj, ofReal_re, normSq_eq_norm_sq, hγ]
    have h1 := hhi z
    have h2 := hlo (I * z)
    rw [hre, hg, hz2] at h1
    rw [hre, mul_pow I, I_sq, norm_mul, norm_I, one_mul, hz2,
      show γ * (-1 * z ^ 2) = -(γ * z ^ 2) by ring, neg_re, hg] at h2
    have hp : 0 < ‖a‖ * ‖b‖ := mul_pos ha0 hb0
    have h1' : s * (‖a‖ + ‖b‖) ^ 2 ≤ 1 + δ :=
      le_of_mul_le_mul_right (by linarith) hp
    have h2' : 1 - δ ≤ s * (‖a‖ - ‖b‖) ^ 2 :=
      le_of_mul_le_mul_right (by linarith) hp
    have key : 2 * (‖a‖ * ‖b‖) ≤ δ * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      rcases le_or_gt δ 1 with h | h
      · have h3 := mul_le_mul_of_nonneg_left h1' (sub_nonneg.2 h)
        have h4 := mul_le_mul_of_nonneg_left h2' (show (0:ℝ) ≤ 1 + δ by linarith)
        refine le_of_mul_le_mul_left (a := s) ?_ hs
        nlinarith
      · nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have h5 : ‖b‖ * ‖b‖ ≤ ‖a‖ * ‖a‖ := mul_self_le_mul_self hb0.le hbl
    refine le_of_mul_le_mul_left (a := ‖a‖) ?_ ha0
    nlinarith
  refine ⟨?_, ?_⟩
  · have hinj : Injective L := (injective_iff_map_eq_zero _).2 fun v hv => by
      rw [happ, add_eq_zero_iff_eq_neg] at hv
      have := congrArg normSq hv
      rw [normSq_neg, normSq_mul, normSq_mul, normSq_conj] at this
      exact normSq_eq_zero.1 (by nlinarith [normSq_nonneg v])
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (L : ℂ →ₗ[ℝ] ℂ)) hinj⟩
  · have e1 : L 1 + I * L I = 2 * b := by
      simp only [happ, conj_I, map_one]
      linear_combination (a - b) * I_mul_I
    have e2 : L 1 - I * L I = 2 * a := by
      simp only [happ, conj_I, map_one]
      linear_combination (b - a) * I_mul_I
    rw [e1, e2, norm_mul, norm_mul]
    nlinarith [norm_nonneg (2 : ℂ)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Comparison of frames**: frames isothermal for two forms within `δ` of each other and
inducing the same orientation differ by a map of dilatation at most `δ`. -/
theorem dilatation_le_of_forms {A B : E → ℝ} {P Q : E →L[ℝ] ℂ} {L : ℂ →L[ℝ] ℂ} (hP : Surjective P)
    (hL : L.comp P = Q) {c c' δ : ℝ} (hc : 0 < c) (hc' : 0 < c') (hδ : 0 ≤ δ)
    (hA : ∀ u, A u = c * ‖P u‖ ^ 2) (hB : ∀ u, B u = c' * ‖Q u‖ ^ 2) (hdet : 0 < L.det)
    (hlo : ∀ u, (1 - δ) * A u ≤ B u) (hhi : ∀ u, B u ≤ (1 + δ) * A u) :
    Bijective L ∧ ‖L 1 + I * L I‖ ≤ δ * ‖L 1 - I * L I‖ := by
  refine dilatation_le_of_norm L (div_pos hc' hc) hδ hdet (fun z => ?_) fun z => ?_ <;>
    obtain ⟨u, rfl⟩ := hP z <;>
    rw [← ContinuousLinearMap.comp_apply, hL, div_mul_eq_mul_div]
  · rw [le_div_iff₀ hc]
    linarith [hlo u, hA u ▸ hlo u, hB u]
  · rw [div_le_iff₀ hc]
    linarith [hA u ▸ hhi u, hB u]

end StableMappingClass.Recon
