/-
Bounds of the solutions along a line of zeros by the size of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.PotentialBounds
import Canon.Lemmas.SeibergWitten.ZeroLine.Static

/-!
# The solutions along a line of zeros and the size of the perturbation

The squares of the two parts of the spinor and of the derivative of the potential are bounded by the
size of the perturbation, with one constant for all solutions.

## Main result

* `SeibergWitten.ZeroLine.exists_norm_sections_sq_le`: the bounds.
-/

open Complex SeibergWitten.VortexLine

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ}

/-- **The solutions along a line of zeros** are bounded by the size of the perturbation. -/
theorem exists_norm_sections_sq_le (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ},
    m ≠ 0 → IsPotential κ c m g → ∀ z, ‖profileSection g z‖ ^ 2 ≤ C * fieldSize c m z ∧
      ‖betaSection m g z‖ ^ 2 ≤ C * fieldSize c m z ∧
        ‖fderiv ℝ g z‖ ^ 2 ≤ C * fieldSize c m z := by
  set t : ℝ := (2 / κ) ^ (1 / 3 : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have ht3 : t ^ 3 = 2 / κ := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  set Γ : ℝ := κ * (Real.log (4 / (1 / 32)) + 5) ^ 2 + κ * (Real.log 400 + 5) ^ 2 + 4 with hΓ
  refine ⟨Γ * (1 + t), by positivity, fun {c m g} hm h z => ?_⟩
  have hm0 := norm_pos_iff.2 hm
  have key {l : ℝ} (hl0 : 0 < l) (hc : |c| ≤ l) (hl : 2 * ‖m‖ ^ 2 ≤ κ * l ^ 3)
      (hl' : l ≤ |c| + t * ‖m‖ ^ (2 / 3 : ℝ)) (hg : ‖fderiv ℝ g z‖ ^ 2 ≤ Γ * growth l m z) :
      ‖profileSection g z‖ ^ 2 ≤ Γ * (1 + t) * fieldSize c m z ∧
        ‖betaSection m g z‖ ^ 2 ≤ Γ * (1 + t) * fieldSize c m z ∧
          ‖fderiv ℝ g z‖ ^ 2 ≤ Γ * (1 + t) * fieldSize c m z := by
    have h1 : growth l m z ≤ (1 + t) * fieldSize c m z := by
      have h2 : growth l m z ≤ l + ‖m‖ * ‖z‖ := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have h3 : 0 ≤ l * (‖m‖ * ‖z‖) := by positivity
        linarith
      have h3 : 0 ≤ t * (|c| + ‖m‖ * ‖z‖) := by positivity
      have h4 : 0 ≤ ‖m‖ ^ (2 / 3 : ℝ) := by positivity
      rw [fieldSize]
      linarith
    have h2 : 0 ≤ growth l m z := Real.sqrt_nonneg _
    have h3 : 4 ≤ Γ := by
      rw [hΓ]
      exact le_add_of_nonneg_left (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Γ by linarith)
    have h5 := mul_le_mul_of_nonneg_right h3 h2
    have h6 := h.norm_profileSection_sq_le hκ hm hl0 hc hl z
    have h7 := h.norm_betaSection_sq_le hκ hm hl0 hc hl z
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hβ {l : ℝ} (hl0 : 0 < l) (hc : |c| ≤ l) (hl : 2 * ‖m‖ ^ 2 ≤ κ * l ^ 3)
      (hg : ∀ z, 1 / 32 * growth l m z ≤ ‖betaSection m g z‖ ^ 2) :
      ‖fderiv ℝ g z‖ ^ 2 ≤ Γ * growth l m z :=
    (h.norm_fderiv_sq_le_of_le hκ hm hl0 hc hl (by norm_num) hg z).trans
      (mul_le_mul_of_nonneg_right (by
        rw [hΓ, add_assoc]
        exact le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _))
  rcases le_or_gt (|c| ^ 3) (2 / κ * ‖m‖ ^ 2) with h1 | h1
  · have h2 : (t * ‖m‖ ^ (2 / 3 : ℝ)) ^ 3 = 2 / κ * ‖m‖ ^ 2 := by
      rw [mul_pow, ht3, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg m)]
      norm_num
    have h3 : 0 < t * ‖m‖ ^ (2 / 3 : ℝ) := by positivity
    have h4 := le_of_pow_le_pow_left₀ three_ne_zero h3.le (h1.trans_eq h2.symm)
    have h5 : 2 * ‖m‖ ^ 2 ≤ κ * (t * ‖m‖ ^ (2 / 3 : ℝ)) ^ 3 := by
      rw [h2]
      field_simp
      rfl
    refine key h3 h4 h5 (le_add_of_nonneg_left (abs_nonneg c)) (hβ h3 h4 h5 fun z => ?_)
    refine le_trans (le_of_eq ?_) (h.le_norm_betaSection_sq hκ hm h3 h4 h5 (T := 2 / κ) ?_ h2.le z)
    · field_simp
      ring
    · field_simp
      norm_num
  · have h2 : 2 * ‖m‖ ^ 2 ≤ κ * |c| ^ 3 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀' hκ] at h1
      exact h1.le
    have h3 : 0 < |c| := by
      refine (abs_nonneg c).lt_of_ne fun h3 => h1.not_ge ?_
      rw [← h3, zero_pow three_ne_zero]
      positivity
    refine key h3 le_rfl h2 (le_add_of_nonneg_right (by positivity)) ?_
    rcases lt_or_gt_of_ne (abs_pos.1 h3) with hc | hc
    · refine hβ h3 le_rfl h2 fun z => ?_
      rw [abs_of_neg hc] at h2 ⊢
      refine le_trans ?_ (h.le_norm_betaSection_sq_of_neg hκ hm hc h2 z)
      have h4 : 0 ≤ growth (-c) m z := Real.sqrt_nonneg _
      linarith
    · rw [abs_of_pos hc] at h2 ⊢
      refine (h.norm_fderiv_sq_le_of_pos hκ hm hc h2 z).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      rw [hΓ, add_right_comm]
      exact le_add_of_nonneg_left (by positivity)

end SeibergWitten.ZeroLine
