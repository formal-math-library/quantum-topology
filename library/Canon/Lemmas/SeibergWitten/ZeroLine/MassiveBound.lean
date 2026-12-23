/-
Where the part `β` of a spinor near a zero of the perturbation is large.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.SectionBounds

/-!
# The part `β` near a zero

Near a zero of the perturbation the size of a spinor is that of its part `β`, except near the ray on
which the constant in the equation is positive and large.

## Main result

* `SeibergWitten.ZeroLine.exists_fieldSize_le`: the bound off the ray.
-/

open Complex SeibergWitten.VortexLine

noncomputable section

namespace SeibergWitten.ZeroLine

/-- **The part `β` of the spinor is large** off the ray where the other part has a zero. -/
theorem exists_fieldSize_le {κ : ℝ} (hκ : 0 < κ) (K : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ}, m ≠ 0 → IsPotential κ c m g → ∀ z,
      c ≤ K * (‖m‖ * ‖z‖ + ‖m‖ ^ (2 / 3 : ℝ)) →
        fieldSize c m z ≤ C * ‖betaSection m g z‖ ^ 2 := by
  obtain ⟨s, hs1, hsK, hsκ⟩ : ∃ s : ℝ, 1 ≤ s ∧ 2 * |K| ≤ s ∧ 2 ≤ κ * s ^ 3 := by
    refine ⟨1 + 2 * |K| + 2 / κ, ?_, ?_, ?_⟩
    · have h1 : 0 ≤ 2 * |K| + 2 / κ := by positivity
      linarith
    · have h1 : 0 ≤ 1 + 2 / κ := by positivity
      linarith
    · have h1 : 0 ≤ 2 * |K| := by positivity
      have h2 : 0 < 2 / κ := by positivity
      have h3 : 1 ≤ (1 + 2 * |K| + 2 / κ) := by linarith
      have h4 : 2 / κ ≤ (1 + 2 * |K| + 2 / κ) ^ 3 := by
        refine le_trans (by linarith) (le_self_pow₀ h3 three_ne_zero)
      calc (2 : ℝ) = κ * (2 / κ) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 hκ.le
  refine ⟨48 * κ * s ^ 3 + 24 + 4 * (s + 2) * (s + 1), by positivity, fun {c m g} hm h z hc => ?_⟩
  have hm0 := norm_pos_iff.2 hm
  obtain ⟨r, hr⟩ : ∃ r, r = ‖m‖ ^ (2 / 3 : ℝ) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ by positivity
  have hr3 : r ^ 3 = ‖m‖ ^ 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg m), ← Real.rpow_natCast]
    norm_num
  rw [← hr] at hc
  have hβ : 0 ≤ ‖betaSection m g z‖ ^ 2 := sq_nonneg _
  have key {l k : ℝ} (hl : |c| ≤ l) (hrl : r ≤ l) (hk : growth l m z ≤ k * ‖betaSection m g z‖ ^ 2)
      (hkC : 3 * k ≤ 48 * κ * s ^ 3 + 24 + 4 * (s + 2) * (s + 1)) : fieldSize c m z ≤
        (48 * κ * s ^ 3 + 24 + 4 * (s + 2) * (s + 1)) * ‖betaSection m g z‖ ^ 2 := by
    have h1 := le_growth l m z
    have h2 : ‖m‖ * ‖z‖ ≤ growth l m z := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg l])
    have h3 := mul_le_mul_of_nonneg_right hkC hβ
    rw [fieldSize, ← hr]
    linarith
  have h0 : 0 ≤ 4 * (s + 2) * (s + 1) := by positivity
  have h0' : 0 ≤ 48 * κ * s ^ 3 := by positivity
  rcases le_or_gt |c| (s * r) with h1 | h1
  · have h2 : (s * r) ^ 3 = s ^ 3 * ‖m‖ ^ 2 := by rw [mul_pow, hr3]
    have h3 : 2 * ‖m‖ ^ 2 ≤ κ * (s * r) ^ 3 := by
      rw [h2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsκ (sq_nonneg _)
    have h4 := h.le_norm_betaSection_sq hκ hm (by positivity) h1 h3 (T := s ^ 3) (by linarith)
      h2.le z
    rw [div_le_iff₀' (by positivity)] at h4
    exact key h1 (le_mul_of_one_le_left hr0.le hs1) h4 (by linarith)
  · have h2 : 2 * ‖m‖ ^ 2 ≤ κ * |c| ^ 3 := by
      have h3 := pow_le_pow_left₀ (by positivity) h1.le 3
      rw [mul_pow, hr3] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 hκ.le
      have h5 := mul_le_mul_of_nonneg_right hsκ (sq_nonneg ‖m‖)
      linarith
    have h3 : r ≤ |c| := (le_mul_of_one_le_left hr0.le hs1).trans h1.le
    rcases lt_or_ge c 0 with h4 | h4
    · rw [abs_of_neg h4] at h1 h2 h3
      have h5 := h.le_norm_betaSection_sq_of_neg hκ hm h4 h2 z
      exact key (abs_of_neg h4).le h3 (k := 8) (by linarith) (by linarith)
    · rw [abs_of_nonneg h4] at h1 h2 h3
      have hc0 : 0 < c := hr0.trans_le h3
      obtain ⟨a, ha⟩ : ∃ a, a = ‖m‖ * ‖z‖ := ⟨_, rfl⟩
      have ha0 : 0 ≤ a := ha ▸ by positivity
      rw [← ha] at hc
      -- the distance is larger than the width
      have h5 : K * (a + r) ≤ s / 2 * (a + r) :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (by positivity)
      have h6 : r ≤ a := by
        have h7 : s * r < s * a := by linarith
        exact (lt_of_mul_lt_mul_left h7 (by linarith)).le
      have h7 : c ≤ s * a := by
        have h8 : s * r ≤ s * a := mul_le_mul_of_nonneg_left h6 (by linarith)
        linarith
      have h8 : growth c m z ≤ (s + 1) * a := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have h9 := pow_le_pow_left₀ hc0.le h7 2
        rw [← mul_pow, ← ha]
        nlinarith [mul_nonneg (mul_nonneg zero_le_two (by linarith : 0 ≤ s)) (sq_nonneg a)]
      have hz : 0 < ‖z‖ := by
        by_contra h9
        rw [le_antisymm (not_lt.1 h9) (norm_nonneg z), mul_zero] at ha
        linarith
      have h9 : a ≤ 4 * (s + 1) * ‖betaSection m g z‖ ^ 2 := by
        have h10 := h.exp_le hκ hm hc0 (abs_of_pos hc0).le h2 z
        have h11 : Real.exp (2 * g z) * ‖z‖ ^ 2 ≤ 4 * ((s + 1) * a) := by
          have h12 : 0 < (4 * κ * c)⁻¹ := by positivity
          rw [le_div_iff₀ (by positivity)] at h10
          have h13 := mul_pos (Real.exp_pos (2 * g z)) h12
          linarith
        rw [(norm_sections_sq m g z).2, ← div_eq_mul_inv, mul_div_assoc',
          le_div_iff₀ (Real.exp_pos _)]
        have h12 : a * (Real.exp (2 * g z) * ‖z‖ ^ 2) ≤ a * (4 * ((s + 1) * a)) :=
          mul_le_mul_of_nonneg_left h11 ha0
        have h13 : a * (4 * ((s + 1) * a)) = 4 * (s + 1) * ‖m‖ ^ 2 * ‖z‖ ^ 2 := by
          rw [ha]
          ring
        refine le_of_mul_le_mul_right (a := ‖z‖ ^ 2) ?_ (by positivity)
        linarith
      have h10 : fieldSize c m z ≤ (s + 2) * a := by
        rw [fieldSize, ← hr, ← ha, abs_of_pos hc0]
        linarith
      have h11 := mul_le_mul_of_nonneg_left h9 (by linarith : 0 ≤ s + 2)
      have h12 := mul_nonneg (add_nonneg h0' (by norm_num : (0 : ℝ) ≤ 24)) hβ
      linarith

end SeibergWitten.ZeroLine
