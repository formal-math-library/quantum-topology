/-
Solutions near a flat ray at all scales.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.Step

/-!
# Solutions near a flat ray at all scales

A solution that is near a flat ray at one scale is near it at half the scale, with a bound of the
energy that does not get worse. So it is near the ray at all scales down to the critical one, as
long as the field at the centre is small at these scales.

## Main results

* `SeibergWitten.FlatRay.IsFlatProfile.zoom`: the length of the field at another scale.
* `SeibergWitten.FlatRay.exists_isRaySolution_zoom`: **all scales**.
-/

open Metric
open scoped ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

variable {D L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}

/-- The length of the field at a smaller scale, from its value at the centre and its derivatives. -/
theorem IsFlatProfile.zoom {η δ l t₀ : ℝ} (hk : ContDiff ℝ ∞ k) (hl : 0 < l) (hl1 : l ≤ 1)
    (h : ∀ t, |t - t₀| < L → ∀ n, 1 ≤ n → n ≤ 4 → |iteratedDeriv n k t| ≤ δ) (hδ : δ ≤ η)
    (h0 : |k t₀| / l + L * δ ≤ η) : IsFlatProfile η L (zoomProfile t₀ l k) where
  contDiff := (hk.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const l
  abs_iteratedDeriv_le t ht n hn := by
    have h1 : |t₀ + l * t - t₀| = l * |t| := by rw [add_sub_cancel_left, abs_mul, abs_of_pos hl]
    have h2 : |t₀ + l * t - t₀| < L :=
      (h1.trans_le (mul_le_of_le_one_left (abs_nonneg t) hl1)).trans_lt ht
    rcases n.eq_zero_or_pos with rfl | hn0
    · have h3 := (convex_ball t₀ L).norm_image_sub_le_of_norm_deriv_le (f := k) (C := δ)
        (fun s _ => (hk.differentiable (by simp)).differentiableAt) (fun s hs => by
          simpa using h s hs 1 le_rfl (by norm_num))
        (mem_ball_self ((abs_nonneg t).trans_lt ht)) h2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, h1] at h3
      have h4 : 0 ≤ δ := (abs_nonneg _).trans (h _ h2 1 le_rfl (by norm_num))
      refine le_trans ?_ h0
      rw [iteratedDeriv_zero, zoomProfile, abs_div, abs_of_pos hl, div_le_iff₀ hl, add_mul,
        div_mul_cancel₀ _ hl.ne']
      have h5 : |t| * (δ * l) ≤ L * (δ * l) := by gcongr
      linarith [abs_sub_abs_le_abs_sub (k (t₀ + l * t)) (k t₀)]
    · have h3 : iteratedDeriv n (zoomProfile t₀ l k) t =
          l ^ n * iteratedDeriv n k (t₀ + l * t) / l := by
        have h4 : ContDiff ℝ n fun s => k (t₀ + s) :=
          (hk.of_le (by exact_mod_cast le_top)).comp (contDiff_const.add contDiff_id)
        rw [show zoomProfile t₀ l k = fun x => k (t₀ + l * x) / l from rfl, iteratedDeriv_div_const,
          iteratedDeriv_comp_const_mul h4, iteratedDeriv_comp_const_add]
      rw [h3, abs_div, abs_mul, abs_of_pos (pow_pos hl n), abs_of_pos hl, mul_div_right_comm]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ((h _ h2 n hn0 hn).trans hδ)
      exact div_le_one_of_le₀ (pow_le_of_le_one hl.le hl1 hn0.ne') hl.le

/-- A larger bound of the energy. -/
theorem IsRaySolution.mono {D' : ℝ} (h : IsRaySolution D L κ k A α β) (hD : D ≤ D') :
    IsRaySolution D' L κ k A α β where
  __ := h
  integral_le b hb Q hQ hQb := (h.integral_le b hb Q hQ hQb).trans hD

/-- **All scales**: a solution that is near a ray at one scale is near it at all scales down to the
critical one. -/
theorem exists_isRaySolution_zoom : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ L₀ : ℝ, ∀ L, L₀ ≤ L →
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ {κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}, ContDiff ℝ ∞ k →
      (∀ t, |t - b.im| < L → ∀ n, 1 ≤ n → n ≤ 4 → |iteratedDeriv n k t| ≤ δ) →
      IsRaySolution D L κ (zoomProfile b.im 1 k) (zoomForm b 1 A) (zoomSection b 1 α)
        (zoomSection b 1 β) → ∀ n : ℕ, K * 8 ^ n ≤ κ → |k b.im| * 2 ^ n ≤ δ →
      IsRaySolution D L (κ / 8 ^ n) (zoomProfile b.im (1 / 2 ^ n) k) (zoomForm b (1 / 2 ^ n) A)
        (zoomSection b (1 / 2 ^ n) α) (zoomSection b (1 / 2 ^ n) β) := by
  obtain ⟨D₀, -, h1⟩ := exists_isRaySolution_half
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨L₀, h1⟩ := h1 D
  refine ⟨max L₀ 0, fun L hL => ?_⟩
  obtain ⟨δ, K, hδ, hK, h1⟩ := h1 L ((le_max_left _ _).trans hL)
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  refine ⟨δ / (1 + L), K, by positivity, hK, fun {κ k α β A b} hk hb h n => ?_⟩
  induction n with
  | zero => simpa using fun _ _ => h
  | succ n ih =>
    intro hκ hn
    have h8 : (0 : ℝ) < 8 ^ n := by positivity
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have h3 : |k b.im| * 2 ^ n ≤ δ / (1 + L) := by
      refine le_trans ?_ hn
      gcongr <;> norm_num
    have h4 := ih (le_trans (by gcongr <;> norm_num) hκ) h3
    have h5 : IsFlatProfile δ L (zoomProfile b.im (1 / 2 ^ n) k) := by
      refine .zoom hk (by positivity) ?_ hb (div_le_self hδ.le (by linarith)) ?_
      · exact div_le_self one_pos.le (one_le_pow₀ (by norm_num))
      · rw [div_div_eq_mul_div, div_one]
        calc |k b.im| * 2 ^ n + L * (δ / (1 + L)) ≤ δ / (1 + L) + L * (δ / (1 + L)) := by gcongr
          _ = δ := by field_simp
    have h6 := (h1 ((le_div_iff₀ h8).2 (le_trans (by gcongr <;> norm_num) hκ)) h5 h4).mono hD
    rw [zoomForm_zoomForm, zoomSection_zoomSection _ (by positivity),
      zoomSection_zoomSection _ (by positivity), zoomProfile_zoomProfile, div_div, ← pow_succ,
      one_div_mul_one_div, ← pow_succ] at h6
    exact h6

end SeibergWitten.FlatRay
