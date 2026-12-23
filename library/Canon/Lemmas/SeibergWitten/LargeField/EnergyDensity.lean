/-
The density of the energy of a solution with a large perturbation.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Slice

/-!
# The density of the energy

Let `l` be a one-form with `l v = 1`. For a solution with the perturbation `r v - b` the component
of its curvature along `l` is `r (|α|² - 1)`, up to a small part of it and a constant.

## Main result

* `SeibergWitten.LargeField.exists_le_dotProduct_curvature`
-/

open scoped Manifold ContDiff RealInnerProductSpace Quaternion
open Set Manifold FurtherProofs.MonopoleKnot MonopoleFloer

noncomputable section

namespace SeibergWitten.LargeField

/-- The vector of a spinor across `v` is bounded by both parts. -/
theorem abs_sum_spinorVector_mul_le {v n w : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (hw : w ⬝ᵥ v = 0) (φ : ℍ[ℝ]) : |∑ k, spinorVector n φ k * w k| ≤
      2 * ‖imQ w‖ * (‖alphaPart v n φ‖ * ‖betaPart v n φ‖) := by
  have h0 (a : ℍ[ℝ]) : ⟪imQ w * a, imQ v * a⟫ = 0 := by
    have h1 : ⟪imQ w * a, imQ v * a⟫ = (w ⬝ᵥ v) * ‖a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct, Fin.sum_univ_three]
      ring
    rw [h1, hw, zero_mul]
  have h2 : φ * imQ n = imQ v * alphaPart v n φ - imQ v * betaPart v n φ := by
    rw [imQ_mul_alphaPart hv hn, imQ_mul_betaPart hv hn, sub_neg_eq_add, ← add_mul,
      alphaPart_add_betaPart]
  have h3 : ∑ k, spinorVector n φ k * w k =
      ⟪imQ w * betaPart v n φ, imQ v * alphaPart v n φ⟫ -
        ⟪imQ w * alphaPart v n φ, imQ v * betaPart v n φ⟫ := by
    have h4 : imQ w * φ = imQ w * alphaPart v n φ + imQ w * betaPart v n φ := by
      rw [← mul_add, alphaPart_add_betaPart]
    rw [sum_spinorVector_mul_eq, h2, h4, inner_add_left, inner_sub_right, inner_sub_right, h0, h0]
    ring
  have h4 (a b : ℍ[ℝ]) : |⟪imQ w * a, imQ v * b⟫| ≤ ‖imQ w‖ * (‖a‖ * ‖b‖) := by
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [norm_mul, norm_mul, norm_imQ hv]
    ring
  rw [h3]
  refine (abs_sub _ _).trans ((add_le_add (h4 _ _) (h4 _ _)).trans_eq ?_)
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  [CompactSpace Y] (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb in
/-- **The density of the energy** is bounded below by `r (1 - |α|²)`. -/
theorem exists_le_dotProduct_curvature {l W : Y → Fin 3 → ℝ} (hl : Continuous l)
    (hlv : ∀ y, l y ⬝ᵥ v y = 1) (hW : Continuous W) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ x, IsPath he u v b r (fun _ => x) → ∀ y,
      (1 - δ) * max 0 (r * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2)) - C ≤
        l y ⬝ᵥ (W y - starCurvature he u x.1 y) := by
  obtain ⟨κ, hκ, hβ⟩ := exists_norm_sq_betaPath_le hdir hn hv hv1 hb
  obtain ⟨k, hk, hsp⟩ := exists_norm_sq_spinor_le hdir hn hv hv1 hb
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun y => (imQ (l y - v y), l y ⬝ᵥ (W y - b y))) (by
      have h1 : Continuous fun y => l y ⬝ᵥ (W y - b y) := continuous_finsetSum _ fun k _ =>
        ((continuous_apply k).comp hl).mul ((continuous_apply k).comp (hW.sub hb.continuous))
      exact ((imQCLM.continuous.comp (hl.sub hv.continuous)).prodMk h1).continuousOn)
  refine ⟨κ + k + δ * κ + 4 * D ^ 2 * κ / δ + |D|, by positivity, fun r hr x hx y => ?_⟩
  have hD2 : 0 ≤ 4 * D ^ 2 * κ / δ := by positivity
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hκr : κ ≤ r := by linarith [abs_nonneg D, mul_pos hδ hκ]
  have hkr : k / r ≤ 1 := (div_le_one hr0).2 (by linarith [abs_nonneg D, mul_pos hδ hκ])
  obtain ⟨B, hB, -⟩ := exists_slice_le hdir hx
  have h1 := hβ r hκr _ B hx (fun _ => hB) 0 y
  have h2 := hsp r hr0 _ B hx (fun _ => hB) 0 y
  rw [norm_sq_spinor_eq (he := he) (u := u) (z := fun _ => x) hn hv1 0 y] at h2
  have hF := fun k => (isPath_const_iff.1 hx).2.1 y k
  have h3 := abs_sum_spinorVector_mul_le (hv1 y) (hn y) (w := l y - v y)
    (by rw [sub_dotProduct, hlv, hv1, sub_self]) (x.2 y)
  have h4 := sum_spinorVector_mul (direction he u y) (v y) (x.2 y)
  change |_| ≤ 2 * _ * (‖alphaPath he u v (fun _ => x) 0 y‖ * ‖betaPath he u v (fun _ => x) 0 y‖)
    at h3
  change _ = ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 - ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2 at h4
  set m := ‖alphaPath he u v (fun _ => x) 0 y‖
  set s := ‖betaPath he u v (fun _ => x) 0 y‖
  set X := ∑ k, spinorVector (direction he u y) (x.2 y) k * (l y - v y) k
  have hm : 0 ≤ m := norm_nonneg _
  have hs : 0 ≤ s := norm_nonneg _
  have hm2 : m ≤ 2 := by nlinarith
  have h5 : l y ⬝ᵥ (W y - starCurvature he u x.1 y) =
      l y ⬝ᵥ (W y - b y) + r * (1 - m ^ 2) + r * s ^ 2 - r * X := by
    have h5 := hlv y
    simp only [X, dotProduct, Fin.sum_univ_three, Pi.sub_apply, hF] at h4 h5 ⊢
    linear_combination r * h5 - r * h4
  have h6 := (norm_fst_le _).trans (hD y (mem_univ y))
  have h7 := (norm_snd_le _).trans (hD y (mem_univ y))
  have h8 : |X| ≤ 4 * D * s := by
    have hD0 : 0 ≤ D := (norm_nonneg _).trans h6
    calc |X| ≤ 2 * D * (2 * s) := h3.trans (by gcongr)
      _ = _ := by ring
  have h9 : (r * s) ^ 2 ≤ κ * (r * (1 - m ^ 2) + κ) := by
    have h10 := mul_le_mul_of_nonneg_left h1 hr0.le
    calc _ = r * (r * s ^ 2) := by ring
      _ ≤ r * (κ * (1 - m ^ 2 + κ / r)) := h10
      _ = _ := by field_simp
  have h10 : 4 * D * (r * s) ≤ δ * (r * (1 - m ^ 2) + κ) + 4 * D ^ 2 * κ / δ := by
    have h11 : 0 ≤ (δ * (r * s) - 2 * D * κ) ^ 2 / (δ * κ) := by positivity
    have h12 : (δ * (r * s) - 2 * D * κ) ^ 2 / (δ * κ) =
        δ * ((r * s) ^ 2 / κ) - 4 * D * (r * s) + 4 * D ^ 2 * κ / δ := by
      field_simp
      ring
    have h13 := mul_le_mul_of_nonneg_left ((div_le_iff₀' hκ).2 h9) hδ.le
    linarith
  have h11 : r * X ≤ 4 * D * (r * s) := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self X).trans h8) hr0.le).trans_eq ?_
    ring
  have h12 : -κ ≤ r * (1 - m ^ 2) := by
    have := nonneg_of_mul_nonneg_right ((sq_nonneg (r * s)).trans h9) hκ
    linarith
  have h13 : (1 - δ) * max 0 (r * (1 - m ^ 2)) ≤ (1 - δ) * (r * (1 - m ^ 2)) + κ := by
    rcases le_total 0 (r * (1 - m ^ 2)) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      nlinarith
  have h14 := (abs_le.1 h7).1
  rw [h5]
  linarith [mul_nonneg hr0.le (sq_nonneg s), le_abs_self D]

end SeibergWitten.LargeField
