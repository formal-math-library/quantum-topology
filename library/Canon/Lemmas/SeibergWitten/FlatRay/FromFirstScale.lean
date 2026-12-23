/-
Solutions of the Seiberg-Witten equations near a flat zero of the field, from a fixed scale.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.AlongZeros
import Canon.Lemmas.SeibergWitten.FlatRay.FirstScale

/-!
# From the first scale to the zero of the field

If the zeros of solutions tend to a flat ray at a fixed scale, the solutions are near the ray at all
smaller scales down to the critical one, and there they are solutions along a line of zeros.

## Main results

* `SeibergWitten.FlatRay.exists_isRaySolution_zoom_of_isNearRay`: **all scales**.
* `SeibergWitten.FlatRay.exists_isAlongZeros_of_isNearRay`: **near the zero of the field**.
-/

open Complex MeasureTheory Metric Set SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

variable {D L κ l : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}

/-- The derivatives of the length of the field at another scale. -/
private theorem abs_iteratedDeriv_zoomProfile_le {δ : ℝ} (hk : ContDiff ℝ ∞ k) (hl : 0 < l)
    (hl1 : l ≤ 1) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (h : |iteratedDeriv n k (l * t)| ≤ δ) :
    |iteratedDeriv n (zoomProfile 0 l k) t| ≤ δ := by
  have h1 : zoomProfile 0 l k = fun x => k (l * x) / l := funext fun x => by simp [zoomProfile]
  rw [h1, iteratedDeriv_div_const,
    iteratedDeriv_comp_const_mul (hk.of_le (by exact_mod_cast le_top)), abs_div, abs_mul,
    abs_of_pos hl, abs_of_pos (pow_pos hl n), div_le_iff₀ hl]
  have h2 : l ^ n ≤ l := pow_le_of_le_one hl.le hl1 (by omega)
  nlinarith [abs_nonneg (iteratedDeriv n k (l * t))]

/-- **All scales**, from the first one. -/
theorem exists_isRaySolution_zoom_of_isNearRay : ∃ D₀ L₀ : ℝ, 0 < D₀ ∧ ∀ L, L₀ ≤ L → ∃ δ K : ℝ,
    0 < δ ∧ 0 < K ∧ ∀ D k₁, 0 < k₁ → ∃ η K' : ℝ, 0 < η ∧ ∀ {κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}, K' ≤ κ → IsFlatProfile δ L k →
      (∀ t, 1 ≤ |t| → |t| < L → k₁ ≤ |k t|) →
      (∀ s : ℝ, IsNearRay D η L κ k (zoomForm s 1 A) (zoomSection s 1 α) (zoomSection s 1 β)) →
        ∀ n : ℕ, 2 ≤ n → K * 8 ^ n ≤ κ → |k 0| * 2 ^ n ≤ δ →
          IsRaySolution D₀ L (κ / 8 ^ n) (zoomProfile 0 (1 / 2 ^ n) k) (zoomForm 0 (1 / 2 ^ n) A)
            (zoomSection 0 (1 / 2 ^ n) α) (zoomSection 0 (1 / 2 ^ n) β) := by
  obtain ⟨D₁, h1⟩ := exists_isRaySolution_zoom
  obtain ⟨D₂, δ₂, hD₂, hδ₂, h2⟩ := exists_isRaySolution_of_isNearRay
  obtain ⟨L₁, h1⟩ := h1 (max D₁ D₂) (le_max_left _ _)
  refine ⟨max D₁ D₂, max L₁ 12, by positivity, fun L hL => ?_⟩
  obtain ⟨δ, K, hδ, hK, h1⟩ := h1 L ((le_max_left _ _).trans hL)
  refine ⟨min δ δ₂, K, by positivity, hK, fun D k₁ hk₁ => ?_⟩
  obtain ⟨η, K', hη, hK', h2⟩ := h2 L D k₁ ((le_max_right _ _).trans hL) hk₁
  refine ⟨η, K', hη, fun {κ k α β A} hκ hk hk1 h n hn hn1 hn2 => ?_⟩
  have h3 := (h2 hκ ⟨hk.contDiff, fun t ht n hn =>
    (hk.abs_iteratedDeriv_le t ht n hn).trans (min_le_right _ _)⟩ hk1 h).mono (le_max_right D₁ D₂)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h4 (n : ℕ) : (1 / 4 : ℝ) * (1 / 2 ^ n) = 1 / 2 ^ (2 + n) := by
    rw [pow_add]
    field_simp
    norm_num
  have h5 : ContDiff ℝ ∞ (zoomProfile 0 (1 / 4) k) :=
    (hk.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const _
  have h6 := h1 (κ := κ / 64) (α := zoomSection 0 (1 / 4) α) (β := zoomSection 0 (1 / 4) β)
    (A := zoomForm 0 (1 / 4) A) (b := 0) h5 (fun t ht n hn hn4 => by
      rw [zero_im, sub_zero] at ht
      refine abs_iteratedDeriv_zoomProfile_le hk.contDiff (by norm_num) (by norm_num) hn
        ((hk.abs_iteratedDeriv_le _ ?_ n hn4).trans (min_le_left _ _))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith [abs_nonneg t]) (by
      rw [zero_im, zoomForm_zoomForm, zoomSection_zoomSection _ (by norm_num),
        zoomSection_zoomSection _ (by norm_num), zoomProfile_zoomProfile, mul_one]
      exact h3) n (by
      rw [pow_add] at hn1
      linarith) (by
      rw [pow_add] at hn2
      have h7 : zoomProfile 0 (1 / 4) k (0 : ℂ).im = 4 * k 0 := by
        simp [zoomProfile]
        ring
      rw [h7, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [min_le_left δ δ₂])
  rw [zero_im, zoomForm_zoomForm, zoomSection_zoomSection _ (by norm_num),
    zoomSection_zoomSection _ (by norm_num), zoomProfile_zoomProfile, h4] at h6
  rwa [show κ / 8 ^ (2 + n) = κ / 64 / 8 ^ n by rw [pow_add, div_div]; norm_num]

/-- A ray solution over a disc is one over the smaller discs in it. -/
theorem IsRaySolution.zoom_one {L' : ℝ} {b : ℂ} (h : IsRaySolution D L κ k A α β)
    (hb : ‖b‖ + L' ≤ L) : IsRaySolution D L' κ (zoomProfile b.im 1 k) (zoomForm b 1 A)
      (zoomSection b 1 α) (zoomSection b 1 β) := by
  have hm (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) L' ×ˢ ball (0 : ℂ) 2) :
      (b, 0) + (1 : ℝ) • p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 := by
    have h1 : ‖p.1‖ < L' ∧ ‖p.2‖ < 2 := by simpa using hp
    have h2 := norm_add_le b p.1
    simp only [mem_prod, mem_ball_zero_iff, one_smul, Prod.fst_add, Prod.snd_add, zero_add]
    exact ⟨by linarith, h1.2⟩
  have hs (p : ℂ × ℂ) : ((b, 0) + (1 : ℝ) • p).2 = p.2 := by simp
  refine ⟨?_, fun p hp => ?_, fun b₁ hb₁ Q hQ hQb => ?_, fun p hp h1 => ?_, ?_⟩
  · have h4 := (isSolutionOn_zoom h.isSolutionOn one_pos b).mono
      (V := ball (0 : ℂ) L' ×ˢ ball (0 : ℂ) 2) fun p hp => hm p hp
    rwa [one_pow, one_mul] at h4
  · have h4 := h.sum_sq_le _ (hm p hp)
    simpa only [antiSelfDual_zoomForm, one_pow, one_mul] using h4
  · have h4 := h.integral_le (b + b₁) (fun x hx => ?_) ((fun p => (b, 0) + p) '' Q)
      (hQ.image (continuous_const.add continuous_id)) ?_
    · have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
        Measure.prod.instIsAddHaarMeasure _ _
      rw [(measurePreserving_add_left volume ((b, 0) : ℂ × ℂ)).setIntegral_image_emb
        (measurableEmbedding_addLeft _)] at h4
      refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun p => ?_))) h4
      beta_reduce
      rw [rayLength_zoomProfile b p one_pos, norm_zoomSection_sq b p one_pos,
        norm_zoomSection_sq b p one_pos, inv_one, one_mul, one_mul, one_mul, one_smul]
    · have h5 := mem_ball_zero_iff.1 (hb₁ (show x - b ∈ ball b₁ 1 by
        rwa [mem_ball, dist_eq, sub_sub, ← dist_eq]))
      have h6 := norm_add_le b (x - b)
      rw [add_sub_cancel] at h6
      rw [mem_ball_zero_iff]
      linarith
    · rintro _ ⟨p, hp, rfl⟩
      have h5 := hQb hp
      simp only [mem_prod, mem_ball, dist_eq, Prod.fst_add, Prod.snd_add, zero_add,
        add_sub_add_left_eq_sub] at h5 ⊢
      exact h5
  · have h4 := h.le_norm_sq _ (hm p hp) (by rwa [hs])
    rw [hs] at h4
    rw [conj_zoomSection_mul b p one_pos, raySnd_zoomProfile b p one_ne_zero, ← smul_sub, norm_smul,
      norm_zoomSection_sq b p one_pos, inv_one, norm_one, one_mul, one_mul]
    exact h4
  · obtain ⟨ξ, hξ, h4⟩ := h.exists_phase
    refine ⟨fun p => ξ ((b, 0) + (1 : ℝ) • p), hξ.comp (contDiff_const.add
      (contDiff_const_smul _)).contDiffOn fun p hp => ⟨hm p hp.1, by rw [hs]; exact hp.2⟩,
      fun p hp hp1 => ?_⟩
    have h5 := h4 _ (hm p hp) (by rwa [hs])
    rw [hs] at h5
    simpa [zoomSection] using h5

/-- **Near a flat zero of the field** solutions are solutions along a line of zeros, if at a fixed
scale their zeros tend to the ray. -/
theorem exists_isAlongZeros_of_isNearRay : ∃ L δ : ℝ, 0 < δ ∧ ∀ C, ∃ K : ℝ, 0 < K ∧ ∀ δ' R, 0 < δ' →
    δ' ≤ 1 → 0 < R → ∀ D k₁, 0 < k₁ → ∃ η K' : ℝ, 0 < η ∧ ∀ {κ l : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}, K' ≤ κ → l = κ ^ (-(1 / 3) : ℝ) → IsFlatProfile δ L k →
        (∀ t, |t| ≤ R * l → |deriv k t| * (R + 1) ≤ δ' / 2) → |k 0| ≤ C * l →
        (∀ t, 1 ≤ |t| → |t| < L → k₁ ≤ |k t|) →
        (∀ s : ℝ, IsNearRay D η L κ k (zoomForm s 1 A) (zoomSection s 1 α) (zoomSection s 1 β)) →
          IsAlongZeros 1 (k 0 / l) (-(I / 2)) K δ' R (raySnd (zoomProfile 0 l k)) (zoomForm 0 l A)
            (zoomSection 0 l α) (zoomSection 0 l β) := by
  obtain ⟨D₁, h1⟩ := exists_isAlongZeros
  obtain ⟨D₂, δ₂, hD₂, hδ₂, h2⟩ := exists_isRaySolution_of_isNearRay
  obtain ⟨L, δ, hδ, h1⟩ := h1 (max D₁ D₂) (le_max_left _ _)
  refine ⟨max (L + 1) 12, min δ δ₂, by positivity, fun C => ?_⟩
  obtain ⟨K, hK, h1⟩ := h1 C
  refine ⟨K, hK, fun δ' R hδ' hδ1 hR D k₁ hk₁ => ?_⟩
  obtain ⟨K₁, h1⟩ := h1 δ' R hδ' hδ1 hR
  obtain ⟨η, K₂, hη, hK₂, h2⟩ := h2 (max (L + 1) 12) D k₁ (le_max_right _ _) hk₁
  refine ⟨η, max (64 * K₁) K₂, hη, fun {κ l k α β A} hκ hl hk hk1 hk0 hk2 h => ?_⟩
  have hκ0 : 0 < κ := hK₂.trans_le ((le_max_right _ _).trans hκ)
  have h3 := (h2 ((le_max_right _ _).trans hκ) ⟨hk.contDiff, fun t ht n hn =>
    (hk.abs_iteratedDeriv_le t ht n hn).trans (min_le_right _ _)⟩ hk2 h).mono (le_max_right D₁ D₂)
  have hl1 : 4 * l = (κ / 64) ^ (-(1 / 3) : ℝ) := by
    have h4 : (64 : ℝ) ^ (-(1 / 3) : ℝ) = 1 / 4 := by
      rw [show (64 : ℝ) = 4 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [Real.div_rpow hκ0.le (by norm_num), ← hl, h4]
    ring
  have hl0 : 0 < l := hl ▸ Real.rpow_pos_of_pos hκ0 _
  have h5 : ContDiff ℝ ∞ (zoomProfile 0 (1 / 4) k) :=
    (hk.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const _
  have h7 : zoomProfile 0 (1 / 4) k (0 : ℂ).im = 4 * k 0 := by
    simp [zoomProfile]
    ring
  have h6 := h1 (κ := κ / 64) (l := 4 * l) (α := zoomSection 0 (1 / 4) α)
    (β := zoomSection 0 (1 / 4) β) (A := zoomForm 0 (1 / 4) A) (b := 0)
    (by linarith [(le_max_left (64 * K₁) K₂).trans hκ]) hl1 h5 (fun t ht n hn hn4 => by
      rw [zero_im, sub_zero] at ht
      refine abs_iteratedDeriv_zoomProfile_le hk.contDiff (by norm_num) (by norm_num) hn
        ((hk.abs_iteratedDeriv_le _ ?_ n hn4).trans (min_le_left _ _))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith [abs_nonneg t, le_max_left (L + 1) 12]) (fun t ht => by
      rw [zero_im, sub_zero] at ht
      rw [deriv_zoomProfile (by norm_num), zero_add]
      refine hk1 _ ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith) (by
      rw [h7, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith) (fun b' hb' => h3.zoom_one (by
        linarith [mem_ball_zero_iff.1 hb', le_max_left (L + 1) 12]))
  have h8 : (1 / 4 : ℝ) * (4 * l) = l := by ring
  rw [h7, zero_im, zoomForm_zoomForm, zoomSection_zoomSection _ (by norm_num),
    zoomSection_zoomSection _ (by norm_num), zoomProfile_zoomProfile, h8,
    mul_div_mul_left _ _ (by norm_num)] at h6
  exact h6

end SeibergWitten.FlatRay
