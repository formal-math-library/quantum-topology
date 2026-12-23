/-
Two solutions along a flat ray differ by a phase at some distance from the ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.AxisPhase
import Canon.Lemmas.SeibergWitten.FlatRay.ThickSolution
import Canon.Lemmas.SeibergWitten.FlatRay.Window
import Canon.Lemmas.SeibergWitten.MovingField.FarLength

/-!
# Phases off a flat ray

The length of the field along a flat ray is `c t ^ 3`, with a small number `c`.  Where the distance
from the ray is larger than this length, up to a constant factor, a solution has no zeros, and its
part along the field is nearly as long as the field.  So two solutions differ by a phase there.

## Main result

* `SeibergWitten.FlatRay.exists_hasPhase_off_ray`: **phases off the ray**.
-/

open Complex Metric SeibergWitten.MovingField
open scoped ComplexConjugate ContDiff

namespace SeibergWitten.FlatRay

/-- The square of the spinor is near the field at some distance from the ray. -/
private theorem norm_sub_raySnd_le {D L m κ : ℝ} {k : ℝ → ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    {α β : ℂ × ℂ → ℂ} {b : ℂ} (hm : 0 < m) (h : IsRaySolution D L κ (zoomProfile b.im m k)
      (zoomForm b m A) (zoomSection b m α) (zoomSection b m β)) {p : ℂ × ℂ}
    (hp : ‖p.1 - b‖ < m * L) (h1 : m ≤ ‖p.2‖) (h2 : ‖p.2‖ < 2 * m) :
    ‖conj (α p) * β p - raySnd k p‖ ≤ ‖p.2‖ / 16 := by
  have h3 : (b, 0) + m • (m⁻¹ • (p - (b, 0))) = p := by
    rw [smul_inv_smul₀ hm.ne', add_sub_cancel]
  have h4 : ‖(m⁻¹ • (p - (b, 0))).2‖ = ‖p.2‖ / m := by
    rw [Prod.smul_snd, Prod.snd_sub, sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg hm.le,
      inv_mul_eq_div]
  have h5 := (h.le_norm_sq (m⁻¹ • (p - (b, 0))) ⟨mem_ball_zero_iff.2 ?_, mem_ball_zero_iff.2 ?_⟩
    ?_).1
  · rw [conj_zoomSection_mul b _ hm, raySnd_zoomProfile b _ hm.ne', ← smul_sub, h3, h4, norm_smul,
      norm_inv, Real.norm_of_nonneg hm.le, inv_mul_eq_div, div_right_comm] at h5
    exact (div_le_div_iff_of_pos_right hm).1 h5
  · rw [Prod.smul_fst, Prod.fst_sub, norm_smul, norm_inv, Real.norm_of_nonneg hm.le, inv_mul_eq_div,
      div_lt_iff₀' hm]
    exact hp
  · rwa [h4, div_lt_iff₀ hm]
  · rwa [h4, one_le_div hm]

/-- **Phases off the ray** at one scale. -/
private theorem exists_hasPhase_of_isRaySolution (D R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ,
    ∀ {L κ : ℝ} {k : ℝ → ℝ} {A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : Fin 2 → ℂ × ℂ → ℂ} {z : ℂ},
      K ≤ κ → 4 ≤ L → IsFlatProfile (1 / 100) L k →
      (∀ i, IsRaySolution D L κ k (A i) (α i) (β i)) →
      (∀ i, ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 → 1 / 2 ≤ ‖p.2‖ → ‖p.2‖ < 2 →
        ‖conj (α i p) * β i p - raySnd k p‖ ≤ ‖p.2‖ / 16) →
      3 / 4 ≤ ‖z‖ → ‖z‖ ≤ 3 / 2 → HasPhase ε R κ 1 A α β (0, z) := by
  obtain ⟨D₁, h1⟩ := exists_isThickSolution D 1 (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨D₂, h2⟩ := exists_isVacuumOn_ray (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨K₁, hK₁, h3⟩ := exists_hasPhase_of_norm_firstPart (max D₁ D₂) R
    (show (0 : ℝ) < 1 / 8 by norm_num) hε
  obtain ⟨K₂, hK₂, h4⟩ := exists_abs_norm_firstPart_sub_one_le (max D₁ D₂)
    (show (0 : ℝ) < 1 / 8 by norm_num) (show 0 < 1 / K₁ / 2 by positivity)
  refine ⟨max 1 (max K₁ K₂), fun {L κ k A α β z} hκ hL hk h h5 hz hz' => ?_⟩
  obtain ⟨hκ0, hκ⟩ := max_le_iff.1 hκ
  obtain ⟨hκ1, hκ2⟩ := max_le_iff.1 hκ
  obtain ⟨s, t, hst, hf⟩ := h2 hk
  set U : Set (ℂ × ℂ) := {p ∈ ball 0 1 ×ˢ ball 0 2 | 1 / 4 < ‖p.2‖}
  have hU : IsOpen U := (isOpen_ball.prod isOpen_ball).inter
    (isOpen_lt continuous_const continuous_snd.norm)
  have hUL {p : ℂ × ℂ} (hp : p ∈ U) : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 :=
    ⟨ball_subset_ball (by linarith) hp.1.1, hp.1.2⟩
  have h6 (i) : IsThickSolution s t (α i) (β i) (A i) (max D₁ D₂) κ U := by
    obtain ⟨s', t', hf', h6⟩ := h1 hκ0 hk (h i)
    refine (h6 0 (by rw [norm_zero]; linarith)).congr (zero_le_one.trans hκ0)
      (hst.subset hU fun p hp => ⟨hUL hp, hp.2⟩) fun p hp => ?_
    rw [(hf p (hUL hp) hp.2).1, (hf p (hUL hp) hp.2).2, (hf' p (hUL hp) hp.2).1,
      (hf' p (hUL hp) hp.2).2]
    exact ⟨rfl, rfl⟩
  -- the points near `z`
  have h7 {p : ℂ × ℂ} (hp : p ∈ closedBall ((0 : ℂ), z) (1 / 4)) :
      ‖p.1‖ ≤ 1 / 4 ∧ 1 / 2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 7 / 4 := by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, dist_zero_right, dist_eq_norm] at hp
    have h8 := norm_sub_norm_le z p.2
    rw [norm_sub_rev] at h8
    exact ⟨hp.1, by linarith [hp.2], by linarith [hp.2, norm_le_norm_add_norm_sub' p.2 z]⟩
  have h8 {p : ℂ × ℂ} (hp : p ∈ closedBall ((0 : ℂ), z) (1 / 4)) : p ∈ U := by
    obtain ⟨h8, h9, h10⟩ := h7 hp
    exact ⟨⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩, by linarith⟩
  have h9 {p : ℂ × ℂ} (hp : p ∈ closedBall ((0 : ℂ), z) (1 / 8)) :
      closedBall p (1 / 8) ⊆ closedBall ((0 : ℂ), z) (1 / 4) :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hp])
  refine h3 κ hκ1 h6 (fun p hp => h8 (closedBall_subset_closedBall (by norm_num) hp)) fun p hp => ?_
  have h10 (i) := h4 κ hκ2 (h6 i) ((h9 hp).trans fun q => h8) fun q hq => by
    obtain ⟨h11, h12, h13⟩ := h7 (h9 hp hq)
    have h14 := hf q (hUL (h8 (h9 hp hq))) (h8 (h9 hp hq)).2
    exact hk.le_norm_firstPart_sq (by linarith) h12 (h5 i q (by linarith) h12 (by linarith)) h14.1
      h14.2
  refine (abs_sub_le _ 1 _).trans ?_
  rw [abs_sub_comm 1]
  linarith [h10 0, h10 1]

/-- **Phases off the ray.** -/
theorem exists_hasPhase_off_ray : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∃ c₀ δ : ℝ,
    0 < c₀ ∧ 0 < δ ∧ ∀ c, 0 < c → c ≤ c₀ → ∀ ε R, 0 < ε → 0 < R → ∃ K : ℝ, 0 < K ∧ ∀ {κ : ℝ}
      {A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : Fin 2 → ℂ × ℂ → ℂ} {b z : ℂ},
      (∀ i, IsAlongRay D L κ {b | |b.im| ≤ 1} (fun t => c * t ^ 3) (A i) (α i) (β i)) →
      |b.im| ≤ 1 / 2 → ‖z‖ ≤ 1 → |c * b.im ^ 3| ≤ δ * ‖z‖ → K ≤ κ * ‖z‖ ^ 3 →
        HasPhase ε R κ ‖z‖ A α β (b, z) := by
  obtain ⟨D₀, h0⟩ := exists_isRaySolution_zoom
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨L₀, h0⟩ := h0 D hD
  refine ⟨max L₀ 4, fun L hL => ?_⟩
  obtain ⟨hL₀, hL⟩ := max_le_iff.1 hL
  obtain ⟨δ, K₀, hδ, hK₀, h0⟩ := h0 L hL₀
  have hη : 0 < min δ (1 / (200 * L)) := by positivity
  refine ⟨min δ (1 / (200 * L)) / (6 * (L + 1) ^ 2), min (δ / 3) (1 / 300), by positivity,
    by positivity, fun c hc hcc ε R hε hR => ?_⟩
  rw [le_div_iff₀ (by positivity), mul_left_comm, ← mul_assoc] at hcc
  obtain ⟨K₁, h1⟩ := exists_hasPhase_of_isRaySolution D (R / (1 / 2))
    (mul_pos one_half_pos hε)
  refine ⟨27 * (K₀ + |K₁|), by positivity, fun {κ A α β b z} h hb hz hkz hκz => ?_⟩
  have h2 : 0 < κ * ‖z‖ ^ 3 := lt_of_lt_of_le (by positivity) hκz
  have hz0 : 0 < ‖z‖ := (norm_nonneg z).lt_of_ne' fun h => by simp [h] at h2
  have hκ : 0 < κ := (mul_pos_iff_of_pos_right (by positivity)).1 h2
  -- the scale
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (x := 3 / 2 / ‖z‖) (y := 2)
    (by rw [one_le_div hz0]; linarith) one_lt_two
  rw [le_div_iff₀ hz0] at hn
  rw [div_lt_iff₀ hz0, pow_succ] at hn'
  have h8 : (8 : ℝ) ^ n * ‖z‖ ^ 3 ≤ 27 / 8 := by
    have h3 := pow_le_pow_left₀ (by positivity) hn 3
    rw [mul_pow, ← pow_mul, mul_comm n, pow_mul] at h3
    norm_num at h3
    exact h3
  have hk : ContDiff ℝ ∞ fun t : ℝ => c * t ^ 3 := by fun_prop
  have hkb (t : ℝ) (ht : |t - b.im| < L) (m : ℕ) (hm : 1 ≤ m) (hm4 : m ≤ 4) :
      |iteratedDeriv m (fun t => c * t ^ 3) t| ≤ min δ (1 / (200 * L)) :=
    (abs_iteratedDeriv_cube_le hc.le (by linarith) (by linarith [abs_sub_abs_le_abs_sub t b.im]) hm
      hm4).trans hcc
  have h3 (i) := h0 hk (fun t ht m hm hm4 => (hkb t ht m hm hm4).trans (min_le_left _ _))
    (h i b (show |b.im| ≤ 1 by linarith))
  have h4 : K₀ * 8 ^ (n + 1) ≤ κ := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hz0 3)
    refine le_trans ?_ hκz
    rw [pow_succ]
    nlinarith [abs_nonneg K₁]
  have h5 {e : ℝ} (he : 0 ≤ e) (hke : |c * b.im ^ 3| ≤ e * ‖z‖) :
      |c * b.im ^ 3| * 2 ^ n ≤ 3 / 2 * e :=
    (mul_le_mul_of_nonneg_right hke (by positivity)).trans (by nlinarith)
  have h6 := h5 (by positivity) (hkz.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hz0.le))
  have h7 := h5 (by norm_num) (hkz.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hz0.le))
  have h9 : K₀ * 8 ^ n ≤ κ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    n.le_succ) hK₀.le).trans h4
  have h10 : |c * b.im ^ 3| * 2 ^ (n + 1) ≤ δ := by
    rw [pow_succ (2 : ℝ)]
    linarith
  have hl : (0 : ℝ) < 1 / 2 ^ n := by positivity
  have hκl : κ / 8 ^ n = (1 / 2 ^ n) ^ 3 * κ := by
    rw [div_pow, one_pow, ← pow_mul, mul_comm n, pow_mul, one_div_mul_eq_div]
    norm_num
  have h11 (i) := h3 i n h9 (by linarith)
  have h12 (i) := h3 i (n + 1) h4 h10
  have h13 : K₁ ≤ κ / 8 ^ n := by
    refine (le_abs_self K₁).trans ((le_div_iff₀ (by positivity)).2 ?_)
    refine le_of_mul_le_mul_right (le_trans ?_ hκz) (pow_pos hz0 3)
    nlinarith [abs_nonneg K₁]
  have h14 : IsFlatProfile (1 / 100) L (zoomProfile b.im (1 / 2 ^ n) fun t => c * t ^ 3) := by
    refine .zoom hk hl (div_le_self zero_le_one (one_le_pow₀ one_le_two)) hkb
      ((min_le_right _ _).trans (one_div_le_one_div_of_le (by norm_num) (by linarith))) ?_
    have h16 : L * min δ (1 / (200 * L)) ≤ 1 / 200 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)).trans_eq (by field_simp)
    rw [div_div_eq_mul_div, div_one]
    linarith
  have h15 (i) (p : ℂ × ℂ) (hp : ‖p.1‖ ≤ 1) (hp1 : 1 / 2 ≤ ‖p.2‖) (hp2 : ‖p.2‖ < 2) :
      ‖conj (zoomSection b (1 / 2 ^ n) (α i) p) * zoomSection b (1 / 2 ^ n) (β i) p -
        raySnd (zoomProfile b.im (1 / 2 ^ n) fun t => c * t ^ 3) p‖ ≤ ‖p.2‖ / 16 := by
    rcases le_or_gt 1 ‖p.2‖ with hp3 | hp3
    · exact ((h11 i).le_norm_sq p
        ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 hp2⟩ hp3).1
    · have h16 := h12 i
      rw [pow_succ (2 : ℝ), ← one_div_mul_one_div, ← zoomForm_zoomForm,
        ← zoomSection_zoomSection _ hl.le, ← zoomSection_zoomSection _ hl.le,
        ← zoomProfile_zoomProfile] at h16
      exact norm_sub_raySnd_le (b := 0) one_half_pos h16 (by rw [sub_zero]; linarith) hp1
        (by linarith)
  have h16 : ‖(1 / 2 ^ n : ℝ)⁻¹ • z‖ = 2 ^ n * ‖z‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hl.le, one_div, inv_inv]
  refine hasPhase_of_zoom_one hκ hl one_half_pos hR.le ?_
    (hκl ▸ h1 h13 hL h14 h11 h15 (by linarith) (by linarith))
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  linarith

end SeibergWitten.FlatRay
