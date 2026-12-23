/-
Solutions near a flat ray at the scale on which they see that the field vanishes.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.AwayFromRay
import Canon.Lemmas.SeibergWitten.FlatRay.CriticalDerivatives
import Canon.Lemmas.SeibergWitten.FlatRay.Phase
import Canon.Lemmas.SeibergWitten.FlatRay.Zoom

/-!
# The critical scale

At the distance `r` from a flat ray the field is about `r`, and the parameter of the equations on
this scale is `κ r ^ 3`. Down to the scale `κ ^ (-1 / 3)` a solution is known from the clauses for
solutions near a ray at all larger scales. On the critical scale we get its size: the parts of the
spinor, their derivatives and the curvature are bounded in terms of the distance from the ray.

## Main definitions

* `SeibergWitten.FlatRay.IsRaySolutionTo`: solutions that are near a ray at many scales.

## Main results

* `SeibergWitten.FlatRay.IsRaySolutionTo.exists_zoom_le`: the size at the critical scale.
* `SeibergWitten.FlatRay.exists_phase_zoom`: the phase at the critical scale.
-/

open Complex EmbeddedContact Metric Set SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

variable {D L l m κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}

theorem gradientSq_zoom (b : ℂ) (p : ℂ × ℂ) (hl : 0 < l) (η : ℂ × ℂ → ℂ) :
    gradientSq (zoomForm b l A) (zoomSection b l η) p = l * gradientSq A η ((b, 0) + l • p) := by
  rw [← gradientSq_comp_scale (b, 0) p hl]
  congr 1

theorem curvature_zoomForm (b : ℂ) (p : ℂ × ℂ) (i j : Fin 4) :
    MovingField.curvature (zoomForm b l A) i j p =
      l ^ 2 * MovingField.curvature A i j ((b, 0) + l • p) :=
  connectionCurvature_comp_scale _ _ _ _

private theorem exists_pow_half {x : ℝ} (h0 : 0 < x) (h2 : x < 2) :
    ∃ n : ℕ, 1 / 2 ^ n ≤ x ∧ x < 2 * (1 / 2 ^ n) := by
  classical
  have h : ∃ n : ℕ, (1 / 2 ^ n : ℝ) ≤ x := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h0 (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, by simpa [one_div, inv_pow] using hn.le⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  rcases hn : Nat.find h with _ | m
  · simpa using h2
  · have h1 := Nat.find_min h (m := m) (by lia)
    rw [not_le] at h1
    refine h1.trans_eq ?_
    rw [pow_succ]
    field_simp

/-- The coordinates of a point at the scale `s`. -/
private theorem exists_add_smul_eq {s : ℝ} (b z : ℂ) (hs : 0 < s) :
    ∃ p : ℂ × ℂ, p.1 = 0 ∧ ‖p.2‖ = ‖z‖ / s ∧ (b, 0) + s • p = (b, z) :=
  ⟨(0, s⁻¹ • z), rfl, by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_eq_div], by
    rw [Prod.smul_mk, smul_inv_smul₀ hs.ne', smul_zero, Prod.mk_add_mk, add_zero, zero_add]⟩

/-- The clauses of a solution near a ray, in the first coordinates. -/
private theorem norm_sub_le_of_zoom {D L s : ℝ} (hs : 0 < s)
    (h : IsRaySolution D L κ (zoomProfile b.im s k) (zoomForm b s A) (zoomSection b s α)
      (zoomSection b s β)) {p : ℂ × ℂ} (h1 : ‖p.1 - b‖ < L * s) (h2 : s ≤ ‖p.2‖)
    (h3 : ‖p.2‖ < 2 * s) :
    ‖conj (α p) * β p - raySnd k p‖ ≤ ‖p.2‖ / 16 ∧ ‖p.2‖ / 8 ≤ ‖α p‖ ^ 2 := by
  set q : ℂ × ℂ := s⁻¹ • (p - (b, 0)) with hq
  have hqp : (b, 0) + s • q = p := by
    rw [hq, smul_inv_smul₀ hs.ne']
    abel
  have hn (z : ℂ) : ‖s⁻¹ • z‖ = ‖z‖ / s := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_eq_div]
  have hq1 : ‖q.1‖ < L := by
    show ‖s⁻¹ • (p.1 - b)‖ < L
    rwa [hn, div_lt_iff₀ hs]
  have hq2 : ‖q.2‖ = ‖p.2‖ / s := by
    show ‖s⁻¹ • (p.2 - 0)‖ = _
    rw [hn, sub_zero]
  obtain ⟨h4, h5⟩ := h.le_norm_sq q ⟨by simpa using hq1, by
    rw [mem_ball_zero_iff, hq2, div_lt_iff₀ hs]
    exact h3⟩ (by rwa [hq2, one_le_div hs])
  rw [conj_zoomSection_mul b q hs, raySnd_zoomProfile b q hs.ne', hqp, ← smul_sub, hn, hq2,
    div_div, div_le_div_iff₀ hs (by positivity)] at h4
  rw [norm_zoomSection_sq b q hs, hqp, hq2, div_div, inv_mul_eq_div,
    div_le_div_iff₀ (by positivity) hs] at h5
  constructor
  · refine le_of_mul_le_mul_right ?_ hs
    linarith
  · refine le_of_mul_le_mul_right ?_ hs
    linarith

/-- Seen from the point `b` the solution is near the ray at the scales `1 / 2 ^ n` down to `m`. -/
def IsRaySolutionTo (D L m κ : ℝ) (k : ℝ → ℝ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (α β : ℂ × ℂ → ℂ)
    (b : ℂ) : Prop :=
  ∀ n : ℕ, m ≤ 1 / 2 ^ n → IsFlatProfile (1 / 100) L (zoomProfile b.im (1 / 2 ^ n) k) ∧
    IsRaySolution D L ((1 / 2 ^ n) ^ 3 * κ) (zoomProfile b.im (1 / 2 ^ n) k)
      (zoomForm b (1 / 2 ^ n) A) (zoomSection b (1 / 2 ^ n) α) (zoomSection b (1 / 2 ^ n) β)

namespace IsRaySolutionTo

/-- The zeros are near the ray. -/
theorem norm_sub_le (h : IsRaySolutionTo D L m κ k A α β b) (hL : 1 ≤ L) (hm : 0 < m) {p : ℂ × ℂ}
    (hp : ‖p.1 - b‖ ≤ ‖p.2‖ / 2) (h1 : 2 * m ≤ ‖p.2‖) (h2 : ‖p.2‖ < 2) :
    ‖conj (α p) * β p - raySnd k p‖ ≤ ‖p.2‖ / 16 ∧ ‖p.2‖ / 8 ≤ ‖α p‖ ^ 2 := by
  obtain ⟨n, hn, hn'⟩ := exists_pow_half (by linarith) h2
  set s : ℝ := 1 / 2 ^ n
  have hs : 0 < s := by positivity
  exact norm_sub_le_of_zoom hs (h n (by linarith)).2 (by nlinarith) hn hn'

/-- The size away from the ray. -/
private theorem exists_le_of_le : ∃ B : ℝ, 0 < B ∧ ∀ {D L m κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}, IsRaySolutionTo D L m κ k A α β b → 1 ≤ L → 0 < m →
      B ≤ m ^ 3 * κ → ∀ z : ℂ, 5 * m ≤ ‖z‖ → ‖z‖ < 3 / 2 →
        ‖α (b, z)‖ ^ 2 + ‖β (b, z)‖ ^ 2 ≤ B * ‖z‖ ∧
          ‖z‖ * (gradientSq A α (b, z) + gradientSq A β (b, z)) ≤ B ∧
            ∀ i j, ‖z‖ ^ 2 * |MovingField.curvature A i j (b, z)| ≤ B := by
  obtain ⟨B, hB, H⟩ := exists_le_of_norm_sub_le
  refine ⟨4 * B + 4, by positivity, fun {D L m κ k α β A b} h hL hm hκ z h1 h2 => ?_⟩
  obtain ⟨n, hn, hn'⟩ := exists_pow_half (x := 4 / 3 * ‖z‖) (by linarith) (by linarith)
  obtain ⟨hk, hr⟩ := h n (by linarith)
  have hs : 0 < (1 / 2 ^ n : ℝ) := by positivity
  have hs1 : (1 / 2 ^ n : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ one_le_two
  generalize (1 / 2 ^ n : ℝ) = s at *
  obtain ⟨p, hp1, hp2, hbp⟩ := exists_add_smul_eq b z hs
  have h3 : 3 / 4 ≤ ‖p.2‖ := by
    rw [hp2, le_div_iff₀ hs]
    linarith
  have h4 : ‖p.2‖ < 3 / 2 := by
    rw [hp2, div_lt_iff₀ hs]
    linarith
  have hκ0 : 0 < κ := by
    by_contra h0
    nlinarith [pow_pos hm 3]
  have hκ' : B + 1 ≤ s ^ 3 * κ := by
    have h5 : m ^ 3 * κ ≤ s ^ 3 * κ := by
      gcongr
      linarith
    linarith
  have hball : ∀ q ∈ ball p (1 / 8), q ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 ∧ 5 / 8 < ‖q.2‖ ∧
      ‖q.1‖ < 1 / 8 ∧ ‖q.2‖ < 13 / 8 := fun q hq => by
    rw [mem_ball_iff_norm] at hq
    have h5 : ‖q.1‖ < 1 / 8 := by simpa [hp1] using (norm_fst_le (q - p)).trans_lt hq
    have h6 : ‖q.2 - p.2‖ < 1 / 8 := (norm_snd_le (q - p)).trans_lt hq
    have h7 := abs_le.1 (abs_norm_sub_norm_le q.2 p.2)
    exact ⟨⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩, by linarith, h5,
      by linarith⟩
  obtain ⟨h5, h6, h7⟩ := H (by linarith) hk (by rw [hp1, norm_zero]; linarith) (by linarith)
    (by linarith) (hr.isSolutionOn.mono fun q hq => (hball q hq).1) fun q hq => by
      obtain ⟨h5, h6, h7, h8⟩ := hball q hq
      refine ⟨hr.sum_sq_le q h5, ?_⟩
      have h9 : ‖((b, 0) + s • q).2‖ = s * ‖q.2‖ := by simp [abs_of_pos hs]
      have h10 : ‖((b, 0) + s • q).1 - b‖ = s * ‖q.1‖ := by simp [abs_of_pos hs]
      have h11 := (h.norm_sub_le hL hm (by rw [h9, h10]; nlinarith) (by rw [h9]; nlinarith)
        (by rw [h9]; nlinarith)).1
      rw [h9] at h11
      rw [conj_zoomSection_mul b q hs, raySnd_zoomProfile b q hs.ne', ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_le_iff₀ hs]
      linarith
  rw [norm_zoomSection_sq b p hs, norm_zoomSection_sq b p hs, hbp, ← mul_add] at h5
  rw [gradientSq_zoom b p hs, gradientSq_zoom b p hs, hbp, ← mul_add] at h6
  simp only [curvature_zoomForm, hbp, abs_mul, abs_pow, abs_of_pos hs] at h7
  have hG : 0 ≤ gradientSq A α (b, z) + gradientSq A β (b, z) :=
    add_nonneg (gradientSq_nonneg _) (gradientSq_nonneg _)
  have hz : ‖z‖ ≤ 3 / 2 * s := by linarith
  refine ⟨?_, ?_, fun i j => ?_⟩
  · have h8 := hk.rayLength_le (p := p) (by rw [hp1, norm_zero]; linarith)
    have h9 := abs_le.1 ((le_div_iff₀' (by linarith)).2 h5)
    have h10 : B / (s ^ 3 * κ) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h11 : s⁻¹ * (‖α (b, z)‖ ^ 2 + ‖β (b, z)‖ ^ 2) ≤ 3 := by linarith
    rw [inv_mul_le_iff₀ hs] at h11
    have h12 : 0 ≤ B * ‖z‖ := by positivity
    linarith
  · linarith [mul_le_mul_of_nonneg_right hz hG]
  · have h8 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz 2)
      (abs_nonneg (MovingField.curvature A i j (b, z)))
    rw [mul_pow, mul_assoc] at h8
    linarith [h7 i j]

/-- The size near the ray. -/
private theorem exists_le_of_lt (N : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ {D L m κ : ℝ} {k : ℝ → ℝ}
    {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}, IsRaySolutionTo D L m κ k A α β b →
      2 ≤ L → 0 < m → m < 1 / 5 → 1 ≤ m ^ 3 * κ → m ^ 3 * κ ≤ N → ∀ z : ℂ, ‖z‖ ≤ 5 * m →
        ‖α (b, z)‖ ^ 2 + ‖β (b, z)‖ ^ 2 ≤ B * m ∧
          m * (gradientSq A α (b, z) + gradientSq A β (b, z)) ≤ B ∧
            ∀ i j, m ^ 2 * |MovingField.curvature A i j (b, z)| ≤ B := by
  obtain ⟨B, H⟩ := exists_gradientSq_le (1000 * N)
  obtain ⟨Q, hQ, -, H'⟩ := exists_isSizedAt_of_sum_sq_le 10 one_half_pos
  refine ⟨10 * Q + |B| + Q * (1000 * |N|), by positivity,
    fun {D L m κ k α β A b} h hL hm hm1 hκ hκN z hz => ?_⟩
  obtain ⟨n, hn, hn'⟩ := exists_pow_half (x := 10 * m) (by linarith) (by linarith)
  obtain ⟨hk, hr⟩ := h n (by linarith)
  have hs : 0 < (1 / 2 ^ n : ℝ) := by positivity
  generalize (1 / 2 ^ n : ℝ) = s at *
  obtain ⟨p, hp1, hp2, hbp⟩ := exists_add_smul_eq b z hs
  have h1 : ‖p.2‖ ≤ 1 := by
    rw [hp2, div_le_one hs]
    linarith
  have hκ0 : 0 < κ := by
    by_contra h0
    nlinarith [pow_pos hm 3]
  have hκ1 : 1 ≤ s ^ 3 * κ := by
    refine hκ.trans ?_
    gcongr
    linarith
  have hκ2 : s ^ 3 * κ ≤ 1000 * N := by
    have h2 : s ^ 3 ≤ (10 * m) ^ 3 := by gcongr
    nlinarith
  have hball : closedBall p (1 / 2) ⊆ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 := fun q hq => by
    rw [mem_closedBall_iff_norm] at hq
    have h5 : ‖q.1‖ ≤ 1 / 2 := by simpa [hp1] using (norm_fst_le (q - p)).trans hq
    have h6 : ‖q.2 - p.2‖ ≤ 1 / 2 := (norm_snd_le (q - p)).trans hq
    have h8 := norm_sub_norm_le q.2 p.2
    exact ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩
  have h2 := H hκ1 hκ2 hk hr (p := p) (by rw [hp1, norm_zero]; linarith) h1
  obtain ⟨h3, -, -, h4⟩ := H' _ hκ1 (isOpen_ball.prod isOpen_ball)
    (contDiff_rayFst hk.contDiff).contDiffOn (contDiff_raySnd hk.contDiff).contDiffOn
    hr.isSolutionOn (fun q hq => ⟨(hr.sum_sq_le q hq).trans (by gcongr; norm_num), fun n hn =>
      hk.norm_iteratedFDeriv_le (mem_ball_zero_iff.1 hq.1) (mem_ball_zero_iff.1 hq.2) (by lia)⟩)
    hball
  rw [norm_zoomSection_sq b p hs, norm_zoomSection_sq b p hs, hbp, ← mul_add,
    inv_mul_le_iff₀ hs] at h3
  rw [gradientSq_zoom b p hs, gradientSq_zoom b p hs, hbp, ← mul_add] at h2
  simp only [curvature_zoomForm, hbp, abs_mul, abs_pow, abs_of_pos hs] at h4
  have hG : 0 ≤ gradientSq A α (b, z) + gradientSq A β (b, z) :=
    add_nonneg (gradientSq_nonneg _) (gradientSq_nonneg _)
  have hms : m ≤ s := by linarith
  have hN : 0 ≤ Q * (1000 * |N|) := by positivity
  refine ⟨?_, ?_, fun i j => ?_⟩
  · have h5 := mul_le_mul_of_nonneg_right hn hQ.le
    have h6 : 0 ≤ (|B| + Q * (1000 * |N|)) * m := by positivity
    linarith
  · linarith [mul_le_mul_of_nonneg_right hms hG, le_abs_self B]
  · have h5 := mul_le_mul_of_nonneg_left (hκ2.trans (mul_le_mul_of_nonneg_left (le_abs_self N)
      (by norm_num))) hQ.le
    have h6 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hms 2)
      (abs_nonneg (MovingField.curvature A i j (b, z)))
    linarith [h4 i j, abs_nonneg B]

/-- **The size** of a solution near the ray at all scales. -/
theorem exists_size_le : ∃ N₀ : ℝ, ∀ N, ∃ B : ℝ, 0 < B ∧ ∀ {D L m κ : ℝ} {k : ℝ → ℝ}
    {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}, IsRaySolutionTo D L m κ k A α β b →
      2 ≤ L → 0 < m → m < 1 / 5 → N₀ ≤ m ^ 3 * κ → m ^ 3 * κ ≤ N → ∀ z : ℂ, ‖z‖ < 3 / 2 →
        ‖α (b, z)‖ ^ 2 + ‖β (b, z)‖ ^ 2 ≤ B * (m + ‖z‖) ∧
          m * (gradientSq A α (b, z) + gradientSq A β (b, z)) ≤ B ∧
            ∀ i j, m ^ 2 * |MovingField.curvature A i j (b, z)| ≤ B := by
  obtain ⟨B₁, hB₁, H₁⟩ := exists_le_of_le
  refine ⟨max 1 B₁, fun N => ?_⟩
  obtain ⟨B₂, hB₂, H₂⟩ := exists_le_of_lt N
  refine ⟨B₁ + B₂, by positivity, fun {D L m κ k α β A b} h hL hm hm1 hκ hκN z hz => ?_⟩
  rcases le_total (5 * m) ‖z‖ with h1 | h1
  · obtain ⟨h2, h3, h4⟩ := H₁ h (by linarith) hm ((le_max_right _ _).trans hκ) z h1 hz
    have hG : 0 ≤ gradientSq A α (b, z) + gradientSq A β (b, z) :=
      add_nonneg (gradientSq_nonneg _) (gradientSq_nonneg _)
    refine ⟨?_, ?_, fun i j => ?_⟩
    · have : 0 ≤ B₁ * m + B₂ * (m + ‖z‖) := by positivity
      linarith
    · have := mul_le_mul_of_nonneg_right (show m ≤ ‖z‖ by linarith) hG
      linarith
    · have h5 : m ^ 2 ≤ ‖z‖ ^ 2 := by
        gcongr
        linarith
      have := mul_le_mul_of_nonneg_right h5 (abs_nonneg (MovingField.curvature A i j (b, z)))
      linarith [h4 i j]
  · obtain ⟨h2, h3, h4⟩ := H₂ h hL hm hm1 ((le_max_left _ _).trans hκ) hκN z h1
    refine ⟨?_, by linarith, fun i j => by linarith [h4 i j]⟩
    have : 0 ≤ B₁ * (m + ‖z‖) + B₂ * ‖z‖ := by positivity
    linarith

end IsRaySolutionTo

/-- **The size at the critical scale** of a solution that is near the ray at all scales. -/
theorem IsRaySolutionTo.exists_zoom_le : ∃ N₀ : ℝ, ∀ M, N₀ ≤ M → 1 ≤ M → ∃ B : ℝ, 0 < B ∧
    ∀ {D L l κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ} {p : ℂ × ℂ},
      0 < l → l ^ 3 * κ = 1 → 2 ≤ L → M * l < 1 / 5 →
      IsRaySolutionTo D L (M * l) κ k A α β (b + l * p.1) → l * ‖p.2‖ < 3 / 2 →
      (‖zoomSection b l α p‖ ^ 2 + ‖zoomSection b l β p‖ ^ 2 ≤ B * (M + ‖p.2‖) ∧
        gradientSq (zoomForm b l A) (zoomSection b l α) p +
          gradientSq (zoomForm b l A) (zoomSection b l β) p ≤ B ∧
            ∀ i j, |MovingField.curvature (zoomForm b l A) i j p| ≤ B) ∧
      (2 * M ≤ ‖p.2‖ →
        ‖conj (zoomSection b l α p) * zoomSection b l β p - raySnd (zoomProfile b.im l k) p‖ ≤
          ‖p.2‖ / 16 ∧ ‖p.2‖ / 8 ≤ ‖zoomSection b l α p‖ ^ 2) := by
  obtain ⟨N₀, H⟩ := IsRaySolutionTo.exists_size_le
  refine ⟨N₀, fun M hM hM1 => ?_⟩
  obtain ⟨B, hB, H⟩ := H (M ^ 3)
  refine ⟨B, hB, fun {D L l κ k α β A b p} hl hκ hL hMl h hp => ⟨?_, fun h1 => ?_⟩⟩
  · have hP : (b, 0) + l • p = (b + l * p.1, l * p.2) := by ext <;> simp
    have hn : ‖(l * p.2 : ℂ)‖ = l * ‖p.2‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hl.le]
    have hM3 : (M * l) ^ 3 * κ = M ^ 3 := by rw [mul_pow, mul_assoc, hκ, mul_one]
    obtain ⟨h2, h3, h4⟩ := H h hL (by positivity) hMl (by
      rw [hM3]
      exact hM.trans (le_self_pow₀ hM1 (by norm_num))) hM3.le (l * p.2) (by rwa [hn])
    rw [hn] at h2
    rw [← hP] at h2 h3 h4
    have hG : 0 ≤ gradientSq A α ((b, 0) + l • p) + gradientSq A β ((b, 0) + l • p) :=
      add_nonneg (gradientSq_nonneg _) (gradientSq_nonneg _)
    have hMl : l ≤ M * l := le_mul_of_one_le_left hl.le hM1
    refine ⟨?_, ?_, fun i j => ?_⟩
    · rw [norm_zoomSection_sq b p hl, norm_zoomSection_sq b p hl, ← mul_add, inv_mul_le_iff₀ hl]
      linarith
    · rw [gradientSq_zoom b p hl, gradientSq_zoom b p hl, ← mul_add]
      exact (mul_le_mul_of_nonneg_right hMl hG).trans h3
    · rw [curvature_zoomForm, abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hMl 2) (abs_nonneg _)).trans
        (h4 i j)
  · have hn : ‖((b, 0) + l • p).2‖ = l * ‖p.2‖ := by simp [abs_of_pos hl]
    have h2 := h.norm_sub_le (by linarith) (by positivity) (p := (b, 0) + l • p)
      (by simp; positivity) (by rw [hn]; nlinarith) (by rw [hn]; linarith)
    rw [hn] at h2
    rw [conj_zoomSection_mul b p hl, raySnd_zoomProfile b p hl.ne', ← smul_sub, norm_smul,
      norm_zoomSection_sq b p hl, Real.norm_of_nonneg (inv_nonneg.2 hl.le), inv_mul_le_iff₀ hl,
      le_inv_mul_iff₀ hl]
    exact ⟨h2.1.trans_eq (by ring), Eq.trans_le (by ring) h2.2⟩

/-- **The phase at the critical scale** of a solution that is near the ray at all scales. -/
theorem exists_phase_zoom {K R : ℝ} (hl : 0 < l) (hL : 2 ≤ L) (hm : 0 < m) (hR : l * R ≤ 1)
    (hK : 0 ≤ K) (hlK : l * K ≤ 1) (hmK : 2 * m ≤ l * K)
    (h : IsRaySolution D L κ (zoomProfile b.im 1 k) (zoomForm b 1 A) (zoomSection b 1 α)
      (zoomSection b 1 β))
    (hto : ∀ x : ℂ, ‖x‖ < R → IsRaySolutionTo D L m κ k A α β (b + l * x)) :
    ∃ ξ : ℂ × ℂ → ℝ, ContDiffOn ℝ ∞ ξ {p ∈ ball 0 R | K < ‖p.2‖} ∧
      ∀ p ∈ ball (0 : ℂ × ℂ) R, K < ‖p.2‖ →
        zoomSection b l α p * ‖p.2‖ = ‖zoomSection b l α p‖ * p.2 * exp (I * ξ p) := by
  obtain ⟨ξ, hξ, hξ'⟩ := h.exists_phase
  have hl' : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have hsub : ball (0 : ℂ) (l * R) ×ˢ ball (0 : ℂ) 2 ⊆ ball 0 L ×ˢ ball 0 2 :=
    prod_mono (ball_subset_ball (by linarith)) le_rfl
  obtain ⟨ξ', h1, h2⟩ := exists_phase_of_ne_zero (f := zoomSection b 1 α) (ξ := ξ) (b := 0)
    (r := l * R) (r₀ := l * K) (r₁ := 1) (r₂ := 2) (by positivity) hlK one_lt_two
    (h.isSolutionOn.contDiffOn_first.mono fun p hp => hsub hp.1) (fun p hp h1 h2 => by
      have h3 : ‖p.1 / l‖ < R := by
        rw [norm_div, norm_real, Real.norm_of_nonneg hl.le, div_lt_iff₀ hl, mul_comm]
        exact mem_ball_zero_iff.1 hp.1
      have h4 := ((hto _ h3).norm_sub_le (by linarith) hm (p := (b, 0) + p) (by
        rw [mul_div_cancel₀ _ hl', Prod.fst_add, sub_self, norm_zero]
        positivity) (by
        rw [Prod.snd_add, zero_add]
        linarith) (by
        rw [Prod.snd_add, zero_add]
        exact mem_ball_zero_iff.1 hp.2)).2
      have h5 := norm_zoomSection_sq b p one_pos α
      rw [h2, norm_zero, one_smul, inv_one, one_mul] at h5
      rw [← h5, Prod.snd_add, zero_add] at h4
      have h6 : 0 ≤ l * K := by positivity
      linarith)
    (hξ.mono fun p hp => ⟨hsub hp.1, hp.2⟩) fun p hp => hξ' p (hsub hp)
  have hn (z : ℂ) : ‖l • z‖ = l * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hl.le]
  have hmem : ∀ p ∈ ball (0 : ℂ × ℂ) R, l • p ∈ ball (0 : ℂ) (l * R) ×ˢ ball (0 : ℂ) 2 :=
    fun p hp => by
      rw [mem_ball_zero_iff] at hp
      have h3 := mul_lt_mul_of_pos_left ((norm_fst_le p).trans_lt hp) hl
      have h4 := mul_lt_mul_of_pos_left ((norm_snd_le p).trans_lt hp) hl
      exact ⟨by rwa [mem_ball_zero_iff, Prod.smul_fst, hn], by
        rw [mem_ball_zero_iff, Prod.smul_snd, hn]
        linarith⟩
  have hK' (p : ℂ × ℂ) (hp : K < ‖p.2‖) : l * K < ‖(l • p).2‖ := by
    rw [Prod.smul_snd, hn]
    gcongr
  refine ⟨fun p => ξ' (l • p), h1.comp (contDiff_const_smul l).contDiffOn fun p hp =>
    ⟨hmem p hp.1, hK' p hp.2⟩, fun p hp hp' => ?_⟩
  have h3 := h2 _ (hmem p hp) (hK' p hp')
  have h4 : zoomSection b l α p = ((√l)⁻¹ : ℝ) * zoomSection b 1 α (l • p) := by
    have h5 := congrFun (zoomSection_zoomSection (l := 1) (m := l) (α := α) b zero_le_one) p
    rw [one_mul] at h5
    rw [← h5, zoomSection, Prod.mk_zero_zero, zero_add]
  rw [Prod.smul_snd, hn, ofReal_mul, real_smul] at h3
  have h5 : zoomSection b 1 α (l • p) * ‖p.2‖ =
      ‖zoomSection b 1 α (l • p)‖ * p.2 * exp (I * ξ' (l • p)) := by
    refine mul_left_cancel₀ hl' ?_
    linear_combination h3
  rw [h4, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  push_cast
  linear_combination ((√l)⁻¹ : ℂ) * h5

end SeibergWitten.FlatRay
