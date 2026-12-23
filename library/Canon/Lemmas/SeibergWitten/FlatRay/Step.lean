/-
Solutions near a flat ray at half the scale.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.HalfCurvature
import Canon.Lemmas.SeibergWitten.FlatRay.HalfEnergy
import Canon.Lemmas.SeibergWitten.FlatRay.HalfZeros
import Canon.Lemmas.SeibergWitten.FlatRay.Phase
import Canon.Lemmas.SeibergWitten.FlatRay.Zoom
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Solutions near a flat ray at half the scale

A solution near a flat ray is one at half the scale, too, and the bound of its energy there does not
depend on that at the first scale.

## Main result

* `SeibergWitten.FlatRay.exists_isRaySolution_half`
-/

open Complex MeasureTheory Metric Set SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff Pointwise

noncomputable section

namespace SeibergWitten.FlatRay

theorem IsFlatProfile.mono {δ δ' L : ℝ} {k : ℝ → ℝ} (h : IsFlatProfile δ L k) (hδ : δ ≤ δ') :
    IsFlatProfile δ' L k where
  contDiff := h.contDiff
  abs_iteratedDeriv_le t ht n hn := (h.abs_iteratedDeriv_le t ht n hn).trans hδ

/-- Integrals in coordinates of another scale. -/
private theorem setIntegral_comp_half (f : ℂ × ℂ → ℝ) (b : ℂ) :
    ∫ p in ball b 1 ×ˢ ball 0 2, f ((1 / 2 : ℝ) • p) =
      16 * ∫ p in ball ((1 / 2 : ℝ) • b) (1 / 2) ×ˢ ball 0 1, f p := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) • (ball b 1 ×ˢ ball (0 : ℂ) 2) =
      ball ((1 / 2 : ℝ) • b) (1 / 2) ×ˢ ball 0 1 := by
    rw [smul_set_prod, _root_.smul_ball h0.ne', _root_.smul_ball h0.ne']
    norm_num
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [Measure.setIntegral_comp_smul_of_pos _ _ _ h0, h1]
  norm_num [Module.finrank_prod, Complex.finrank_real_complex]

/-- **One step**: solutions near a ray at half the scale. -/
theorem exists_isRaySolution_half : ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D, ∃ L₀ : ℝ, ∀ L, L₀ ≤ L →
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ {κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}, K ≤ κ → IsFlatProfile δ L k → IsRaySolution D L κ k A α β →
        IsRaySolution D₀ L (κ / 8) (zoomProfile 0 (1 / 2) k) (zoomForm 0 (1 / 2) A)
          (zoomSection 0 (1 / 2) α) (zoomSection 0 (1 / 2) β) := by
  obtain ⟨D₀, hD₀, h1⟩ := exists_integral_half_le
  refine ⟨D₀, hD₀, fun D => ?_⟩
  obtain ⟨L₁, h1⟩ := h1 D
  obtain ⟨L₂, h2⟩ := exists_sum_sq_half_le D
  obtain ⟨L₃, h3⟩ := exists_norm_sub_half_le D
  refine ⟨max L₁ (max L₂ L₃), fun L hL => ?_⟩
  obtain ⟨δ₁, K₁, hδ₁, hK₁, h1⟩ := h1 L ((le_max_left _ _).trans hL)
  obtain ⟨K₂, hK₂, h2⟩ := h2 L ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
  obtain ⟨δ₃, K₃, hδ₃, hK₃, h3⟩ := h3 L ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  refine ⟨min δ₁ (min (1 / 100) δ₃), max K₁ (max K₂ K₃), by positivity, by positivity,
    fun {κ k α β A} hκ hk h => ?_⟩
  replace h1 {b : ℂ} := h1 (b := b) ((le_max_left _ _).trans hκ) (hk.mono (min_le_left _ _)) h
  replace h2 {p : ℂ × ℂ} := h2 (p := p) ((le_max_left _ _).trans ((le_max_right _ _).trans hκ))
    (hk.mono ((min_le_right _ _).trans (min_le_left _ _))) h
  replace h3 {p : ℂ × ℂ} := h3 (p := p) ((le_max_right _ _).trans ((le_max_right _ _).trans hκ))
    (hk.mono ((min_le_right _ _).trans (min_le_right _ _))) h
  have hl : (0 : ℝ) < 1 / 2 := by norm_num
  have hq (p : ℂ × ℂ) : ‖(((0 : ℂ), (0 : ℂ)) + (1 / 2 : ℝ) • p).1‖ = ‖p.1‖ / 2 ∧
      ‖(((0 : ℂ), (0 : ℂ)) + (1 / 2 : ℝ) • p).2‖ = ‖p.2‖ / 2 := by
    simp [div_eq_inv_mul]
  have hz (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2) :
      ‖p.1‖ < L ∧ ‖p.2‖ < 2 := by simpa using hp
  refine ⟨?_, fun p hp => ?_, fun b hb Q hQ hQb => ?_, fun p hp hp1 => ?_, ?_⟩
  · have h4 := (isSolutionOn_zoom h.isSolutionOn hl 0).mono
      (V := ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2) fun p hp => ?_
    · rwa [show (1 / 2 : ℝ) ^ 3 * κ = κ / 8 by ring] at h4
    · have h5 := hz p hp
      have h6 := norm_nonneg p.1
      simp only [mem_preimage, mem_prod, mem_ball_zero_iff, hq]
      constructor <;> linarith
  · have h5 := hz p hp
    have h4 := h2 (p := (0, 0) + (1 / 2 : ℝ) • p) (by rw [(hq p).1]; linarith)
      (by rw [(hq p).2]; linarith)
    simp only [antiSelfDual_zoomForm, mul_pow, ← Finset.mul_sum] at h4 ⊢
    linarith
  · have h5 := mem_ball_zero_iff.1 (hb (mem_ball_self one_pos))
    have h4 := h1 (b := (1 / 2 : ℝ) • b) (by
      rw [norm_smul, Real.norm_of_nonneg hl.le]
      linarith)
    set f : ℂ × ℂ → ℝ := fun p =>
      κ * (rayLength k p * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|)
    have hf : ContinuousOn f (ball 0 L ×ˢ ball 0 2) :=
      have h6 := (continuous_rayLength hk.contDiff).continuousOn
      continuousOn_const.mul (h6.mul (h6.sub
        ((h.isSolutionOn.contDiffOn_first.continuousOn.norm.pow 2).add
          (h.isSolutionOn.contDiffOn_second.continuousOn.norm.pow 2))).abs)
    have h0 (p : ℂ × ℂ) : 0 ≤ f p := mul_nonneg
      (hK₁.le.trans ((le_max_left _ _).trans hκ)) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    have hi : IntegrableOn (fun p => 1 / 2 * f ((1 / 2 : ℝ) • p)) (ball b 1 ×ˢ ball 0 2) := by
      refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact
        ((isCompact_closedBall b 1).prod (isCompact_closedBall 0 2)) (continuousOn_const.mul
          (hf.comp (continuous_const_smul _).continuousOn fun p hp => ?_)))
        (prod_mono ball_subset_closedBall ball_subset_closedBall)
      have h6 := closure_ball_subset_closedBall
        (closure_mono hb (closure_ball b one_ne_zero ▸ hp.1 : p.1 ∈ closure (ball b 1)))
      rw [mem_closedBall_zero_iff] at h6
      have h7 := mem_closedBall_zero_iff.1 hp.2
      have h8 := norm_nonneg b
      rw [mem_prod, mem_ball_zero_iff, mem_ball_zero_iff, Prod.smul_fst, Prod.smul_snd, norm_smul,
        norm_smul, Real.norm_of_nonneg hl.le]
      constructor <;> linarith
    calc
      _ = ∫ p in Q, 1 / 2 * f ((1 / 2 : ℝ) • p) := by
        refine integral_congr_ae (.of_forall fun p => ?_)
        have h5 : rayLength (zoomProfile 0 (1 / 2) k) p = _ := rayLength_zoomProfile (k := k) 0 p hl
        beta_reduce
        rw [h5, norm_zoomSection_sq 0 p hl, norm_zoomSection_sq 0 p hl, Prod.mk_zero_zero, zero_add,
          ← mul_add, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 2)⁻¹)]
        ring
      _ ≤ ∫ p in ball b 1 ×ˢ ball 0 2, 1 / 2 * f ((1 / 2 : ℝ) • p) :=
        setIntegral_mono_set hi (.of_forall fun p => mul_nonneg hl.le (h0 _)) hQb.eventuallyLE
      _ = 8 * ∫ p in ball ((1 / 2 : ℝ) • b) (1 / 2) ×ˢ ball 0 1, f p := by
        rw [integral_const_mul, setIntegral_comp_half]
        ring
      _ ≤ D₀ := by linarith
  · have h5 := hz p hp
    have h4 := h3 (p := (0, 0) + (1 / 2 : ℝ) • p) (by rw [(hq p).1]; linarith)
      (by rw [(hq p).2]; linarith) (by rw [(hq p).2]; linarith)
    rw [(hq p).2] at h4
    have h6 : raySnd (zoomProfile 0 (1 / 2) k) p = _ := raySnd_zoomProfile (k := k) 0 p hl.ne'
    rw [conj_zoomSection_mul 0 p hl, h6, ← smul_sub, norm_smul, norm_zoomSection_sq 0 p hl,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2)⁻¹)]
    constructor <;> linarith
  · obtain ⟨ξ, hξ, h4⟩ := h.exists_phase
    rcases le_or_gt L 0 with hL0 | hL0
    · exact ⟨0, contDiffOn_const, fun p hp => absurd (hz p hp).1 (by linarith [norm_nonneg p.1])⟩
    have hs {r : ℝ} : {p ∈ ball (0 : ℂ) (L / 2) ×ˢ ball (0 : ℂ) 2 | r < ‖p.2‖} ⊆
        {p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 | r < ‖p.2‖} := fun p hp =>
      ⟨⟨ball_subset_ball (by linarith) hp.1.1, hp.1.2⟩, hp.2⟩
    obtain ⟨ξ', hξ', h5⟩ := exists_phase_of_ne_zero (b := 0) (r := L / 2) (r₀ := 1 / 2) (r₁ := 1)
      (r₂ := 2) (by norm_num) (by norm_num) (by norm_num)
      (h.isSolutionOn.contDiffOn_first.mono fun p hp => (hs hp).1) (fun p hp hp1 hp0 => by
        rcases le_total ‖p.2‖ 1 with h6 | h6
        · have h7 := (h3 (p := p) (mem_ball_zero_iff.1 hp.1).le hp1.le h6).2
          rw [hp0] at h7
          norm_num at h7
          linarith
        · have h7 := (h.le_norm_sq p (hs (r := 0) ⟨hp, by linarith⟩).1 h6).2
          rw [hp0] at h7
          norm_num at h7
          linarith) (hξ.mono hs) fun p hp hp1 => h4 p (hs (r := 0) ⟨hp, by linarith⟩).1 hp1
    have hm (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2) (hp1 : 1 < ‖p.2‖) :
        (0, 0) + (1 / 2 : ℝ) • p ∈ ball (0 : ℂ) (L / 2) ×ˢ ball (0 : ℂ) 2 ∧
          1 / 2 < ‖((0, 0) + (1 / 2 : ℝ) • p).2‖ := by
      have h6 := hz p hp
      rw [mem_prod, mem_ball_zero_iff, mem_ball_zero_iff, (hq p).1, (hq p).2]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
    refine ⟨fun p => ξ' ((0, 0) + (1 / 2 : ℝ) • p), hξ'.comp (contDiff_const.add
      (contDiff_const_smul _)).contDiffOn fun p hp => hm p hp.1 hp.2, fun p hp hp1 => ?_⟩
    have h6 := h5 _ (hm p hp hp1).1 (hm p hp hp1).2
    have h7 : ((0, 0) + (1 / 2 : ℝ) • p).2 = 1 / 2 * p.2 := by simp
    have h8 : ‖zoomSection 0 (1 / 2) α p‖ = (√(1 / 2))⁻¹ * ‖α ((0, 0) + (1 / 2 : ℝ) • p)‖ := by
      rw [zoomSection, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    rw [(hq p).2, h7] at h6
    rw [h8, zoomSection]
    push_cast at h6 ⊢
    linear_combination 2 * (√(1 / 2) : ℂ)⁻¹ * h6

end SeibergWitten.FlatRay
