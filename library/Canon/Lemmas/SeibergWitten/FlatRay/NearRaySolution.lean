/-
Solutions of the Seiberg-Witten equations whose zeros tend to a flat ray, at a smaller scale.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.NearRay
import Canon.Lemmas.SeibergWitten.FlatRay.Phase
import Canon.Lemmas.SeibergWitten.FlatRay.RayVacuum
import Canon.Lemmas.SeibergWitten.FlatRay.Zoom
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Solutions near a flat ray at a smaller scale

If the zeros of a solution are very near a flat ray then it is a solution near a ray at a smaller
scale, provided that its curvature and its energy are bounded.

## Main results

* `SeibergWitten.FlatRay.IsNearRay.le_norm_sq`: the first part of the spinor off the ray.
* `SeibergWitten.FlatRay.IsNearRay.isRaySolution_zoom`: **the solution at a smaller scale**.
-/

open Complex MeasureTheory Metric Set SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff Pointwise

noncomputable section

namespace SeibergWitten.FlatRay

variable {D D' η L L' κ l : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}

/-- **The first part of the spinor** is not small off the ray. -/
theorem IsNearRay.le_norm_sq (h : IsNearRay D η L κ k A α β) (hk : IsFlatProfile (1 / 100) L k)
    {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2) (hη : η ≤ ‖p.2‖) (h4 : 1 / 4 ≤ ‖p.2‖) :
    ‖p.2‖ / 8 ≤ ‖α p‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := h.norm_sub_le p hp hη
  have h3 := (hk.norm_raySnd_bounds (mem_ball_zero_iff.1 hp.1)).1
  have h5 := abs_le.1 (hk.abs_rayFst_le (mem_ball_zero_iff.1 hp.1))
  have h6 := norm_sub_norm_le (raySnd k p) (conj (α p) * β p)
  rw [norm_sub_rev, norm_mul, norm_conj] at h6
  have h7 := abs_le.1 h1
  have h8 : 2 / 5 * ‖p.2‖ ≤ ‖α p‖ * ‖β p‖ := by linarith
  have h9 := pow_le_pow_left₀ (by positivity) h8 2
  by_contra h10
  rw [not_le] at h10
  have h11 : ‖β p‖ ^ 2 ≤ ‖p.2‖ / 4 := by linarith
  have h12 := mul_le_mul h10.le h11 (by positivity) (by positivity)
  nlinarith

/-- Integrals in coordinates of another scale. -/
theorem setIntegral_comp_smul (f : ℂ × ℂ → ℝ) (Q : Set (ℂ × ℂ)) (hl : 0 < l) :
    ∫ p in Q, f (l • p) = (l ^ 4)⁻¹ * ∫ p in l • Q, f p := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [Measure.setIntegral_comp_smul_of_pos _ _ _ hl, Module.finrank_prod, finrank_real_complex,
    smul_eq_mul]

/-- **Solutions whose zeros are near a ray, at a smaller scale.** -/
theorem IsNearRay.isRaySolution_zoom (h : IsNearRay D η L κ k A α β)
    (hk : IsFlatProfile (1 / 100) L k) (hl : 1 / 4 ≤ l) (hl' : l ≤ 1) (hη : η ≤ l)
    (hL : l * L' ≤ L) (hF : ∀ p ∈ ball (0 : ℂ) (l * L') ×ˢ ball (0 : ℂ) (2 * l),
      ∑ i, antiSelfDual A p i ^ 2 ≤ (2 * κ) ^ 2)
    (hE : ∀ b, ball b l ⊆ ball 0 (l * L') → ∀ Q, IsCompact Q → Q ⊆ ball b l ×ˢ ball 0 (2 * l) →
      ∫ p in Q, κ * (rayLength k p * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|) ≤ l ^ 3 * D') :
    IsRaySolution D' L' (l ^ 3 * κ) (zoomProfile 0 l k) (zoomForm 0 l A) (zoomSection 0 l α)
      (zoomSection 0 l β) := by
  have hl0 : 0 < l := by linarith
  have hq (p : ℂ × ℂ) : ‖(((0 : ℂ), (0 : ℂ)) + l • p).1‖ = l * ‖p.1‖ ∧
      ‖(((0 : ℂ), (0 : ℂ)) + l • p).2‖ = l * ‖p.2‖ := by
    simp [abs_of_pos hl0]
  have hz {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ) L' ×ˢ ball (0 : ℂ) 2) :
      ((0 : ℂ), (0 : ℂ)) + l • p ∈ ball (0 : ℂ) (l * L') ×ˢ ball (0 : ℂ) (2 * l) := by
    rw [mem_prod, mem_ball_zero_iff, mem_ball_zero_iff, (hq p).1, (hq p).2, mul_comm 2]
    exact ⟨mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hp.1) hl0,
      mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hp.2) hl0⟩
  have hU : ball (0 : ℂ) (l * L') ×ˢ ball (0 : ℂ) (2 * l) ⊆ ball 0 L ×ˢ ball 0 2 :=
    prod_mono (ball_subset_ball hL) (ball_subset_ball (by linarith))
  refine ⟨(isSolutionOn_zoom h.isSolutionOn hl0 0).mono fun p hp => hU (hz hp), fun p hp => ?_,
    fun b hb Q hQ hQb => ?_, fun p hp hp1 => ?_, ?_⟩
  · have h1 := hF _ (hz hp)
    have h2 : 1 ≤ 16 * l ^ 2 := by nlinarith
    simp only [antiSelfDual_zoomForm, mul_pow, ← Finset.mul_sum] at h1 ⊢
    calc _ ≤ (l ^ 2) ^ 2 * (2 ^ 2 * κ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (16 * l ^ 2) * ((l ^ 2) ^ 2 * (2 ^ 2 * κ ^ 2)) := le_mul_of_one_le_left (by positivity) h2
      _ = _ := by ring
  · have h1 : l • (ball b 1 ×ˢ ball (0 : ℂ) 2) = ball (l • b) l ×ˢ ball 0 (2 * l) := by
      rw [smul_set_prod, _root_.smul_ball hl0.ne', _root_.smul_ball hl0.ne', smul_zero,
        Real.norm_of_nonneg hl0.le, mul_one, mul_comm l]
    have h2 := hE (l • b) (by
      have h3 : l • ball b 1 ⊆ l • ball 0 L' := smul_set_mono hb
      rwa [_root_.smul_ball hl0.ne', _root_.smul_ball hl0.ne', smul_zero,
        Real.norm_of_nonneg hl0.le, mul_one] at h3) (l • Q) (hQ.smul l)
        ((smul_set_mono hQb).trans_eq h1)
    have h3 := setIntegral_comp_smul (fun p => κ * (rayLength k p * |rayLength k p -
      (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|)) Q hl0
    have h4 : l * ((l ^ 4)⁻¹ * (l ^ 3 * D')) = D' := by field_simp
    rw [← h4]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
      (by positivity)) hl0.le)
    rw [← h3, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    have h5 : rayLength (zoomProfile 0 l k) p = _ := rayLength_zoomProfile (k := k) 0 p hl0
    beta_reduce
    rw [h5, norm_zoomSection_sq 0 p hl0, norm_zoomSection_sq 0 p hl0, Prod.mk_zero_zero, zero_add,
      ← mul_add, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hl0)]
    field_simp
  · have h1 := hU (hz hp)
    have h2 : l ≤ ‖(((0 : ℂ), (0 : ℂ)) + l • p).2‖ := by
      rw [(hq p).2]
      exact le_mul_of_one_le_right hl0.le hp1
    have h3 := (h.norm_sub_le _ h1 (hη.trans h2)).2
    have h4 := h.le_norm_sq hk h1 (hη.trans h2) (hl.trans h2)
    have h6 : raySnd (zoomProfile 0 l k) p = _ := raySnd_zoomProfile (k := k) 0 p hl0.ne'
    rw [(hq p).2] at h3 h4
    rw [conj_zoomSection_mul 0 p hl0, h6, ← smul_sub, norm_smul, norm_zoomSection_sq 0 p hl0,
      norm_inv, Real.norm_of_nonneg hl0.le, inv_mul_le_iff₀ hl0, ← div_eq_inv_mul, le_div_iff₀ hl0]
    constructor <;> linarith
  · obtain ⟨ξ, hξ, h1⟩ := h.exists_phase
    obtain ⟨ξ', hξ', h2⟩ := exists_phase_of_ne_zero hl0.le hl' one_lt_two
      (h.isSolutionOn.contDiffOn_first.mono fun p hp => hp.1) (fun p hp hp1 hp0 => by
        have h3 := h.le_norm_sq hk hp (hη.trans hp1.le) (hl.trans hp1.le)
        rw [hp0, norm_zero] at h3
        linarith) hξ h1
    have h3 (p : ℂ × ℂ) (hp : 1 < ‖p.2‖) : l < ‖(((0 : ℂ), (0 : ℂ)) + l • p).2‖ := by
      rw [(hq p).2]
      exact lt_mul_of_one_lt_right hl0 hp
    refine ⟨fun p => ξ' ((0, 0) + l • p), hξ'.comp (contDiff_const.add
      (contDiff_const_smul _)).contDiffOn fun p hp => ⟨hU (hz hp.1), h3 p hp.2⟩,
      fun p hp hp1 => ?_⟩
    have h4 := h2 _ (hU (hz hp)) (h3 p hp1)
    have h5 : (((0 : ℂ), (0 : ℂ)) + l • p).2 = l * p.2 := by simp
    have h6 : α ((0, 0) + l • p) * ‖p.2‖ =
        ‖α ((0, 0) + l • p)‖ * p.2 * exp (I * ξ' ((0, 0) + l • p)) := by
      rw [(hq p).2, h5] at h4
      push_cast at h4
      exact mul_left_cancel₀ (ofReal_ne_zero.2 hl0.ne') (by linear_combination h4)
    rw [zoomSection, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    push_cast
    linear_combination (√l : ℂ)⁻¹ * h6

end SeibergWitten.FlatRay
