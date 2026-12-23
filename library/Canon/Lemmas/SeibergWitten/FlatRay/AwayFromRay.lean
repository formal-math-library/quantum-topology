/-
Bounds for solutions near a flat ray, away from the ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.Flux
import Canon.Lemmas.SeibergWitten.FlatRay.RayVacuum
import Canon.Lemmas.SeibergWitten.MovingField.AwayFromZeros

/-!
# Solutions near a flat ray, away from the ray

The zeros of a solution near a flat ray are near the ray. Away from the ray the solution is near
multiples of the vacuum, so its derivatives and its curvature are bounded. Its phase winds round the
ray, and so the flux through the fibres is bounded too.

## Main results

* `SeibergWitten.FlatRay.exists_le_of_isRaySolution`: the bounds away from the ray.
* `SeibergWitten.FlatRay.exists_abs_integral_curvature_le`: the flux.
-/

open Complex MeasureTheory Metric SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

/-- The bounds at a point, if the spinor is near multiples of the vacuum in a ball. -/
theorem exists_le_of_norm_sub_le : ∃ B : ℝ, 0 < B ∧ ∀ {L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, B ≤ κ → IsFlatProfile (1 / 100) L k →
      ‖p.1‖ + 1 / 8 ≤ L → 5 / 8 ≤ ‖p.2‖ → ‖p.2‖ ≤ 15 / 8 →
      IsSolutionOn κ (rayFst k) (raySnd k) (ball p (1 / 8)) A α β →
      (∀ q ∈ ball p (1 / 8), ∑ i, antiSelfDual A q i ^ 2 ≤ (8 * κ) ^ 2 ∧
        ‖conj (α q) * β q - raySnd k q‖ ≤ ‖q.2‖ / 16) →
        κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| ≤ B ∧
          gradientSq A α p + gradientSq A β p ≤ B ∧
            ∀ i j, |MovingField.curvature A i j p| ≤ B := by
  obtain ⟨D₁, h1⟩ := exists_isVacuumOn_ray one_half_pos
  obtain ⟨K, hK, h2⟩ := exists_le_of_half_le (max D₁ 8) (r := 1 / 16) (by norm_num)
  refine ⟨K, hK, fun {L κ k α β A p} hκ hk hp1 hp2 hp3 hS h => ?_⟩
  obtain ⟨s, t, h3, h4⟩ := h1 hk
  have hκ0 : 0 < κ := hK.trans_le hκ
  have hb : ball p (1 / 8) ⊆ {q ∈ ball 0 L ×ˢ ball 0 2 | 1 / 2 < ‖q.2‖} := fun q hq => by
    have k1 : ‖q - p‖ < 1 / 8 := mem_ball_iff_norm.1 hq
    have k2 := (norm_fst_le (q - p)).trans_lt k1
    have k3 := (norm_snd_le (q - p)).trans_lt k1
    have k4 := norm_sub_norm_le q.1 p.1
    have k5 := abs_le.1 (abs_norm_sub_norm_le q.2 p.2)
    rw [Prod.fst_sub] at k2
    rw [Prod.snd_sub] at k3
    exact ⟨⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩,
      show 1 / 2 < ‖q.2‖ by linarith⟩
  have h4 (q : ℂ × ℂ) (hq : q ∈ ball p (1 / 8)) := h4 q (hb hq).1 (hb hq).2
  have hV : IsVacuumOn (max D₁ 8) (ball p (1 / 8)) s t := ⟨isOpen_ball, h3.contDiffOn_fst.mono hb,
    h3.contDiffOn_snd.mono hb, fun q hq => (h3.one_le q (hb hq)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), fun q hq n hn =>
        ⟨((h3.norm_iteratedFDeriv_le q (hb hq) n hn).1).trans (le_max_left _ _),
          ((h3.norm_iteratedFDeriv_le q (hb hq) n hn).2).trans (le_max_left _ _)⟩⟩
  have hS' : IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p)
      (ball p (1 / 8)) A α β :=
    ⟨hS.contDiffOn_form, hS.contDiffOn_first, hS.contDiffOn_second, hS.dbarAlong_fst,
      hS.dbarAlong_snd, fun q hq => (hS.curvature_eq q hq).trans (by rw [(h4 q hq).2]),
      fun q hq => (hS.trace_eq q hq).trans (by rw [(h4 q hq).1])⟩
  have hb' : closedBall p (1 / 16) ⊆ ball p (1 / 8) := closedBall_subset_ball (by norm_num)
  have h5 := h2 κ hκ hV hS' (fun q hq => (h q hq).1.trans (by
    gcongr
    exact le_max_right _ _)) hb' fun q hq => by
      have hq' := hb' hq
      have := hk.le_norm_firstPart_sq (mem_ball_zero_iff.1 (hb hq').1.1) (hb hq').2.le (h q hq').2
        (h4 q hq').1 (h4 q hq').2
      linarith
  have hp := h4 p (mem_ball_self (by norm_num))
  rw [defect, norm_sq_add_norm_sq_eq_rayLength hp.1 hp.2] at h5
  exact ⟨h5.1, h5.2.2⟩

/-- **Bounds away from the ray** for solutions whose zeros are near it. -/
theorem exists_le_of_isRaySolution : ∃ B : ℝ, 0 < B ∧ ∀ {D L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, B ≤ κ → IsFlatProfile (1 / 100) L k →
      IsRaySolution D L κ k A α β → ‖p.1‖ ≤ L - 1 → 9 / 8 ≤ ‖p.2‖ → ‖p.2‖ ≤ 15 / 8 →
        κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| ≤ B ∧
          gradientSq A α p + gradientSq A β p ≤ B ∧
            ∀ i j, |MovingField.curvature A i j p| ≤ B := by
  obtain ⟨B, hB, H⟩ := exists_le_of_norm_sub_le
  refine ⟨B, hB, fun {D L κ k α β A p} hκ hk h hp1 hp2 hp3 => ?_⟩
  have hb (q : ℂ × ℂ) (hq : q ∈ ball p (1 / 8)) :
      q ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 ∧ 1 ≤ ‖q.2‖ := by
    have k1 : ‖q - p‖ < 1 / 8 := mem_ball_iff_norm.1 hq
    have k2 := (norm_fst_le (q - p)).trans_lt k1
    have k3 := (norm_snd_le (q - p)).trans_lt k1
    have k4 := norm_sub_norm_le q.1 p.1
    have k5 := abs_le.1 (abs_norm_sub_norm_le q.2 p.2)
    rw [Prod.fst_sub] at k2
    rw [Prod.snd_sub] at k3
    exact ⟨⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩, by linarith⟩
  exact H hκ hk (by linarith) (by linarith) hp3 (h.isSolutionOn.subset fun q hq => (hb q hq).1)
    fun q hq => ⟨h.sum_sq_le q (hb q hq).1, (h.le_norm_sq q (hb q hq).1 (hb q hq).2).1⟩

/-- **The flux through the fibres** is bounded. -/
theorem exists_abs_integral_curvature_le {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hs : tsupport ρ ⊆ closedBall 0 (7 / 4)) (h1 : ∀ z ∈ ball (0 : ℂ) (5 / 4), ρ z = 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {D L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}, B ≤ κ → IsFlatProfile (1 / 100) L k →
        IsRaySolution D L κ k A α β → ‖b‖ ≤ L - 1 →
          |∫ z, ρ z * MovingField.curvature A 2 3 (b, z)| ≤ B := by
  obtain ⟨B, hB, h2⟩ := exists_le_of_isRaySolution
  obtain ⟨C, h3⟩ := exists_abs_integral_curvature_le_of_phase hρ hs h1 (8 * B)
  refine ⟨max B C, lt_max_of_lt_left hB, fun {D L κ k α β A b} hκ hk h hb => ?_⟩
  obtain ⟨ξ, hξ, hα⟩ := h.exists_phase
  have hbL : b ∈ ball (0 : ℂ) L := mem_ball_zero_iff.2 (by linarith)
  refine (h3 (by norm_num) h.isSolutionOn.contDiffOn_form h.isSolutionOn.contDiffOn_first hξ hα hbL
    fun z hz hz' => ?_).trans (le_max_right _ _)
  have h4 := (h.le_norm_sq (b, z) ⟨hbL, mem_ball_zero_iff.2 (by linarith)⟩
    (show 1 ≤ ‖z‖ by linarith)).2
  have h5 := (h2 (p := (b, z)) ((le_max_left _ _).trans hκ) hk h hb hz hz').2.1
  have h6 : 0 ≤ gradientSq A β (b, z) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h7 : 1 / 8 ≤ ‖α (b, z)‖ ^ 2 := le_trans (by linarith [show (b, z).2 = z from rfl]) h4
  refine ⟨fun h0 => ?_, by nlinarith⟩
  rw [h0, norm_zero] at h7
  norm_num at h7

end SeibergWitten.FlatRay
