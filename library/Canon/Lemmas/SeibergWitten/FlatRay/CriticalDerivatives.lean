/-
The derivatives of solutions near a flat ray at the critical scale.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.Field
import Canon.Lemmas.SeibergWitten.MovingField.GradientNearZeros

/-!
# Derivatives at the critical scale

At the scale on which a solution sees the zero of its field, its derivatives are bounded also near
the ray.

## Main result

* `SeibergWitten.FlatRay.exists_gradientSq_le`
-/

open Metric SeibergWitten.MovingField

namespace SeibergWitten.FlatRay

/-- **Derivatives at the critical scale** are bounded. -/
theorem exists_gradientSq_le (M : ℝ) : ∃ B : ℝ, ∀ {D L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, 1 ≤ κ → κ ≤ M → IsFlatProfile (1 / 100) L k →
      IsRaySolution D L κ k A α β → ‖p.1‖ ≤ L - 1 → ‖p.2‖ ≤ 1 →
        gradientSq A α p + gradientSq A β p ≤ B := by
  obtain ⟨K, hK, h1⟩ := exists_gradientSq_le_mul 10 one_half_pos
  refine ⟨K * M, fun {D L κ k α β A p} hκ hM hk h hp1 hp2 => ?_⟩
  refine (h1 κ hκ (isOpen_ball.prod isOpen_ball) (contDiff_rayFst hk.contDiff).contDiffOn
    (contDiff_raySnd hk.contDiff).contDiffOn h.isSolutionOn (fun q hq => ⟨(h.sum_sq_le q hq).trans
      (by gcongr; norm_num), fun n hn => hk.norm_iteratedFDeriv_le (by simpa using hq.1)
        (by simpa using hq.2) (by lia)⟩) fun q hq => ?_).trans (by gcongr)
  rw [← closedBall_prod_same] at hq
  have h2 := norm_le_norm_add_norm_sub' q.1 p.1
  have h3 := norm_le_norm_add_norm_sub' q.2 p.2
  have h4 := mem_closedBall_iff_norm.1 hq.1
  have h5 := mem_closedBall_iff_norm.1 hq.2
  exact ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩

end SeibergWitten.FlatRay
