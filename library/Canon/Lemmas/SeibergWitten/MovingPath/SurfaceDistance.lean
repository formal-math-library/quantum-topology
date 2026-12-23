/-
The distance from a holomorphic surface in coordinates along it.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.PhaseOfLength
import Canon.Lemmas.SeibergWitten.VortexPosition.EmbeddedDistance

/-!
# Distances from a surface

In coordinates in which a holomorphic surface is `ℂ × {0}` the second component of a point is at
most a multiple of its distance from the surface. Points near the centre lie in the coordinates. The
constants do not depend on the coordinates.

## Main results

* `SeibergWitten.MovingPath.exists_mem_image_of_dist_lt`: near points lie in the coordinates.
* `SeibergWitten.MovingPath.exists_norm_snd_le_mul_dist`: the distance from the surface.
-/

open Metric SeibergWitten.VortexPosition Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {N : ℕ}
  {κ : Y → EuclideanSpace ℝ (Fin N)} (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ)
  (hi : Function.Injective κ)
  (hd : ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))

include hκ hi hd

/-- **Near points lie in the coordinates**, and they are near there. -/
theorem exists_mem_image_of_dist_lt (K : ℝ) : ∃ C, 0 < C ∧ ∀ v V Φ J, IsOpen V →
    IsFieldChart he v K V Φ J → ∀ p s q, s ≤ 1 → closedBall p s ⊆ V →
      C * dist ((Φ p).1, κ (Φ p).2) (q.1, κ q.2) < s → q ∈ Φ '' closedBall p s := by
  obtain ⟨C, hC, h1⟩ := exists_isWithin_of_dist_le he hκ hi hd
  obtain ⟨c, hc, h2⟩ := exists_mem_closedBall_of_isWithin he K
  refine ⟨C + C / c, by positivity, fun v V Φ J hV hΦ p s q hs hp hq => ?_⟩
  have hd0 : 0 ≤ dist ((Φ p).1, κ (Φ p).2) (q.1, κ q.2) := dist_nonneg
  rw [add_mul] at hq
  refine h2 v V Φ J hV hΦ p s _ hs hp ?_ q (h1 _ _ ?_)
  · have h3 : C / c * dist ((Φ p).1, κ (Φ p).2) (q.1, κ q.2) < s := by
      linarith [mul_nonneg hC.le hd0]
    rwa [div_mul_eq_mul_div, div_lt_iff₀' hc] at h3
  · rw [← one_div, le_div_iff₀' hC]
    linarith [mul_nonneg (div_nonneg hC.le hc.le) hd0]

/-- **The distance from the surface** in coordinates along it. -/
theorem exists_norm_snd_le_mul_dist (K : ℝ) : ∃ C, 0 < C ∧ ∀ v Z Ψ J, IsAxisChart he v K Z Ψ J →
    ∀ p ∈ ball (0 : ℂ × ℂ) 1, ∀ q ∈ Z, ‖p.2‖ ≤ C * dist ((Ψ p).1, κ (Ψ p).2) (q.1, κ q.2) := by
  obtain ⟨C, hC, h⟩ := exists_mem_image_of_dist_lt he hκ hi hd K
  refine ⟨C, hC, fun v Z Ψ J hΨ p hp q hq => le_of_forall_gt_imp_ge_of_dense fun s hs => ?_⟩
  rw [mem_ball_zero_iff] at hp
  obtain hs1 | hs1 := le_total 1 s
  · exact (norm_snd_le p).trans (hp.le.trans hs1)
  · have hs2 : closedBall p s ⊆ ball 0 2 :=
      closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
    obtain ⟨x, hx, rfl⟩ := h v _ Ψ J isOpen_ball hΨ.toIsFieldChart p s q hs1 hs2 hs
    have h1 := (hΨ.mem_iff x (hs2 hx)).1 hq
    have h2 := (norm_snd_le (x - p)).trans (mem_closedBall_iff_norm.1 hx)
    rwa [Prod.snd_sub, h1, zero_sub, norm_neg] at h2

end SeibergWitten.MovingPath
