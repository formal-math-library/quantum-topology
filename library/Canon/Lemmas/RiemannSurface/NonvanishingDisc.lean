/-
Holomorphic functions on the disc whose boundary values avoid a ray have no zeros.
-/
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Functions on the disc without zeros

A function on the closed unit disc, holomorphic inside and not zero everywhere, that takes no value
of an open ray `ℝ_{>0} e` on the unit circle has no zero in the open disc: otherwise the image of
the open disc would be an open set with a furthest point on the closed ray.
-/

open Metric Set Topology

namespace RiemannSurface

/-- A function on the closed unit disc, holomorphic inside and not zero everywhere, whose values on
the unit circle avoid an open ray from the origin has no zero in the open disc. -/
theorem ne_zero_of_boundary {D : ℂ → ℂ} (hc : ContinuousOn D (closedBall 0 1))
    (hd : DifferentiableOn ℂ D (ball 0 1)) {e : ℂ} (he : e ≠ 0)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ∀ r : ℝ, 0 < r → D z ≠ r * e)
    (hne : ∃ z ∈ closedBall (0 : ℂ) 1, D z ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) : D z ≠ 0 := by
  intro h0
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz
  rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | ho
  · obtain ⟨x, hx, hx0⟩ := hne
    have hD : EqOn D (fun _ => 0) (ball 0 1) := fun y hy => by rw [hw y hy, ← hw z hzb, h0]
    exact hx0 (hD.of_subset_closure hc continuousOn_const ball_subset_closedBall
      (closure_ball (0 : ℂ) one_ne_zero).ge hx)
  · have hi : Topology.IsClosedEmbedding fun r : ℝ => (r : ℂ) * e :=
      (Homeomorph.mulRight₀ e he).isClosedEmbedding.comp Complex.isometry_ofReal.isClosedEmbedding
    have hS : IsCompact ((fun r : ℝ => (r : ℂ) * e) ⁻¹' (D '' closedBall 0 1) ∩ Ici 0) :=
      (hi.isCompact_preimage ((isCompact_closedBall _ _).image_of_continuousOn hc)).inter_right
        isClosed_Ici
    obtain ⟨r, ⟨⟨x, hx, hxr⟩, hr⟩, hmax⟩ := hS.exists_isGreatest
      ⟨0, ⟨z, ball_subset_closedBall hzb, by simpa using h0⟩, self_mem_Ici⟩
    have hin : (r : ℂ) * e ∈ D '' ball 0 1 := by
      rcases (mem_Ici.1 hr).eq_or_lt with rfl | hr
      · exact ⟨z, hzb, by simpa using h0⟩
      · refine ⟨x, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).lt_of_ne fun h => ?_), hxr⟩
        exact hb x h r hr hxr
    have hev : ∀ᶠ t : ℝ in 𝓝[>] r, (t : ℂ) * e ∈ D '' ball 0 1 :=
      nhdsWithin_le_nhds (((ho _ subset_rfl isOpen_ball).preimage hi.continuous).mem_nhds hin)
    obtain ⟨t, ht, hrt⟩ := (hev.and self_mem_nhdsWithin).exists
    exact (mem_Ioi.1 hrt).not_ge (hmax ⟨image_mono ball_subset_closedBall ht, hr.trans hrt.le⟩)

end RiemannSurface
