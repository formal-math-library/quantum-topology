import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CappedSheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.StraightCap
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A straight cap is a capped sheet

A straight angle climbs at its levels and stays monotone, and in a wide chart only the points of
the box of the handle are outside the piece or on its edge.

## Main results

* `Canon.Sutured.IsStraightAngle.isHandleAngle`, `Canon.Sutured.IsStraightCap.isCappedSheet`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A straight angle is the angle of a capped sheet. -/
theorem IsStraightAngle.isHandleAngle {θ : ℝ → ℝ} (h : IsStraightAngle θ) : IsHandleAngle θ := by
  have hd : Differentiable ℝ θ := h.contDiff.differentiable (by simp)
  refine ⟨h.contDiff.contDiffOn, (monotone_of_deriv_nonneg hd fun t => ?_).monotoneOn _,
    fun t _ he => ?_⟩
  · rcases lt_or_ge t (-(1 / 2)) with ht | ht
    · have : θ =ᶠ[nhds t] fun _ => θ (-(1 / 2)) := by
        filter_upwards [Iio_mem_nhds ht] with s hs using h.eq_of_le s (le_of_lt hs)
      rw [this.deriv_eq, deriv_const]
    rcases lt_or_ge (1 / 2) t with ht' | ht'
    · have : θ =ᶠ[nhds t] fun _ => θ (1 / 2) := by
        filter_upwards [Ioi_mem_nhds ht'] with s hs using h.eq_of_ge s (le_of_lt hs)
      rw [this.deriv_eq, deriv_const]
    · refine le_on_closure (fun s hs => (h.deriv_pos s hs).le) continuousOn_const
        ((h.contDiff.continuous_deriv (by simp)).continuousOn) ?_
      rw [closure_Ioo (by norm_num)]
      exact ⟨ht, ht'⟩
  · have ht : t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
      refine ⟨not_le.1 fun hle => ?_, not_le.1 fun hle => ?_⟩
      · exact h.ne_one.1 (h.eq_of_le t hle ▸ he)
      · exact h.ne_one.2.2 (h.eq_of_ge t hle ▸ he)
    exact ⟨(abs_lt.2 ht).trans (by norm_num), h.deriv_pos t ht⟩

variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {φ : N → ℂ} {Q : Piece M} {ψ : M → ℂ}

/-- A straight cap is a capped sheet. -/
theorem IsStraightCap.isCappedSheet (h : IsStraightCap ι γ P φ Q ψ) :
    IsCappedSheet ι γ P φ Q ψ := by
  obtain ⟨e, τ, θ, C, -, hch, hconst, hdisj, hcover, -, hpar⟩ := h.exists_charts
  have hsub : handleBox ⊆ wideBox := prod_mono_left (ball_subset_ball (by norm_num))
  refine ⟨h.isFilling, h.isSheet, h.apply_image, e, τ, θ, fun x hx => ⟨(hch x hx).1,
    (hch x hx).2.1.isHandleAngle, fun p hp _ => ((hch x hx).2.2.2.2.2 p (hsub hp)).2.2.2.1⟩,
    hconst, fun x hx y hy hne => (hdisj x hx y hy hne).mono (image_mono hsub) (image_mono hsub),
    fun y hy => ?_, fun y hy => (hpar y hy).trans ⟨fun ⟨x, hx, p, hp, hpy⟩ => ?_,
      fun ⟨x, hx, hyx⟩ => ⟨x, hx, image_mono hsub hyx⟩⟩⟩
  · obtain ⟨x, hx, p, hp, rfl⟩ := hcover y hy
    exact ⟨x, hx, p, ⟨mem_ball_zero_iff.2 <| (not_le.1 fun hle =>
      hy.2 (((hch x hx).2.2.2.2.2 p hp).1.2 hle)).trans one_lt_two, hp.2⟩, rfl⟩
  · refine ⟨x, hx, p, ⟨mem_ball_zero_iff.2 ?_, hp.2⟩, hpy⟩
    have h1 := (((hch x hx).2.2.2.2.2 p hp).2.2.2.2 y
      (show 0 ≤ P.height y from hy.1.ge) hpy.symm).1
    rw [hy.1] at h1
    nlinarith [norm_nonneg p.1]

end Canon.Sutured

end
