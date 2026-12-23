/-
Bounds of solutions at a point, for fields that agree near it and for other times.
-/
import Canon.Lemmas.SeibergWitten.LargeField.TimeShift
import Canon.Lemmas.SeibergWitten.MovingPath.Basic

/-!
# Bounds at a point

The expected size of a solution at a point depends only on the field near this point. If the field
does not move, the bounds do not depend on the time.

## Main results

* `SeibergWitten.MovingPath.IsBoundedAt.congr`: fields that agree near the point.
* `SeibergWitten.MovingPath.IsBoundedAt.comp_add_const`: solutions moved in time.
-/

open EmbeddedContact Filter Manifold FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {κ r t : ℝ} {z : ℝ → MonopoleFloer.Field Y} {y : Y}

/-- The bounds at a point depend on the field near this point only. -/
theorem IsBoundedAt.congr {l l' : ℝ → Y → ℝ} {v v' : ℝ → Y → Fin 3 → ℝ}
    (h : IsBoundedAt he u l v κ r z t y) (hl : ∀ᶠ p in 𝓝 (t, y), l p.1 p.2 = l' p.1 p.2)
    (hv : ∀ᶠ p in 𝓝 (t, y), v p.1 p.2 = v' p.1 p.2) : IsBoundedAt he u l' v' κ r z t y := by
  have h1 : defect l z t y = defect l' z t y := by rw [defect, defect, hl.self_of_nhds]
  have h2 : ∀ᶠ p in 𝓝 (t, y), betaField he u v z p.1 p.2 = betaField he u v' z p.1 p.2 := by
    filter_upwards [hv] with p hp
    rw [betaField, betaField, hp]
  have h3 : gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y =
      gradientNorm he u (fun t => (z t).1) (betaField he u v' z) t y := by
    simp only [gradientNorm, covariantPath_congr h2]
  refine ⟨⟨h.smooth, ?_, h.deriv_spinor⟩, h1 ▸ h.defect_nonneg, ?_, h1 ▸ h.gradientNorm_sq_le,
    h3 ▸ h.gradientNorm_sq_betaField_le, ?_⟩
  · filter_upwards [h.deriv_form, hl, hv] with p hp h4 h5
    rwa [← h4, ← h5]
  · have := h.norm_sq_betaField_le
    rwa [h1, h2.self_of_nhds] at this
  · have := h.excess_le
    rwa [excess, h1] at this

/-- **Solutions moved in time**, if the field does not move. -/
theorem IsBoundedAt.comp_add_const {l : Y → ℝ} {v : Y → Fin 3 → ℝ} {a : ℝ}
    (h : IsBoundedAt he u (fun _ => l) (fun _ => v) κ r z (t + a) y) :
    IsBoundedAt he u (fun _ => l) (fun _ => v) κ r (fun t => z (t + a)) t y := by
  have h1 : Tendsto (fun p : ℝ × Y => (p.1 + a, p.2)) (𝓝 (t, y)) (𝓝 (t + a, y)) :=
    Continuous.tendsto (by fun_prop) _
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y => (p.1 + a, p.2) :=
    (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
  have h3 : antiSelfDual he u (fun t => (z (t + a)).1) t y =
      antiSelfDual he u (fun t => (z t).1) (t + a) y :=
    funext fun k => congrArg (· - _) (deriv_comp_add_const (fun s => (z s).1 y k) a t)
  refine ⟨⟨⟨h.smooth.1.comp h2, h.smooth.2.comp h2⟩, ?_, ?_⟩, h.defect_nonneg,
    h.norm_sq_betaField_le, ?_, ?_, ?_⟩
  · filter_upwards [h1.eventually h.deriv_form] with p hp k
    exact (deriv_comp_add_const (fun s => (z s).1 p.2 k) a p.1).trans (hp k)
  · filter_upwards [h1.eventually h.deriv_spinor] with p hp
    exact (deriv_comp_add_const (fun s => (z s).2 p.2) a p.1).trans hp
  · rw [gradientNorm_comp_add_const (fun t => (z t).1) fun t => (z t).2]
    exact h.gradientNorm_sq_le
  · refine le_of_eq_of_le (congrArg (· ^ 2) ?_) h.gradientNorm_sq_betaField_le
    exact gradientNorm_comp_add_const (fun t => (z t).1) (betaField he u (fun _ => v) z) a t y
  · refine le_of_eq_of_le ?_ h.excess_le
    simp only [excess, smoothNorm, h3]
    rfl

end SeibergWitten.MovingPath
