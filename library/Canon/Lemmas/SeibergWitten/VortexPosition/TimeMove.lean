/-
Trajectories with bounded mass, moved in time.
-/
import Canon.Lemmas.SeibergWitten.LargeField.TimeShift
import Canon.Lemmas.SeibergWitten.VortexPosition.Trajectory

/-!
# Translations of trajectories with bounded mass

The bounds of the energy and of the mass of the zeros do not depend on the time.

## Main result

* `SeibergWitten.VortexPosition.IsThickPath.comp_add_const`
-/

open Manifold MeasureTheory MonopoleFloer SeibergWitten.LargeField FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {E r : ℝ}
  {z : ℝ → MonopoleFloer.Field Y}

/-- Trajectories of bounded mass, moved in time. -/
theorem IsThickPath.comp_add_const (h : IsThickPath he u v b E r z) (a : ℝ) :
    IsThickPath he u v b E r fun t => z (t + a) where
  toIsPath := h.toIsPath.comp_add_const a
  exists_le := by
    obtain ⟨B, hB⟩ := h.exists_le
    exact ⟨B, fun t y => ⟨(hB (t + a) y).1, (gradientNorm_comp_add_const (fun t => (z t).1)
      (fun t => (z t).2) a t y).trans_le (hB (t + a) y).2⟩⟩
  energy_le s := by
    have h1 := intervalIntegral.integral_comp_add_right (a := s) (b := s + 1) (fun t =>
      ∫ y, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
        r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e) a
    have h2 := h.energy_le (s + a)
    rw [add_right_comm, ← h1] at h2
    refine le_of_eq_of_le ?_ h2
    congr 1
    funext t
    congr 1
    funext y
    rw [deriv_comp_add_const (fun s => (z s).2 y) a t]
    congr 4
    funext k
    exact deriv_comp_add_const (fun s => (z s).1 y k) a t
  mass_le s := by
    have h1 := intervalIntegral.integral_comp_add_right (a := s) (b := s + 1) (fun t =>
      ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e) a
    have h2 := h.mass_le (s + a)
    rwa [add_right_comm, ← h1] at h2

/-- Trajectories of bounded mass have larger bounds. -/
theorem IsThickPath.of_le (h : IsThickPath he u v b E r z) (hr : 0 ≤ r) {E' : ℝ} (hE : E ≤ E') :
    IsThickPath he u v b E' r z where
  toIsPath := h.toIsPath
  exists_le := h.exists_le
  energy_le s := (h.energy_le s).trans (mul_le_mul_of_nonneg_right hE hr)
  mass_le s := (h.mass_le s).trans hE

end SeibergWitten.VortexPosition
