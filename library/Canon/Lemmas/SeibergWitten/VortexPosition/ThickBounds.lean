/-
Bounds for solutions of the Seiberg-Witten equations on a cylinder whose zeros have bounded mass.
-/
import Canon.Lemmas.SeibergWitten.LargeField.GradientBounds
import Canon.Lemmas.SeibergWitten.LargeField.ThickSolutions
import Canon.Lemmas.SeibergWitten.VortexPosition.Trajectory

/-!
# Bounds for trajectories with bounded mass

The length of the spinor, the curvature along the slices and the derivative of the spinor are
bounded, with one constant for all trajectories and all large perturbations.

## Main result

* `SeibergWitten.VortexPosition.exists_isThickPath_bounds`: the three bounds.
-/

open Manifold Set SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb in
/-- **The bounds of solutions** whose energy and mass are bounded on all intervals. -/
theorem exists_isThickPath_bounds (E : ℝ) : ∃ κ, 0 < κ ∧ ∀ r, κ ≤ r → ∀ z,
    IsThickPath he u v b E r z → ∀ t y, ‖(z t).2 y‖ ^ 2 ≤ 1 + κ / r ∧
      (∀ k, |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ κ * r) ∧
      gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 / r ≤
        κ * (1 - ‖alphaPath he u v z t y‖ ^ 2 + κ / r) := by
  obtain ⟨κ₁, hκ₁, h₁⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨κ₂, hκ₂, h₂⟩ :=
    exists_abs_starCurvature_path_le_of_energy (he := he) hdir hn hv hv1 hb |E|
  obtain ⟨κ₃, hκ₃, h₃⟩ := exists_gradientNorm_sq_spinor_le (W := ℝ) (M := {0}) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (isSmoothFunctionFamily_const hv) (fun _ => hv1)
    (isSmoothFunctionFamily_const hb) hκ₂.le
  refine ⟨κ₁ + κ₂ + κ₃ + 1, by positivity, fun r hr z hz t y => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨B, hB⟩ := hz.exists_le
  have h4 := h₂ r (by linarith) z B hz.toIsPath (fun t y => (hB t y).1) fun s =>
    (integral_sum_deriv_sq_le he hr0.le hz.smooth (hz.energy_le s)).trans (by
      rw [sq]
      exact mul_le_mul (le_abs_self E) (le_mul_of_one_le_left hr0.le hr1) hr0.le (abs_nonneg E))
  have h5 := h₁ r hr0 z B hz.toIsPath (fun t y => (hB t y).1) t y
  have h6 := h₃ 0 rfl r (by linarith) z B hz.toIsPath (fun t y => (hB t y).1)
    (fun t y => (hB t y).2) h4 t y
  have h7 : ‖alphaPath he u v z t y‖ ^ 2 ≤ ‖(z t).2 y‖ ^ 2 := by
    rw [norm_sq_spinor_eq hn hv1 t y]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨h5.trans (by gcongr; linarith), fun k => (h4 t y k).trans (by gcongr; linarith),
    h6.trans (sub_nonneg.1 ?_)⟩
  set a := ‖alphaPath he u v z t y‖ ^ 2
  have h8 : κ₁ / r ≤ (κ₁ + κ₂ + κ₃ + 1 + κ₃) / r := by gcongr; linarith
  have h9 := mul_nonneg (show 0 ≤ κ₁ + κ₂ + κ₃ + 1 - κ₃ by linarith)
    (show 0 ≤ 1 - a + (κ₁ + κ₂ + κ₃ + 1 + κ₃) / r by linarith)
  exact h9.trans_eq (by ring)

end SeibergWitten.VortexPosition
