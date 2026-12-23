/-
Solutions of the Seiberg-Witten equations on a cylinder whose zeros have bounded mass.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Parts

/-!
# Trajectories with bounded mass

Solutions on the product of the line with a three-manifold that connect two solutions on the
three-manifold have bounded energy. If their zeros are near a holomorphic curve, the mass of the
zeros over each interval of length one is bounded, too.

## Main definition

* `SeibergWitten.VortexPosition.IsThickPath`: these solutions.
-/

open Manifold MeasureTheory MonopoleFloer SeibergWitten.LargeField
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The path `z` is a solution with the perturbation `r v - b`. Over each interval of length one the
energy is at most `E r`, and the mass of the zeros at most `E`. -/
structure IsThickPath (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v b : Y → Fin 3 → ℝ) (E r : ℝ)
    (z : ℝ → MonopoleFloer.Field Y) : Prop extends IsPath he u v b r z where
  exists_le : ∃ B, ∀ t y, ‖(z t).2 y‖ ≤ B ∧
    gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤ B
  energy_le (s : ℝ) : ∫ t in s..(s + 1), ∫ y, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
    r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e ≤ E * r
  mass_le (s : ℝ) : ∫ t in s..(s + 1), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2)
    ∂frameVolume e ≤ E

end SeibergWitten.VortexPosition
