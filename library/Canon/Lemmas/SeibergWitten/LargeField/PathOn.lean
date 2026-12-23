/-
Solutions of the Seiberg-Witten equations with bounded energy over an open set.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Parts
import Canon.Manifold.FrameVolume

/-!
# Solutions over an open set

A path of pairs on a three-manifold solves the equations with the perturbation `r v - b` over an
open set, where the spinor is bounded and the derivative in the time has an energy of the order `r`.
Nothing is asked of the path over the rest of the manifold.

## Main definitions

* `SeibergWitten.LargeField.IsPathOn he u v b r D S U z`: these paths.
* `SeibergWitten.LargeField.mass he u v r z S K`: the size of the set where the spinor is small.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (v : Y → Fin 3 → ℝ)

/-- Over the open set `U`, and for the times between `-S` and `S`, the smooth path `z` solves the
equations with the perturbation `r v - b`, the spinor is at most `2`, and the energy is at most
`D r`. -/
structure IsPathOn (b : Y → Fin 3 → ℝ) (r D S : ℝ) (U : Set Y) (z : ℝ → MonopoleFloer.Field Y) :
    Prop where
  isPathAt (t : ℝ) (ht : |t| < S) (y : Y) (hy : y ∈ U) : IsPathAt he u v b r z t y
  norm_le (t : ℝ) (ht : |t| < S) (y : Y) (hy : y ∈ U) : ‖(z t).2 y‖ ≤ 2
  integral_le : ∫ t in (-S)..S, ∫ y in U, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
    r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e ≤ D * r

/-- The mass over `K` between the times `-S` and `S`: `r` times the integral of the distance of the
part `α` from length one. -/
def mass (r : ℝ) (z : ℝ → MonopoleFloer.Field Y) (S : ℝ) (K : Set Y) : ℝ :=
  ∫ t in (-S)..S, ∫ y in K, r * |1 - ‖alphaPath he u v z t y‖ ^ 2| ∂frameVolume e

end SeibergWitten.LargeField
