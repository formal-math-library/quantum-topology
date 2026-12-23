/-
Bounds for the derivatives of an orthonormal frame and a unit field.
-/
import Canon.Lemmas.SeibergWitten.Dirac
import Canon.Lemmas.SeibergWitten.LargeField.StableField

/-!
# Frames with bounded derivatives

A frame and its unit field `v` may be changed in thin tubes.  Their first derivatives stay bounded
while the second ones grow like the inverse of the radius, so their squares have bounded integrals.
Estimates for solutions of the Seiberg-Witten equations in terms of these bounds are uniform in such
changes.

## Main definitions

* `SeibergWitten.LargeField.HasFrameBounds he u v K`: these bounds.
-/

open scoped ContDiff Manifold Matrix
open Manifold MeasureTheory Set

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The volume and the first derivatives of the frame, of the stable field `v` and of the direction
of `u` are bounded by `K`, and so are the integrals of the squares of the second derivatives of the
frame and of `v`. -/
structure HasFrameBounds (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (v : Y → Fin 3 → ℝ) (K : ℝ) : Prop
    extends IsStableField he v where
  contMDiff_direction : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)
  dotProduct_direction (y : Y) : direction he u y ⬝ᵥ direction he u y = 1
  volume_le : (frameVolume e).real univ ≤ K
  abs_structureFunction_le (i j k : Fin 3) (y : Y) : |structureFunction he i j k y| ≤ K
  abs_frameDeriv_le (i k : Fin 3) (y : Y) : |frameDeriv e i (fun z => v z k) y| ≤ K
  abs_frameDeriv_direction_le (i k : Fin 3) (y : Y) :
    |frameDeriv e i (fun z => direction he u z k) y| ≤ K
  integral_structureFunction_le (i j k l : Fin 3) :
    ∫ y, frameDeriv e i (structureFunction he j k l) y ^ 2 ∂frameVolume e ≤ K
  integral_frameDeriv_le (i j k : Fin 3) :
    ∫ y, frameDeriv e i (frameDeriv e j fun z => v z k) y ^ 2 ∂frameVolume e ≤ K

end SeibergWitten.LargeField
