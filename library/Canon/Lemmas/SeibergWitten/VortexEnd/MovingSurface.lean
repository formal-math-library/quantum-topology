/-
Surfaces that are holomorphic for a moving field and end at its zeros.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.SteadySurface
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart

/-!
# Surfaces up to the zeros of a field

Off a set where nothing moves a large field is a positive multiple of a moving unit field. In this
set it has zeros. A surface which is holomorphic for the unit field continues to the zeros, along
the lines of the flat coordinates.

## Main definitions

* `SeibergWitten.VortexEnd.StillSet.unitField`: the direction of the field.
* `SeibergWitten.VortexEnd.StillSet.offZeros`: the points where the field is not zero.
* `SeibergWitten.VortexEnd.StillSet.surface`: the surface up to the zeros.
-/

open Manifold Set SeibergWitten.VortexLine
open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} (N : StillSet he u J)

open Classical in
/-- The direction of the field of `N`, and off the domain of `N` the moving unit field `v`. -/
def StillSet.unitField (v : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (y : Y) : Fin 3 → ℝ :=
  if y ∈ N.domain then (√(N.field y ⬝ᵥ N.field y))⁻¹ • N.field y else v t y

/-- The points where the field of `N` is not zero, off the cores of the tubes `T`. -/
def StillSet.offZeros (T : ι → LinearTube e) : Set Y :=
  {y | (y ∈ N.domain → N.field y ≠ 0) ∧ ∀ i t, T i (t, 0) ≠ y}

/-- The surface `Z` off the set `V`, and the parts of the lines of `N` on which the field has the
direction of the line. -/
def StillSet.surface (V : Set Y) (Z : Set (ℝ × Y)) : Set (ℝ × Y) :=
  {p ∈ Z | p.2 ∉ V} ∪ {p | ∃ j t, (t, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length t ∧
    (N.chart j).toFun (t, 0) = p.2}

end SeibergWitten.VortexEnd
