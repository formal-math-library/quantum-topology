/-
Pairs of a connection and a spinor on a three-manifold in the letters of a linear tube.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Tube

/-!
# Fields in the letters of a tube

We read a pair of a one-form and a spinor on a three-manifold in a linear tube, in lengths `ρ⁻¹`, as
the fields `s`, `q`, `α`, `b` of `VortexLine.TubeSolution`.

## Main definitions

* `SeibergWitten.VortexLine.LinearTube.lineForm`, `SeibergWitten.VortexLine.LinearTube.planeForm`:
  the connection.
* `SeibergWitten.VortexLine.LinearTube.firstSection`,
  `SeibergWitten.VortexLine.LinearTube.secondSection`: the parts of the spinor.
-/

open Complex
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexLine.LinearTube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)
  (x : MonopoleFloer.Field Y) (ρ t : ℝ) (z : ℂ)

/-- The connection along the first field of the frame. -/
def lineForm : ℝ := -((x.1 (T (t, z / ρ)) 0 + T.rotation t) / 2)

/-- The connection along the plane. -/
def planeForm : ℂ := -((x.1 (T (t, z / ρ)) 1 + I * x.1 (T (t, z / ρ)) 2) / (2 * ρ))

/-- The part `α` of the spinor. -/
def firstSection : ℂ := ⟨(x.2 (T (t, z / ρ))).imJ, -(x.2 (T (t, z / ρ))).imK⟩

/-- The part `β` of the spinor, times `ρ`. -/
def secondSection : ℂ := ρ * ⟨(x.2 (T (t, z / ρ))).re, (x.2 (T (t, z / ρ))).imI⟩

end SeibergWitten.VortexLine.LinearTube
