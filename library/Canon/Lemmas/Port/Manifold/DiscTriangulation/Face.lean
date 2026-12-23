import Canon.Lemmas.Port.Notions.Manifold.Surface.IdealTriangulation
import Canon.Lemmas.Port.Notions.Manifold.Surface.IdealArc
import Canon.Lemmas.Port.Notions.Manifold.Surface.Marked
import Canon.Lemmas.Port.Manifold.SmoothDisc
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Characteristic maps of triangles in the disc

For each quarter turn and each pair `(α, β)` with `α > 0`, `-1 ≤ β` and `α + β ≤ 1`, the standard
triangle is mapped onto the region `β √(1 - x²) ≤ y ≤ (α + β) √(1 - x²)` of the turned disc, the
bottom side going to the lower edge of the region and the two other sides to the two halves of
the upper edge.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Port

namespace SmoothDisc

/-- The abscissa of the image of a point of the standard triangle. -/
def faceX (v : EuclideanSpace ℝ (Fin 2)) : ℝ := 2 * v 0 + v 1 - 1

/-- The height, from `0` on the bottom side to `1` on the other two. -/
def faceParam (v : EuclideanSpace ℝ (Fin 2)) : ℝ := v 1 / (v 1 + 4 * v 0 * (1 - v 0 - v 1))

/-- The face map before the turn. -/
def faceCore (α β : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (faceX v) (√(1 - faceX v ^ 2) * (α * faceParam v + β))

variable {α β : ℝ} {k : Fin 4} {v : EuclideanSpace ℝ (Fin 2)}

lemma stdTriangleInterior_subset : stdTriangleInterior ⊆ stdTriangle :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

lemma isOpen_stdTriangleInterior : IsOpen stdTriangleInterior :=
  (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).and
    ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).and
      (isOpen_lt ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1))
        continuous_const))

/-- The first abscissa on each side of the face map. -/
def sideStart : Fin 3 → ℝ := ![-1, 1, 0]

/-- The change of abscissa along each side. -/
def sideStep : Fin 3 → ℝ := ![2, -1, -1]

/-- The level of each side. -/
def sideLevel (α β : ℝ) : Fin 3 → ℝ := ![β, α + β, α + β]

/-- A point of a side of the standard triangle. -/
def sidePoint (n : Fin 3) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ![planePoint θ 0, planePoint (1 - θ) θ, planePoint 0 (1 - θ)] n

end SmoothDisc

open SmoothDisc

end Port
