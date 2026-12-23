import Canon.Other.Proofs.Knot.Concordance.SmoothlySlice
import Canon.Other.Proofs.Manifold.Surface
import Mathlib.Order.Bounds.Defs

/-!
# Slice surfaces and the slice genus
-/

noncomputable section

namespace Canon.Knot

/-- A slice surface of genus `g` for a knot: a compact connected orientable surface of genus `g`
with one boundary circle, neatly and smoothly embedded in the four-ball, that meets the boundary
sphere exactly in the knot.

-/
def IsSliceSurface (K : Knot) (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  IsNeatSurfaceInBall S ∧ S ∩ Metric.sphere 0 1 = Subtype.val '' K.1.sphereImage ∧
    IsSurfaceOfType g 1 S

/-- The slice genus of a knot is `g` when `g` is the least genus of a slice surface of the knot.

-/
def IsSliceGenus (K : Knot) (g : ℕ) : Prop :=
  IsLeast {h : ℕ | ∃ S, K.IsSliceSurface h S} g

end Canon.Knot
