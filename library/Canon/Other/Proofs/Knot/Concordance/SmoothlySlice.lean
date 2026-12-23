import Canon.Other.Proofs.Knot.Sphere.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Smoothly slice knots

The four-ball is the closed unit ball of `ℝ⁴`, with the three-sphere as its boundary. A surface in
the ball is neat when, in suitable smooth coordinates of the ball, it is a plane in the interior
and a half-plane meeting the boundary transversally at the boundary.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- A proper two-dimensional smooth submanifold of the closed unit four-ball, also called a
neat surface: a closed subset of the ball such that around each of its points smooth coordinates
`(y₀, y₁, y₂, y₃)` of `ℝ⁴` turn the ball into `y₀ ≥ 0` and the subset into the part of the plane
`y₂ = y₃ = 0` with `y₀ ≥ 0`. Thus its boundary lies in the sphere, where it meets the sphere
transversally, and the rest in the open ball.

-/
def IsNeatSurfaceInBall (S : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  IsCompact S ∧ S ⊆ Metric.closedBall 0 1 ∧
    ∀ p ∈ S, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x ∈ Metric.closedBall 0 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ S ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0

namespace Knot

/-- A slice disc for a knot: a neat surface that is the image of the closed disc under a smooth
embedding and meets the sphere in the knot, the boundary circle of the disc being sent onto the
knot. -/
def IsSliceDisc (K : Knot) (D : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ f ∧
    Set.InjOn f (Metric.closedBall 0 1) ∧
    (∀ z ∈ Metric.closedBall 0 1, Function.Injective (fderiv ℝ f z)) ∧
    f '' Metric.closedBall 0 1 = D ∧ IsNeatSurfaceInBall D ∧
    D ∩ Metric.sphere 0 1 = Subtype.val '' K.1.sphereImage ∧
    f '' Metric.sphere 0 1 = Subtype.val '' K.1.sphereImage

/-- A knot is smoothly slice when it has a slice disc: it bounds a disc that is neatly and
smoothly embedded in the four-ball.

-/
def IsSmoothlySlice (K : Knot) : Prop :=
  ∃ D, K.IsSliceDisc D

end Knot

end Canon
