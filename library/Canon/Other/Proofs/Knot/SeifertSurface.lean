import Canon.Other.Proofs.Knot.Link.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.Connected.Basic

/-!
# Seifert surfaces

A Seifert surface of an oriented link is a compact connected smooth surface in `ℝ³`, oriented by
a unit normal field, whose oriented boundary is the link. The surface is recorded as a subset of
space that is locally cut out by one regular equation, or near the link by one equation and one
inequality.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace Matrix

namespace Canon

/-- A Seifert surface of an oriented link with at least one component: a compact connected smooth
surface `carrier` in `ℝ³` with a continuous unit normal field, such that the boundary of the
surface is the link and carries the orientation of the link.

Near a point off the link the carrier is the zero set of a smooth function increasing along the
normal. Near a point of the link it is the part of such a zero set where a second smooth function
is non-negative, and this second function vanishes at the point and increases in the direction
`normal × velocity`, which therefore points into the surface.

-/
structure SeifertSurface (L : Link) where
  /-- The surface, as a subset of space. -/
  carrier : Set (EuclideanSpace ℝ (Fin 3))
  /-- The unit normal giving the orientation; its values off the surface are irrelevant. -/
  normal : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  numComponents_pos : 0 < L.numComponents
  isCompact : IsCompact carrier
  isConnected : _root_.IsConnected carrier
  image_subset : L.image ⊆ carrier
  continuousOn_normal : ContinuousOn normal carrier
  norm_normal : ∀ x ∈ carrier, ‖normal x‖ = 1
  /-- Off the link the carrier is a surface without boundary, with the given normal. -/
  exists_chart : ∀ x ∈ carrier, x ∉ L.image →
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ x ∈ U ∧
      ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ f U ∧
        carrier ∩ U = {y ∈ U | f y = 0} ∧
        0 < fderiv ℝ f x (normal x) ∧ ∀ v, ⟪normal x, v⟫ = 0 → fderiv ℝ f x v = 0
  /-- Along the link the carrier is a surface with boundary, lying to the left of the link. -/
  exists_boundary_chart : ∀ i t,
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ L.curve i t ∈ U ∧
      ∃ f h : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ h U ∧
        carrier ∩ U = {y ∈ U | f y = 0 ∧ 0 ≤ h y} ∧ h (L.curve i t) = 0 ∧
        0 < fderiv ℝ f (L.curve i t) (normal (L.curve i t)) ∧
        (∀ v, ⟪normal (L.curve i t), v⟫ = 0 → fderiv ℝ f (L.curve i t) v = 0) ∧
        0 < fderiv ℝ h (L.curve i t)
          (WithLp.toLp 2 (WithLp.ofLp (normal (L.curve i t)) ⨯₃
            WithLp.ofLp (deriv (L.curve i) t)))

namespace SeifertSurface

variable {L : Link} (F : SeifertSurface L)

/-- The push-off of a point of the surface along the positive normal by the amount `ε`; for small
`ε > 0` it moves a curve on the surface to its positive push-off. -/
def pushOff (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x + ε • F.normal x

end SeifertSurface

end Canon
