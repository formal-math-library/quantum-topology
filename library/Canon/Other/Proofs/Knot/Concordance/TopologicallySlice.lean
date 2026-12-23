import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Manifold.Topological

/-!
# Topologically slice knots

Locally flat surfaces in a topological four-manifold with boundary and knots bounding locally flat
discs in it. The classical case is the four-ball with boundary the three-sphere.
-/

noncomputable section

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- Near each point of `D` a chart into the half-space `x₀ ≥ 0` of `ℝ⁴` carries `D` to the flat
half-plane `x₂ = x₃ = 0`. -/
def HasFlatHalfPlaneCharts (D : Set X) : Prop :=
  ∀ p ∈ D, ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace 4),
    p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ D ↔ (e x).1 2 = 0 ∧ (e x).1 3 = 0

/-- A locally flat surface in a topological four-manifold with boundary: a compact subset that is
flat near each of its points, so a compact surface whose boundary is where it meets the boundary of
the manifold.

-/
def IsLocallyFlatSurface (D : Set X) : Prop :=
  IsCompact D ∧ HasFlatHalfPlaneCharts D

/-- A knot `K` in the boundary of a topological four-manifold `X` is topologically slice in `X`
when it bounds a locally flat proper disc: a locally flat surface homeomorphic to the closed disc
that meets the boundary of `X` in `K`, the boundary circle of the disc being sent onto `K`.

-/
def IsTopologicallySliceIn (X : Type*) [TopologicalSpace X] (K : Set X) : Prop :=
  ∃ (D : Set X) (h : D ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
    IsLocallyFlatSurface D ∧ D ∩ manifoldBoundary 4 X = K ∧
    Subtype.val '' {x : D | ‖(h x).1‖ = 1} = K

/-- A knot is topologically slice when it bounds a locally flat disc properly embedded in the
closed four-ball.

-/
def Knot.IsTopologicallySlice (K : Knot) : Prop :=
  IsTopologicallySliceIn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (Subtype.val ⁻¹' (Subtype.val '' K.1.sphereImage))

end Canon
