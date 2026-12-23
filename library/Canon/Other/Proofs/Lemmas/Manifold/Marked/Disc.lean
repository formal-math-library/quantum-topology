import Canon.Other.Proofs.Manifold.Surface.Marked
import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Circle

/-!
# The marked disc

The closed unit disc with any finite set of marked points is a marked surface. This file computes
its boundary, its positive frames and its positive boundary vectors.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Module

namespace Canon

open SmoothDisc

/-- The closed unit disc with the marked points `P`. -/
def discSurface (P : Finset SmoothDisc) : MarkedSurface where
  carrier := SmoothDisc
  orientation := SmoothDisc.orientation
  marked := P

namespace discSurface

variable {P : Finset SmoothDisc}

lemma mem_boundary_iff {z : (discSurface P).carrier} :
    z ∈ (discSurface P).boundary ↔ ‖SmoothDisc.val z‖ = 1 :=
  SmoothDisc.mem_boundary_iff

lemma mem_interior_iff {z : (discSurface P).carrier} :
    z ∈ (discSurface P).interior ↔ ‖SmoothDisc.val z‖ < 1 :=
  SmoothDisc.mem_interior_iff

lemma isPositiveFrame_iff {z : (discSurface P).carrier} {v w : EuclideanSpace ℝ (Fin 2)} :
    MarkedSurface.IsPositiveFrame z v w ↔ 0 < cross v w :=
  isPositiveFrame_euclideanOrientation v w

end discSurface

namespace SmoothDisc

/-- In terms of the plane, a positive boundary vector at a point of the circle is a tangent
vector that turns anticlockwise. -/
lemma isPositiveBoundaryVector_chartJac_iff {P : Finset SmoothDisc} {z : SmoothDisc}
    {w : EuclideanSpace ℝ (Fin 2)} :
    MarkedSurface.IsPositiveBoundaryVector (S := discSurface P) z (chartJac z w) ↔
      ‖z.val‖ = 1 ∧ z.val 0 * w 0 + z.val 1 * w 1 = 0 ∧ 0 < cross z.val w := by
  show z ∈ (discSurface P).boundary ∧ _ ↔ _
  exact (and_congr discSurface.mem_boundary_iff
    (and_congr_right fun _ => discSurface.isPositiveFrame_iff)).trans <|
    and_congr_right fun hz => chartJac_tangent_iff hz w

end SmoothDisc

end Canon
