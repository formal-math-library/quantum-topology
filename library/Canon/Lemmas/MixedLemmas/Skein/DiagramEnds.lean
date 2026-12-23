/-
The ends of a link diagram.
-/
import Canon.Lemmas.SurfaceDiagram.Components
import Canon.Lemmas.SurfaceDiagram.LocalModels

/-!
# The ends of a link diagram

A link diagram on a surface meets the boundary in its ends only, and it has finitely many of them.

## Main result

* `FurtherNotions.MarkedLinks.finite_carrier_inter_boundary`: a link diagram has finitely many ends.
-/

open scoped Manifold ContDiff
open Skein

namespace FurtherNotions.MarkedLinks

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- A link diagram has finitely many ends. -/
theorem finite_carrier_inter_boundary (D : SurfaceDiagram B) :
    (D.carrier ∩ (𝓡∂ 2).boundary F).Finite := by
  refine (SurfaceDiagram.finite_setOf_isEndAt D.isCompact_carrier
    (SurfaceDiagram.exists_isCrossingAt_of_local_model D)).subset fun p hp => ?_
  rcases D.local_model p hp.1 with h | h | h
  · exact absurd hp.2 ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p |>.1
      (SurfaceDiagram.isInteriorPoint_of_isArcAt h))
  · exact absurd hp.2 ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p |>.1
      (SurfaceDiagram.isInteriorPoint_of_isCrossingAt h))
  · exact h

end FurtherNotions.MarkedLinks
