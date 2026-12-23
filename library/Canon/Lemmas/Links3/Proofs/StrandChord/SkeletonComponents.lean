import Canon.Other.Proofs.FiniteType.Skeleton
import Canon.Topology.Knot.FiniteType.ChordDiagram.Operations

/-!
# The components of the two kinds of skeletons

A skeleton for chord diagrams records how many of its components are circles and how many are
intervals; a tangle skeleton also records where the intervals end.

## Main results

* `Published3.Links.skeletonComponent_eq`: the components of the two kinds of skeletons agree.
-/

namespace Published3.Links

/-- **The components of a tangle skeleton** are those of the skeleton with as many circles and
intervals. -/
theorem skeletonComponent_eq (X : TangleSkeleton) :
    Canon.FiniteType.Skeleton.Component ⟨X.circles, X.arcs⟩ = X.Component := rfl

end Published3.Links
