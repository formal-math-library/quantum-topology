import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.SurfaceCycles
import Canon.Published3.CombinatorialMap.ChainComplex

/-!
# Chains of edges modulo two

The proofs take the chains of edges of a map on a surface modulo two, as the functions on the half
edges with the same value on both halves of every edge.  The official chains change sign with the
direction of the edge, which makes no difference modulo two.

## Main results

* `Published3.Links.SurfaceMap.edgeChains_flip_eq`: the two modules are the same.
-/

namespace Published3.Links.SurfaceMap

variable {D V E F : Type*} [Finite D]

/-- The chains of edges modulo two are the official chains of edges with coefficients `ZMod 2`. -/
theorem edgeChains_flip_eq (M : CombinatorialMapB D V E F) :
    Canon.SurfaceMap.edgeChains M.flip = CombinatorialMap.edgeChains (ZMod 2) M :=
  Submodule.ext fun _ => forall_congr' fun _ => by rw [CharTwo.neg_eq]

end Published3.Links.SurfaceMap
