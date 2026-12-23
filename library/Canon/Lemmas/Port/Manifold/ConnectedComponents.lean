import Canon.Lemmas.Port.Notions.Manifold.Oriented
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Components of compact manifolds

A compact locally connected space, in particular a compact manifold, has finitely many connected
components, and these are disjoint open pieces that are compact and connected.
-/

open TopologicalSpace
open scoped Manifold

namespace Port

/-- A compact locally connected space has finitely many connected components. -/
theorem finite_connectedComponents (M : Type*) [TopologicalSpace M] [CompactSpace M]
    [LocallyConnectedSpace M] : Finite (ConnectedComponents M) :=
  have : DiscreteTopology (ConnectedComponents M) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  finite_of_compact_of_discrete

instance {d : ℕ} (X : ClosedOrientedManifold d) : Finite (ConnectedComponents X.carrier) :=
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin d)) X.carrier
  finite_connectedComponents X.carrier

end Port
