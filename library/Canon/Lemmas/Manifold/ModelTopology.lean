/-
Topology of model spaces and of the manifolds charted on them.
-/
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Topology of manifolds inherited from the model space

The model space `H` of a real model with corners is homeomorphic to a convex subset of the model
vector space. Hence it is locally path-connected, and second countable when the model vector
space is finite-dimensional; spaces charted on `H` inherit these properties.

## Main results

* `ModelWithCorners.locallyPathConnectedSpace`: the model space of a real model with corners is
  locally path-connected.
* `ChartedSpace.pathConnectedSpace_of_modelWithCorners`: a connected space charted on such a
  model space is path-connected.
* `ChartedSpace.secondCountableTopology_of_compactSpace`: a compact space charted on the model
  space of a finite-dimensional real model with corners is second countable.
-/

open Set

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- The model space of a real model with corners is locally path-connected: it is homeomorphic
to a convex subset of a normed space. -/
theorem ModelWithCorners.locallyPathConnectedSpace (I : ModelWithCorners ℝ E H) :
    LocallyPathConnectedSpace H := by
  have : LocallyPathConnectedSpace (range I) := I.convex_range.locallyPathConnectedSpace
  exact I.isClosedEmbedding.isEmbedding.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace

/-- A space charted on the model space of a real model with corners is locally
path-connected. -/
theorem ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] : LocallyPathConnectedSpace M :=
  haveI := I.locallyPathConnectedSpace
  ChartedSpace.locallyPathConnectedSpace H M

/-- A connected space charted on the model space of a real model with corners is
path-connected. -/
theorem ChartedSpace.pathConnectedSpace_of_modelWithCorners (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [ConnectedSpace M] :
    PathConnectedSpace M :=
  haveI := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  PathConnectedSpace.of_locallyPathConnectedSpace

/-- A compact space charted on the model space of a finite-dimensional real model with corners
is second countable. -/
theorem ChartedSpace.secondCountableTopology_of_compactSpace [FiniteDimensional ℝ E]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [CompactSpace M] : SecondCountableTopology M :=
  haveI := I.secondCountableTopology
  ChartedSpace.secondCountable_of_sigmaCompact H M
