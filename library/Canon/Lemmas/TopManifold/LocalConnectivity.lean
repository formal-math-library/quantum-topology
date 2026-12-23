/-
Topological manifolds with boundary are locally path-connected and semilocally simply connected.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.TopManifold.Basic

/-!
# Local connectivity of topological manifolds with boundary

A topological manifold with boundary, in the sense of `TopManifold.IsTopologicalManifold`, admits
charts with values in the closed half-space.  So it has the local properties of the half-space
under which its coverings are classified by the fundamental group.

* `TopManifold.IsTopologicalManifold.locallyPathConnectedSpace`: it is locally path-connected.
* `TopManifold.IsTopologicalManifold.semilocallySimplyConnected`: it is semilocally simply
  connected.
* `TopManifold.IsTopologicalManifold.pathConnectedSpace`: if it is connected, it is
  path-connected.
-/

open scoped Manifold

namespace TopManifold.IsTopologicalManifold

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]

/-- A topological manifold with boundary is locally path-connected. -/
theorem locallyPathConnectedSpace (h : IsTopologicalManifold n X) : LocallyPathConnectedSpace X := by
  obtain ⟨-, -, ⟨_⟩⟩ := isTopologicalManifold_iff_nonempty_chartedSpace.1 h
  exact ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ n) X

/-- A topological manifold with boundary is semilocally simply connected. -/
theorem semilocallySimplyConnected (h : IsTopologicalManifold n X) :
    SemilocallySimplyConnected X := by
  obtain ⟨-, -, ⟨_⟩⟩ := isTopologicalManifold_iff_nonempty_chartedSpace.1 h
  exact ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ n) X

/-- A connected topological manifold with boundary is path-connected. -/
theorem pathConnectedSpace [ConnectedSpace X] (h : IsTopologicalManifold n X) :
    PathConnectedSpace X := by
  obtain ⟨-, -, ⟨_⟩⟩ := isTopologicalManifold_iff_nonempty_chartedSpace.1 h
  exact ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ n) X

end TopManifold.IsTopologicalManifold
