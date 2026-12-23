/-
A Hausdorff manifold charted instead over the half-space is Hausdorff.
-/
import Canon.Manifold.ModelChangeEuclidean

/-!
# The half-space form of a Hausdorff manifold is Hausdorff

`Manifold.OverHalfSpace m M` has the topology of `M`, so it is a Hausdorff space with `M`.
-/

open scoped Manifold ContDiff

namespace Manifold.OverHalfSpace

/-- A Hausdorff smooth manifold charted over the half-space is still a Hausdorff space. -/
instance instT2Space {m : ℕ} [NeZero m] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [T2Space M] :
    T2Space (Manifold.OverHalfSpace m M) :=
  (Manifold.OverHalfSpace.diffeomorph m M ∞).toHomeomorph.t2Space

end Manifold.OverHalfSpace
