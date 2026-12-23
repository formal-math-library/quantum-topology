/-
Quasi-fibred real first cohomology classes of 3-manifolds.
-/
import Canon.Manifold3.RealClass
import Canon.Manifold3.SmoothlyFibred
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Quasi-fibred classes

The fibred classes of a compact orientable 3-manifold form finitely many open cones in
`H¹(N; ℝ)`, those over the fibred faces of the Thurston norm ball when the norm is not zero.  The
rational rays in these cones are the rays through the fibred integral classes, and they are dense
in them.  A class is quasi-fibred when it lies in the closure of one of the cones.

## Main definition

* `Manifold3.IsQuasiFibred v`: the real class `v` is a limit of positive multiples of fibred
  integral classes.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- The real class `v ∈ H¹(N; ℝ)` is **quasi-fibred**: it lies in the closure of the cone of
fibred classes, that is, it is a limit of positive multiples of smoothly fibred integral classes.

See more: afw-3-manifold-groups p.91
Convention: the closure of some fibred cone is read as the closure of the rays through fibred integral classes: the same set for the source's compact orientable manifolds (finitely many cones, rational rays dense); if the norm is zero it gives the closed fibred cones; the topology is the module topology. -/
def IsQuasiFibred {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N} (v : RealFirstCohomology N x₀) : Prop :=
  letI : TopologicalSpace (RealFirstCohomology N x₀) := moduleTopology ℝ _
  v ∈ closure {w | ∃ (t : ℝ) (φ : FundamentalGroup N x₀ →* Multiplicative ℤ),
    0 < t ∧ IsSmoothlyFibred φ ∧ w = t • realClass φ}

end Manifold3
