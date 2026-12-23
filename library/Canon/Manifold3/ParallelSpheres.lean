/-
Parallel 2-spheres in a 3-manifold.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.UnitInterval

/-!
# Parallel spheres

Two disjoint 2-spheres in a 3-manifold are parallel when together they bound a product region
`S² × [0, 1]`.  The notion is topological and is stated for subsets of any topological space.

## Main definitions

* `Manifold3.AreParallelSpheres S S'`: `S` and `S'` are the two ends of an embedded copy of
  `S² × [0, 1]`.
-/

namespace Manifold3

/-- The subsets `S` and `S'` of the space `M` are *parallel spheres*: there is an embedding `h` of
`S² × [0, 1]` into `M` that carries the end `S² × {0}` onto `S` and the end `S² × {1}` onto `S'`.
In particular `S` and `S'` are disjoint copies of the 2-sphere, and the image of `h` is a region
homeomorphic to `S² × [0, 1]` that they bound together.

See more: bachman-note-kneser-haken p.1
Convention: parallel spheres are the two ends of one embedded product, so a sphere is not parallel to itself and parallel spheres are disjoint; the interior of the product may meet other spheres. -/
def AreParallelSpheres {M : Type*} [TopologicalSpace M] (S S' : Set M) : Prop :=
  ∃ h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval → M,
    Topology.IsEmbedding h ∧ Set.range (fun x => h (x, 0)) = S ∧
      Set.range (fun x => h (x, 1)) = S'

end Manifold3
