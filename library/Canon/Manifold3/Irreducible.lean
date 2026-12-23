/-
Irreducible 3-manifolds: every embedded 2-sphere bounds a 3-ball.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Maps.Basic

/-!
# Spheres bounding balls and irreducibility

The notions of this file are topological: they are stated for an arbitrary topological space `M`,
the case of interest being a 3-manifold, with or without boundary.

The standard 2-sphere is the unit sphere of `ℝ³`, that is
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, and the standard 3-ball is the closed unit ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1`.

## Main definitions

* `Manifold3.BoundsBall S`: the subset `S` of `M` bounds a 3-ball in `M`.
* `Manifold3.IsIrreducible M`: every embedded 2-sphere in `M` bounds a 3-ball.
-/

open Topology

namespace Manifold3

/-- The subset `S` of the space `M` bounds a 3-ball in `M`: there is an embedding `f` of the closed
unit ball of `ℝ³` into `M` which carries the unit sphere onto `S` and the open unit ball onto an
open subset of `M`. The image of `f` is then a 3-ball in `M` with boundary sphere `S`, and `S`
itself is homeomorphic to the 2-sphere.

See more: afw-3-manifold-groups p.7; thurston-gt3m-notes p.82
Convention: the interior of the ball is required to be open in `M`; in a 3-manifold every embedded closed ball has this property (invariance of domain), so nothing is added there. -/
def BoundsBall {M : Type*} [TopologicalSpace M] (S : Set M) : Prop :=
  ∃ f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M,
    IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
      f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = S

/-- The space `M` is irreducible: every embedded 2-sphere in `M` bounds a 3-ball. An embedded
2-sphere is taken with a bicollar: it is the image of `S² × {0}` under an open embedding
`c : S² × ℝ → M`.

See more: afw-3-manifold-groups p.7; thurston-gt3m-notes p.82; clay-rolfsen-ordered-groups p.47
Convention: embedded spheres are the bicollared ones, which is how a tame (for instance smooth or piecewise linear) 2-sphere in the interior of a 3-manifold sits; wild topological spheres are not considered. The definition is stated for every topological space. -/
def IsIrreducible (M : Type*) [TopologicalSpace M] : Prop :=
  ∀ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M,
    IsOpenEmbedding c → BoundsBall (Set.range fun x => c (x, 0))

end Manifold3
