/-
Essential tori in 3-manifolds.
-/
import Canon.Manifold3.Incompressible
import Canon.Manifold3.BoundaryParallel
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Essential tori

A torus in a 3-manifold `M` is a subset `T : Set M` of a topological space.  The boundary of `M`
is the intrinsic one, `TopManifold.boundary 3 M`.

The standard torus is `Circle × Circle`.  A torus embedded in the interior of `M` is taken with a
bicollar: it is the image of `(Circle × Circle) × {0}` under an open embedding of
`(Circle × Circle) × ℝ` into `M`, and it is disjoint from the boundary of `M`.

A non-compact `M` has ends as well as a boundary, and a torus can be parallel to an end: it is
then the first level of a closed embedding of `(Circle × Circle) × [0, ∞)`, written with
`NNReal` for the half-line.

## Main definitions

* `Manifold3.IsEssentialTorus T`: `T` is a torus embedded in the interior of `M` that is
  incompressible and is parallel neither to the boundary nor to an end of `M`.
-/

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- A subset `T` of a space `M` (a 3-manifold) is an *essential torus* if it is a torus embedded
in the interior of `M` that is incompressible and is not boundary parallel, where an end of a
non-compact `M` counts as boundary.

Embedded in the interior means: `T` is the image of `(Circle × Circle) × {0}` under an open
embedding `c` of `(Circle × Circle) × ℝ` into `M`, so that `T` is homeomorphic to the torus
`Circle × Circle` and has a product neighbourhood in which it is the middle level; and `T` is
disjoint from the boundary `TopManifold.boundary 3 M` of `M`.  Incompressible is
`Manifold3.IsIncompressible T`, which asks that `M` be a 3-manifold; for a torus in a 3-manifold
it says that whenever an embedded disc of `M` meets `T` exactly along its boundary circle, that
circle bounds a disc in `T`.

Not boundary parallel has two parts.  The first is the negation of
`Manifold3.IsBoundaryParallel T`: no embedded product `T × [0,1]` in `M` starts at `T` and ends
in the boundary of `M`.  The second concerns the ends of a non-compact `M`, such as the
complement of a knot or a hyperbolic manifold with cusps.  The source treats them as boundary:
in its proof of Theorem 8.13 a torus parallel to a cusp torus is boundary parallel.  So `T` must
not be parallel to an end either: there is no closed embedding `e` of
`(Circle × Circle) × [0, ∞)` into `M` with `e ((Circle × Circle) × {0}) = T`; the half-line is
`NNReal`.  Such an embedding is a closed product region that starts at `T` and leaves every
compact set.  A compact `M` has none, and there the definition is the first four conditions.

A torus that misses the boundary has no boundary arcs, so the further condition of boundary
incompressibility that is asked of essential surfaces with boundary holds for it automatically.

In both sources the manifold is orientable.  In an orientable 3-manifold a tamely embedded
closed orientable surface has trivial normal line bundle, so asking for the product neighbourhood
is no restriction there.  In a non-orientable manifold, which the sources leave aside, a one-sided
torus is by this definition not essential.

See more: purcell-hyperbolic-knot-theory p.165 ; purcell-hyperbolic-knot-theory p.163 ; purcell-hyperbolic-knot-theory p.162 ; afw-3-manifold-groups p.41
Convention: false unless M is a 3-manifold; ends of a non-compact M count as boundary (proof of Thm 8.13): cutting off T×[0,∞) is boundary parallel; sources take M orientable (p.162): tame interior tori are bicollared; outside, one-sided tori aren't essential by default; boundary incompressibility is vacuous.
-/
def IsEssentialTorus (T : Set M) : Prop :=
  (∃ c : (Circle × Circle) × ℝ → M, Topology.IsOpenEmbedding c ∧ c '' {p | p.2 = 0} = T) ∧
    Disjoint T (TopManifold.boundary 3 M) ∧ IsIncompressible T ∧ ¬ IsBoundaryParallel T ∧
    ¬ ∃ e : (Circle × Circle) × NNReal → M, Topology.IsClosedEmbedding e ∧
      e '' {p | p.2 = 0} = T

end Manifold3
