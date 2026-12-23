/-
Graph manifolds.
-/
import Canon.Manifold3.Irreducible
import Canon.Manifold3.JSJDecomposition
import Canon.TopManifold.Basic

/-!
# Graph manifolds

A graph manifold is a prime 3-manifold that falls into Seifert fibred pieces when it is cut along
the tori of its JSJ decomposition.  The family of tori may be empty: a prime Seifert fibred
manifold, such as the 3-torus or the product of the circle and the 2-sphere, is a graph manifold.

## Main definition

* `Manifold3.IsGraphManifold M`: the space `M` is a graph manifold.
-/

open Topology

namespace Manifold3

/-- The space `M` is a **graph manifold**: it is a prime 3-manifold, with or without boundary,
that has a JSJ decomposition along tori every piece of which admits a Seifert fibration.  Prime
means that `M` is connected and that every embedded 2-sphere that separates it bounds a 3-ball.
The pieces are the connected components of the complement of the tori; with no torus the only
piece is `M` itself, so a prime Seifert fibred manifold is a graph manifold.

See more: hrrw-l-spaces-taut p.2
Convention: prime is connected with each separating bicollared sphere bounding a ball, so S³ and S¹ × S² are prime; pieces are the open interiors of the cut-open pieces; a manifold may have boundary and need not be compact or orientable, the source's theorems adding closed and orientable. -/
def IsGraphManifold (M : Type*) [TopologicalSpace M] : Prop :=
  TopManifold.IsTopologicalManifold 3 M ∧
    (ConnectedSpace M ∧
      ∀ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, IsOpenEmbedding c →
        ¬ IsPreconnected (Set.range fun x => c (x, 0))ᶜ →
          BoundsBall (Set.range fun x => c (x, 0))) ∧
    ∃ 𝒯 : Set (Set M), IsJSJDecomposition 𝒯 ∧
      ∀ x ∉ ⋃₀ 𝒯, Nonempty (SeifertFibration (connectedComponentIn (⋃₀ 𝒯)ᶜ x))

end Manifold3
