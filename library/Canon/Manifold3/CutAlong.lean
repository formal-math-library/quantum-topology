/-
A 3-manifold cut along a two-sided surface.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Basic

/-!
# Cutting along a surface

A 3-manifold `M` is cut along a two-sided properly embedded surface `S` by taking away an open
product neighbourhood of `S`.  As elsewhere in this folder the surface is a subset `S : Set M` of
a topological space.  The result is again a subset of `M`; its pieces are its connected
components.

## Main definition

* `Manifold3.IsCutAlong S X`: the subset `X` is what is left of `M` on removing an open product
  neighbourhood of `S`.
-/

open Set

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The subset `X` of `M` is `M` **cut along** the subset `S`: there is an open embedding
`c : S × ℝ → M` with `c (x, 0) = x` such that `c (S × [-1, 1])` is closed in `M`, and `X` is the
complement of the open neighbourhood `c (S × (-1, 1))` of `S`.

The extension of the product neighbourhood to the whole line keeps the frontier
`c (S × {-1, 1})` of `X` tame.  For a compact `S` the closedness holds by itself in a Hausdorff
space.  By invariance of domain the lines over the boundary of a surface lie in the boundary of
`M`.  Cutting along the empty set leaves all of `M`.

See more: afw-3-manifold-groups p.10
Convention: for two-sided S only (tame tori in an orientable 3-manifold are): the tubular neighbourhood is a product extending to an open product S × ℝ; the result is a relation: for compact Hausdorff M and locally connected S all choices give homeomorphic X, otherwise every choice counts; stated for every space M. -/
def IsCutAlong (S X : Set M) : Prop :=
  ∃ c : S × ℝ → M, Topology.IsOpenEmbedding c ∧ (∀ x : S, c (x, 0) = x) ∧
    IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) ∧
    X = (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ

end Manifold3
