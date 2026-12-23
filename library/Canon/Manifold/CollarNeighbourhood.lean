/-
Collar neighbourhoods of a face of a manifold with corners.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Collar neighbourhoods

Let `M` be a manifold with corners and `F` a face of its boundary, a manifold in its own right.
A collar neighbourhood of `F` of width `ε > 0` is a neighbourhood `N` of `F` in `M` together with
a diffeomorphism `φ` of the closed collar `[0, ε] × F` onto `N` that is the inclusion of `F` on
the end `{0} × F`.  Collars are what is needed to glue manifolds along faces.

## Main definition

* `Manifold.IsCollarNeighbourhood I J F ε N φ`: the pair `(N, φ)` is a collar neighbourhood of
  width `ε` of the subset `F` of `M`.
-/

open scoped Manifold ContDiff Topology

namespace Manifold

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']

/-- The pair `(N, φ)` is a **collar neighbourhood** of width `ε > 0` of the subset `F` of the
smooth manifold with corners `M`, where `F`, in the source a distinguished face of the boundary
of `M`, is a smooth manifold with corners in its own right, `N` is a subset of `M` and `φ` is a
map from `[0, ε] × F` to `M`:

* `φ` is a diffeomorphism of `[0, ε] × F` onto `N`: it is smooth, its image is `N`, and, unless
  `F` is empty, there is a map `ψ : M → [0, ε] × F` that is smooth on `N` with `ψ (φ p) = p` for
  every `p`;
* `N` is a neighbourhood of `F` in `M`;
* `φ (0, x) = x` for every point `x` of `F`.

The interval `[0, ε]` is the manifold with boundary `Set.Icc 0 ε`, and smoothness on the subset
`N` of `M` is that of `ContMDiffOn`.

See more: lauda-pfeiffer-open-closed-strings p.14
Convention: the face is any subset `F` of `M` with a manifold structure `J` of its own on the subtype, for which the conditions make the inclusion of `F` smooth, and is not assumed to be a face of the boundary; the points `((t, 0), x)` of `([0, ε] × {0}) × F` are written `(t, x)` with `t` in `Set.Icc 0 ε`; a diffeomorphism onto `N` is a smooth map with image `N` and a left inverse that is smooth on `N`; for an empty face the pair of the empty set and the empty map is a collar neighbourhood. -/
structure IsCollarNeighbourhood (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (F : Set M) [ChartedSpace H' F] [IsManifold J ∞ F] (ε : ℝ) [Fact (0 < ε)]
    (N : Set M) (φ : Set.Icc (0 : ℝ) ε × F → M) : Prop where
  /-- The collar map is smooth. -/
  contMDiff : ContMDiff ((𝓡∂ 1).prod J) I ∞ φ
  /-- The image of the collar map is `N`. -/
  range_eq : Set.range φ = N
  /-- The inverse of the collar map is smooth on `N`. -/
  exists_inverse : Nonempty F → ∃ ψ : M → Set.Icc (0 : ℝ) ε × F,
    ContMDiffOn I ((𝓡∂ 1).prod J) ∞ ψ N ∧ ∀ p, ψ (φ p) = p
  /-- The image of the collar map is a neighbourhood of the face. -/
  mem_nhdsSet : N ∈ 𝓝ˢ F
  /-- On the end at zero the collar map is the inclusion of the face. -/
  apply_zero : ∀ (t : Set.Icc (0 : ℝ) ε) (x : F), (t : ℝ) = 0 → φ (t, x) = x

end Manifold
