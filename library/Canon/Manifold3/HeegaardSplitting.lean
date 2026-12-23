/-
Smooth Heegaard splittings and Heegaard surfaces.
-/
import Canon.Manifold3.SmoothHandlebody

/-!
# Smooth Heegaard splittings

A smooth Heegaard splitting of a three-manifold is a pair of smoothly embedded handlebodies of
one genus which cover the manifold and meet exactly in their common boundary.  The common
boundary is a smoothly embedded closed surface, the Heegaard surface; splittings without an
order of their two pieces are given by this surface.

The topological notion is `Manifold3.IsHeegaardSplitting`; a smooth splitting is one of those.

## Main definitions

* `Manifold3.IsSmoothHeegaardSplitting g H₁ H₂`: the ordered pair `(H₁, H₂)` is a smooth
  Heegaard splitting of genus `g`.
* `Manifold3.IsHeegaardSurface g S`: the subset `S` is the common boundary of the pieces of such a
  splitting.
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- The pair `(H₁, H₂)` of subsets of the smooth three-manifold `M` is a smooth Heegaard splitting
of genus `g`: both are smoothly embedded handlebodies of genus `g`, their union is `M`, and their
intersection is the whole boundary of each.

See more: ozsvath-szabo-holomorphic-disks p.5
Convention: the smooth category is used, and the boundary of a handlebody is its frontier in `M`; the pair is ordered, so on an oriented manifold the common surface is oriented as the boundary of the first piece. -/
structure IsSmoothHeegaardSplitting (g : ℕ) (H₁ H₂ : Set M) : Prop where
  /-- The first piece is a smooth handlebody. -/
  isSmoothHandlebody_fst : IsSmoothHandlebody g H₁
  /-- The second piece is a smooth handlebody. -/
  isSmoothHandlebody_snd : IsSmoothHandlebody g H₂
  /-- The two pieces cover the manifold. -/
  union_eq_univ : H₁ ∪ H₂ = Set.univ
  /-- The pieces meet exactly in the boundary of the first. -/
  inter_eq_frontier_fst : H₁ ∩ H₂ = frontier H₁
  /-- The pieces meet exactly in the boundary of the second. -/
  inter_eq_frontier_snd : H₁ ∩ H₂ = frontier H₂

/-- The subset `S` of the smooth three-manifold `M` is a Heegaard surface of genus `g`: there is a
smooth Heegaard splitting of genus `g` whose two pieces have common boundary `S`.

See more: ozsvath-szabo-holomorphic-disks p.5
Convention: a splitting is recorded by its surface alone, with no order or labels of the two handlebodies and no orientation of the surface. -/
def IsHeegaardSurface (g : ℕ) (S : Set M) : Prop :=
  ∃ H₁ H₂ : Set M, IsSmoothHeegaardSplitting g H₁ H₂ ∧ H₁ ∩ H₂ = S

end Manifold3
