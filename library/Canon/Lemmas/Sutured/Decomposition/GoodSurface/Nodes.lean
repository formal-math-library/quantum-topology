/-
The places where a lane crosses the edges, the sutures and the surface.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Lane

/-!
# Nodes of a lane

A lane that is to become a window descends: it crosses edges and sutures with the height of the
collar falling at unit speed, and levels of the surface with the coordinate of the product
neighbourhood falling at unit speed.

## Main definitions

* `Sutured.GoodSurface.IsWallAt γ L p h`: `L` crosses the height `h` of a collar at `p`.
* `Sutured.GoodSurface.IsLevelAt S L p`: `L` crosses the surface at `p`.
* `Sutured.GoodSurface.walls S`: the surface, the edges and the sutures.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured.GoodSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- Near `p` the lane lies, at depth zero, in a collar as a product, falling through the height
`h` at unit speed. -/
def IsWallAt (γ : SuturedManifold o) (L : EuclideanHalfSpace 3 → M) (p h : ℝ) : Prop :=
  ∃ (i : Fin γ.numAnnuli) (z : ℝ → Circle), ∀ᶠ x in 𝓝 (point 0 0 p),
    x.1 0 = 0 → L x = γ.collar i (z (x.1 1), h - (x.1 2 - p))

/-- Near `p` the lane is the product neighbourhood of the surface, falling at unit speed. -/
def IsLevelAt {γ : SuturedManifold o} (S : DecomposingSurface γ) (L : EuclideanHalfSpace 3 → M)
    (p : ℝ) : Prop :=
  ∃ Q : ℝ × ℝ → S.Surface, ∀ᶠ x in 𝓝 (point 0 0 p),
    L x = S.tube (Q (x.1 0, x.1 1), p - x.1 2)

/-- The surface together with the edges of the annuli and the sutures. -/
def walls {γ : SuturedManifold o} (S : DecomposingSurface γ) : Set M :=
  S.carrier ∪ ⋃ i, γ.collar i '' {q | q.2 ∈ ({-1, 0, 1} : Set ℝ)}

theorem isClosed_walls {γ : SuturedManifold o} (S : DecomposingSurface γ) :
    IsClosed (walls S) := by
  refine IsClosed.union ?_ (isClosed_iUnion_of_finite fun i => ?_)
  · have : ({p | p.2 = 0} : Set (S.Surface × ℝ)) = univ ×ˢ {0} := by ext p; simp
    exact ((this ▸ isCompact_univ.prod isCompact_singleton).image
      S.isDecomposingTube.1.continuous).isClosed
  · have : ({q | q.2 ∈ ({-1, 0, 1} : Set ℝ)} : Set (Circle × ℝ)) = univ ×ˢ {-1, 0, 1} := by
      ext q; simp
    exact ((this ▸ isCompact_univ.prod ((toFinite _).isCompact)).image
      (γ.collar i).contMDiff.continuous).isClosed

end Sutured.GoodSurface
