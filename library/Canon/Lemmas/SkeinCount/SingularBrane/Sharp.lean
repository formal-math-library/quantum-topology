/-
A presented brane differs from the family by a chain near the rays and a transverse chain.
-/
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteEmbedding
import Canon.Lemmas.Manifold.FundamentalChainUnique
import Canon.Lemmas.Manifold.TransverseCycles
import Canon.Lemmas.SkeinCount.SingularBrane.Germ

/-!
# Presented branes near the Lagrangian

If a family over a point presents a brane, its chain has the same class as that of the brane in the
homology of the pair of the manifold and the Lagrangian.  Near the Lagrangian both chains start
along the same rays, so more is true: they differ by the boundary of a chain which lies in thin
cones round the rays or is transverse to the Lagrangian.

## Main result

* `SkeinsOnBranes.BraneFamily.Presents.exists_eq_add_boundary`.
-/

open AlgebraicTopology Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X}

namespace BraneFamily

variable {B : BraneFamily (fun _ : Unit => σ) (𝓡 3) M}

/-- **A brane and a family which presents it have the same chain near the Lagrangian**: up to the
boundary of a chain in a given open cone round the rays, or in the Lagrangian, and of a chain
transverse to the Lagrangian. -/
theorem Presents.exists_eq_add_boundary [T2Space X] [SigmaCompactSpace X]
    {S : SingularBrane σ (𝓡 3) M} (h : B.Presents S) {V : Set (Manifold.CotangentBundle (𝓡 3) M)}
    (hV : IsOpen V) (hV' : IsCone V) (hξ : ∀ m, ⟨m, S.metric.inner m (S.vectorField m)⟩ ∈ V)
    (hξ' : ∀ m, ⟨m, -S.metric.inner m (S.vectorField m)⟩ ∈ V) :
    ∃ (c : locallyFiniteChains B.Chain 4) (b₁ b₂ : locallyFiniteChains X 5),
      Manifold.IsFundamentalChain B.chainOrientation B.chainWeight c ∧
      b₁ ∈ locallyFiniteChainsIn (S.tube.toFun '' {p ∈ S.tube.domain | p.2 = 0 ∨ p ∈ V}) 5 ∧
      (∀ s, b₂.1 s ≠ 0 → SimplexMeets s (range S.map) →
        Manifold.IsTransverseSimplex E (𝓡 3) S.map (SingularSimplex.toMap s)) ∧
      S.chain = locallyFinitePush 4 B.isProperMap_singleChainMap c +
        locallyFiniteBoundary 4 (b₁ + b₂) := by
  have hi := S.isClosedEmbedding_map
  have hF := B.isProperMap_singleChainMap
  have := B.sigmaCompactSpace_chain
  obtain ⟨c, b, t, hc, hb, ht, hS⟩ := h.exists_eq_add_transverse hV hV' hξ hξ'
  obtain ⟨c', b', e, hc', hS'⟩ := h.exists_chain_eq
  -- the two fundamental chains differ by a boundary and a chain whose image lies in `L`
  let _ : ChartedSpace (EuclideanHalfSpace (3 + 1)) B.Chain := B.chainCharts
  have _ : IsManifold (𝓡∂ (3 + 1)) ∞ B.Chain := B.chainManifold
  obtain ⟨D, hD⟩ := hc.exists_sub_boundary_mem (d := 3) hc'
  obtain ⟨e', he'⟩ := exists_locallyFinitePush_eq hi (locallyFinitePush_mem hF (S' := range S.map)
    (fun w hw => by
      obtain ⟨m, rfl⟩ := B.isBoundary.2.2.1.ge hw
      exact ⟨_, h.map_eq ▸ (B.chainMap_boundaryParam () m).symm⟩) hD)
  have key : t = locallyFiniteBoundary 4 (b' + locallyFinitePush 5 hF D - b) +
      locallyFinitePush 4 hi.isProperMap (e + e') := by
    have h1 : locallyFinitePush 4 hi.isProperMap e' = locallyFinitePush 4 hF c' -
        locallyFinitePush 4 hF c - locallyFiniteBoundary 4 (locallyFinitePush 5 hF D) :=
      he'.trans (by rw [map_sub, map_sub, locallyFiniteBoundary_push])
    rw [← sub_eq_iff_eq_add'.2 hS, hS', map_add, h1, map_sub, map_add]
    abel
  have hd := S.isLagrangian.2.1
  have h3 := B.finrank_eq_three
  obtain ⟨b₂, hb₂, hb₂t⟩ := Manifold.exists_transverse_boundary_eq hi S.isLagrangian.1.contMDiff
    (by omega) (by omega) ht key
  refine ⟨c, b, b₂, hc, hb, hb₂, ?_⟩
  rw [hS, map_add, hb₂t, add_assoc]

end BraneFamily

end SkeinsOnBranes
