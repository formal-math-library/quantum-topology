/-
Lagrangian branes with singular four-chains are presented by families over a point.
-/
import Canon.Lemmas.Bordism.ProperFilling.Proofs.Realisation
import Canon.Lemmas.Manifold.LocallyFiniteSum
import Canon.Lemmas.SkeinCount.SingularBrane.Family
import Canon.Lemmas.Topology.ProperNeighbourhood
import Canon.Manifold.Orientation.Sum

/-!
# Every singular four-chain is presented by a manifold

The four-chain of a Lagrangian brane may be any singular chain `C` with `∂C = 2L` that is `Δ_{±ξ}`
near `L`, up to a chain transverse to `L`.  A map of an oriented manifold with boundary two copies
of `L` has the same class, and it is the chain of a `SkeinsOnBranes.BraneFamily` over a point.

## Main results

* `SkeinsOnBranes.SingularBrane.exists_presents`: the family.
-/

open AlgebraicTopology Set
open scoped Manifold ContDiff

namespace SkeinsOnBranes.SingularBrane

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [T2Space X] [SigmaCompactSpace X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- **Every Lagrangian brane with a singular four-chain is presented by a family over a point**,
whose four-chain is a map of an oriented manifold. -/
theorem exists_presents (S : SingularBrane σ (𝓡 3) M) :
    ∃ B : BraneFamily (fun _ : Unit => σ) (𝓡 3) M, B.Presents S := by
  have : T2Space M := S.isClosedEmbedding_map.t2Space
  have : SigmaCompactSpace M := S.isClosedEmbedding_map.sigmaCompactSpace
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  obtain ⟨l, -, -, -, hl, -, -, -, -, -, hC⟩ := S.exists_eq_add
  let o := S.orientation
  let oN : Manifold.Orientation (𝓡 3) (M ⊕ M) := o.sum o
  have hi := S.isClosedEmbedding_map.isProperMap
  have hs : IsProperMap (Sum.elim S.map S.map) := isProperMap_sumElim hi hi
  let f : C(M ⊕ M, X) := ⟨Sum.elim S.map S.map, hs.continuous⟩
  have hf : IsProperMap f := hs
  let y := locallyFinitePush 3 (Manifold.isProperMap_sumInl M M) l +
    locallyFinitePush 3 (Manifold.isProperMap_sumInr M M) l
  have hy : Manifold.IsFundamentalChain oN 1 y := Manifold.IsFundamentalChain.sum (by simp)
    (Manifold.Orientation.preserves_inl o o) (Manifold.Orientation.preserves_inr o o) hl hl
  have hb : locallyFiniteBoundary 3 S.chain = locallyFinitePush 3 hf y := by
    rw [hC, map_add, ← locallyFinitePush_comp 3 _ hf hi rfl, ← locallyFinitePush_comp 3 _ hf hi rfl,
      two_smul]
  obtain ⟨W, _, _, _, _, _, oW, j, F, hF, w, e, hj, hjW, hFj, hw, he⟩ :=
    BordismB.exists_properRealisation (m := 1) le_rfl oN hf hy hb
  obtain ⟨B, c, b, e', h₁, h₂, h₃, h₄, hc, h⟩ := exists_braneFamily S.isClosedEmbedding_map
    S.isLagrangian o S.metric S.contMDiff_vectorField S.transverse_vectorField S.tube
    (Manifold.Orientation.preserves_inl o o) (Manifold.Orientation.preserves_inr o o) hj hjW hF
    (fun m => (hFj m).trans (by cases m <;> rfl)) hw
  refine ⟨B, h₁, h₂, h₃, h₄, c, b - e, e', hc, ?_⟩
  rw [map_sub, he, h]
  abel

end SkeinsOnBranes.SingularBrane
