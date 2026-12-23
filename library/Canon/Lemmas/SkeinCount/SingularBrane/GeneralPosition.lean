/-
The four-chain of a brane in general position.
-/
import Canon.Lemmas.Manifold.TransverseFundamental
import Canon.Lemmas.SkeinCount.SingularBrane

/-!
# The chain of a brane in general position

The four-chain of a family of branes over a point is a map of an oriented manifold with boundary
`L ⊔ L`, transverse to `L` off the boundary.  The manifold has a fundamental chain, with a given
fundamental chain of `L ⊔ L` as its boundary, whose simplices are transverse to `L` unless they lie
near the boundary.

## Main results

* `SkeinsOnBranes.BraneFamily.exists_transverse_fundamentalChain`.
-/

open AlgebraicTopology Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.BraneFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [SigmaCompactSpace X] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {σ : SymplecticForm 𝓘(ℝ, E) X}
  (B : BraneFamily (fun _ : Unit => σ) (𝓡 3) M)

/-- **The chain of a brane in general position.** Every fundamental chain `l` of the two copies of
the Lagrangian is the boundary of a fundamental chain of the domain of the four-chain.  It is the
sum of a chain in a given neighbourhood `O` of the boundary and of a chain off the boundary whose
simplices are transverse to the Lagrangian on all their faces if they meet it. -/
theorem exists_transverse_fundamentalChain {l : locallyFiniteChains (M ⊕ M) 3}
    (hl : Manifold.IsFundamentalChain B.boundaryOrientation 1 l) {j : C(M ⊕ M, B.Chain)}
    (hj : ⇑j = B.boundaryParam) (hjp : IsProperMap j) {O : Set B.Chain} (hO : IsOpen O)
    (hjO : range j ⊆ O) :
    ∃ c₁ ∈ locallyFiniteChainsIn O 4, ∃ c₂ ∈ locallyFiniteChainsIn (range j)ᶜ 4,
      Manifold.IsFundamentalChain B.chainOrientation B.chainWeight (c₁ + c₂) ∧
      locallyFiniteBoundary 3 (c₁ + c₂) = locallyFinitePush 3 hjp l ∧
      ∀ s, c₂.1 s ≠ 0 → SimplexMeets s (B.singleChainMap ⁻¹' range (B.map ())) →
        Manifold.IsTransverseSimplex E (𝓡 3) (B.map ())
          (B.singleChainMap ∘ SingularSimplex.toMap s) := by
  have hF : IsProperMap B.singleChainMap := isProperMap_slice B.isProperMap_chainMap ()
  have : SigmaCompactSpace B.Chain := ⟨⟨fun n => B.singleChainMap ⁻¹' compactCovering X n,
    fun n => hF.isCompact_preimage (isCompact_compactCovering X n), by
      rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]⟩⟩
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  have : SecondCountableTopology M := (B.isLagrangian ()).1.isEmbedding.secondCountableTopology
  let : ChartedSpace (EuclideanHalfSpace (2 + 1 + 1)) B.Chain := B.chainCharts
  have : IsManifold (𝓡∂ (2 + 1 + 1)) ∞ B.Chain := B.chainManifold
  have h1 : ⇑B.chainWeight ∘ j = 1 := funext fun m =>
    (congrArg B.chainWeight (congrFun hj m)).trans (B.chainWeight_boundaryParam m)
  exact Manifold.IsFundamentalChain.exists_transverse (d := 2) (IM := 𝓡 3) (m := B.chainWeight)
    (h1 ▸ hl) (hj ▸ B.contMDiff_boundaryParam) (hj ▸ B.isBoundary) hjp
    (B.contMDiff_chainMap.comp (contMDiff_const.prodMk contMDiff_id))
    (B.isLagrangian ()).1.contMDiff (fun w hw => (B.isTransverseAt_of_subsingleton ()).2 w (hj ▸ hw))
    (isProperMap_slice B.isClosedEmbedding_map.isProperMap ()).isClosedMap.isClosed_range hO hjO

end SkeinsOnBranes.BraneFamily
