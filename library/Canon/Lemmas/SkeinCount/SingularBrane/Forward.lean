/-
A family of branes over a point presents a Lagrangian brane with a singular four-chain.
-/
import Canon.Lemmas.Manifold.LocallyFiniteSum
import Canon.Lemmas.SkeinCount.SingularBrane.GeneralPosition
import Canon.Lemmas.SkeinCount.SingularBrane.RayChain

/-!
# The Lagrangian brane of a family over a point

Every brane `(L, ξ, g, C)` whose four-chain is a map of an oriented manifold with multiplicities is
one with a singular four-chain `Δ_{±ξ} + T` in the same class, where `T` is transverse to `L`.

The chain of the manifold and the chains of the rays have the same boundary near `L`.  So their
difference has its boundary off `L`, and is made transverse to `L` in its class.

## Main results

* `SkeinsOnBranes.BraneFamily.exists_presents`.
-/

open AlgebraicTopology Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.BraneFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X} (B : BraneFamily (fun _ : Unit => σ) (𝓡 3) M)

/-- The Lagrangian of a family over a point, as a continuous map. -/
def singleMap : C(M, X) :=
  ⟨B.map (), (B.isLagrangian ()).1.isEmbedding.continuous⟩

/-- The Lagrangian is closed. -/
theorem isClosedEmbedding_singleMap : Topology.IsClosedEmbedding B.singleMap :=
  ⟨(B.isLagrangian ()).1.isEmbedding,
    (isProperMap_slice B.isClosedEmbedding_map.isProperMap ()).isClosedMap.isClosed_range⟩

/-- **A family of branes over a point presents a Lagrangian brane** with a singular four-chain, in
every identification of a neighbourhood of the Lagrangian with one of the zero section. -/
theorem exists_presents [T2Space X] [SigmaCompactSpace X] (T : CotangentTube σ (𝓡 3) (B.map ())) :
    ∃ S : SingularBrane σ (𝓡 3) M, B.Presents S ∧ S.tube.toFun = T.toFun ∧
      S.tube.domain = T.domain := by
  have hi := B.isClosedEmbedding_singleMap
  have : T2Space M := hi.isEmbedding.t2Space
  have : SigmaCompactSpace M := hi.sigmaCompactSpace
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hF : IsProperMap B.singleChainMap := isProperMap_slice B.isProperMap_chainMap ()
  have hξ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m : M =>
      (⟨m, B.vectorField () m⟩ : TangentBundle (𝓡 3) M) :=
    B.contMDiff_vectorField.comp (contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓡 3)
      (𝓘(ℝ, Unit).prod (𝓡 3)) ∞ fun m : M => ((), m))
  obtain ⟨l, hl⟩ := Manifold.exists_isFundamentalChain (k := 2) (by simp) B.orientation
  obtain ⟨d₁, d₂, hd₁, hd₂, hd⟩ := exists_rayChains (σ := σ) hi T (B.metric ()) hξ
    (B.isTransverseAt_of_subsingleton ()).1 hl.boundary_eq_zero
  -- a fundamental chain whose boundary is the two copies of `l`
  let j : C(M ⊕ M, B.Chain) := ⟨B.boundaryParam, B.contMDiff_boundaryParam.continuous⟩
  have hj : IsProperMap j := Topology.IsClosedEmbedding.isProperMap ⟨B.isBoundary.2.1,
    B.isBoundary.2.2.1 ▸ ModelWithCorners.isClosed_boundary (n := ∞) (by simp)⟩
  obtain ⟨c₁, -, c₂, -, hc, hcl, -⟩ := B.exists_transverse_fundamentalChain (hl.sum (by simp)
    B.preserves_inl B.preserves_inr hl) (j := j) rfl hj isOpen_univ (subset_univ _)
  have hside {f : C(M, M ⊕ M)} (hf : IsProperMap f) (h : ∀ m, Sum.elim id id (f m) = m) :
      locallyFinitePush 3 hF (locallyFinitePush 3 hj (locallyFinitePush 3 hf l)) =
        locallyFinitePush 3 hi.isProperMap l := by
    rw [← locallyFinitePush_comp 3 hf hj (gf := j.comp f) (hj.comp hf) rfl,
      ← locallyFinitePush_comp 3 _ hF hi.isProperMap]
    exact ContinuousMap.ext fun m =>
      ((B.chainMap_boundaryParam () (f m)).trans (congrArg _ (h m))).symm
  have hc' : locallyFiniteBoundary 3 (locallyFinitePush 4 hF (c₁ + c₂)) =
      2 • locallyFinitePush 3 hi.isProperMap l := by
    rw [locallyFiniteBoundary_push, hcl, map_add, map_add, hside _ fun _ => rfl,
      hside _ fun _ => rfl, two_smul]
  -- what is left of the chain when the rays are taken away
  have ht : locallyFiniteBoundary 3 (locallyFinitePush 4 hF (c₁ + c₂) - (d₁ + d₂)) =
      -(locallyFiniteBoundary 3 (d₁ + d₂) - 2 • locallyFinitePush 3 hi.isProperMap l) := by
    rw [map_sub, hc', neg_sub]
  obtain ⟨t, b, -, htt, htb, hb⟩ := Manifold.exists_transverse_locallyFiniteChain (E := E)
    (B.isLagrangian ()).1.contMDiff hi.isClosed_range isOpen_univ
    (c := locallyFinitePush 4 hF (c₁ + c₂) - (d₁ + d₂)) (fun _ _ _ => mem_univ _)
    fun s hs ⟨p, hp⟩ => ((ht ▸ neg_mem hd :
      locallyFiniteBoundary 3 (locallyFinitePush 4 hF (c₁ + c₂) - (d₁ + d₂)) ∈
        locallyFiniteChainsIn (range B.singleMap)ᶜ 3) s hs p hp).elim
  refine ⟨{ map := B.singleMap
            isClosedEmbedding_map := hi
            isLagrangian := B.isLagrangian ()
            orientation := B.orientation
            metric := B.metric ()
            vectorField := B.vectorField ()
            contMDiff_vectorField := hξ
            transverse_vectorField := (B.isTransverseAt_of_subsingleton ()).1
            tube := T
            chain := d₁ + d₂ + t
            exists_eq_add := ⟨l, d₁, d₂, t, hl, hd₁, hd₂, hd, htt, rfl, by
              rw [map_add, htb, ht]
              abel⟩ }, ⟨rfl, rfl, rfl, rfl, c₁ + c₂, b, 0, hc, ?_⟩, rfl, rfl⟩
  rw [map_zero, hb]
  change d₁ + d₂ + t = _
  abel

end SkeinsOnBranes.BraneFamily
