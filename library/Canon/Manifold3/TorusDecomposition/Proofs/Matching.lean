/-
Two least decompositions with disjoint tori have a pair of parallel tori.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.CommonCollar
import Canon.Manifold3.TorusDecomposition.Proofs.NotParallel
import Canon.Manifold3.TorusDecomposition.Proofs.Parallel
import Canon.Manifold3.TorusDecomposition.Proofs.PieceOfCollar
import Canon.Manifold3.TorusDecomposition.Proofs.RemoveTorus
import Canon.Manifold3.TorusDecomposition.Proofs.SideSlope

/-!
# A matching step for two decompositions with the fewest tori

Let two decompositions with the fewest tori, not equal, have all their tori pairwise disjoint or
equal.  Then a torus of one and a torus of the other, neither in common, bound a product that
misses all the other tori.  Otherwise a torus of the second one would lie in a Seifert piece of
the first, its two sides would have fibrations with the slope of that fibre, and it could be left
out.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_matching_step`
-/

noncomputable section

open Set Function Topology Manifold3
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.TorusUniqueness

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

/-- Without parallel tori a torus of the second decomposition that is not one of the first could
be left out. -/
theorem exists_isParallelBy_of_minimal (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    {𝒯 𝒯' : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (h' : IsTorusDecomposition (𝓡∂ 3) 𝒯') (hne : 𝒯.Nonempty)
    (hleast' : ∀ 𝒮 ⊂ 𝒯', ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮)
    (hd : (𝒯 ∪ 𝒯').PairwiseDisjoint id) {T : Set M} (hT : T ∈ 𝒯') (hT' : T ∉ 𝒯)
    {c : ↥(⋃₀ (𝒯 ∪ 𝒯')) × ℝ → M} (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x)
    (hint : range c ⊆ (𝓡∂ 3).interior M) :
    ∃ A G W, A ∈ 𝒯 ∪ 𝒯' ∧ ((G ∈ 𝒯 ∪ 𝒯' ∧ G ≠ A) ∨
      ∃ x ∈ (𝓡∂ 3).boundary M, G = connectedComponentIn ((𝓡∂ 3).boundary M) x) ∧
        IsParallelBy A G W := by
  by_contra hno
  have hnp : ∀ (A G W : Set M), A ∈ 𝒯 ∪ 𝒯' → ((G ∈ 𝒯 ∪ 𝒯' ∧ G ≠ A) ∨
      ∃ x ∈ (𝓡∂ 3).boundary M, G = connectedComponentIn ((𝓡∂ 3).boundary M) x) →
        ¬ IsParallelBy A G W := fun A G W hA hG hW => hno ⟨A, G, W, hA, hG, hW⟩
  have hfin : (𝒯 ∪ 𝒯').Finite := (TorusFamily.finite h).union (TorusFamily.finite h')
  have hinc : ∀ F ∈ 𝒯 ∪ 𝒯', IsIncompressibleTorus (𝓡∂ 3) F := fun F hF => hF.elim
    (TorusFamily.isIncompressibleTorus_of_mem h) (TorusFamily.isIncompressibleTorus_of_mem h')
  have hcomp : ∀ F ∈ 𝒯 ∪ 𝒯', IsCompact F := fun F hF => TorusFamily.isCompact (hinc F hF)
  have hsub : 𝒯 ⊆ 𝒯 ∪ 𝒯' := subset_union_left
  have hsub' : 𝒯' ⊆ 𝒯 ∪ 𝒯' := subset_union_right
  have hc₁ : IsOpenEmbedding (collarOf hsub c) :=
    isOpenEmbedding_collar_restrict hc (sUnion_mono hsub)
      (isOpen_preimage_sUnion_subfamily hfin hd hcomp hsub)
  have hc₂ : IsOpenEmbedding (collarOf hsub' c) :=
    isOpenEmbedding_collar_restrict hc (sUnion_mono hsub')
      (isOpen_preimage_sUnion_subfamily hfin hd hcomp hsub')
  have hint₁ : range (collarOf hsub c) ⊆ (𝓡∂ 3).interior M :=
    (range_comp_subset_range _ c).trans hint
  obtain ⟨p, hp⟩ := (TorusFamily.isConnected (hinc T (.inr hT))).nonempty
  let x : ↥(⋃₀ (𝒯 ∪ 𝒯')) := ⟨p, T, .inr hT, hp⟩
  -- the torus lies in a Seifert piece of the first family
  have hp₁ : p ∈ cutSet (collarOf hsub c) := by
    rintro ⟨q, -, he⟩
    obtain ⟨R, hR, hqR⟩ := q.1.2
    have e : (q.1 : M) = p := congrArg (fun v : ↥(⋃₀ (𝒯 ∪ 𝒯')) × ℝ => (v.1 : M))
      (hc.injective (he.trans (h0 x).symm))
    exact disjoint_left.1 (hd (.inl hR) (.inr hT) fun e' => hT' (e' ▸ hR)) hqR (e ▸ hp)
  obtain ⟨hYb, hYSA⟩ := borderedPiece_of_collar hM hirr h hne hc₁ (fun q => h0 _) hint₁ hp₁
  obtain ⟨hline, hinner⟩ := isInnerTorus_preimage_piece hfin hd hinc hc hsub h0 hint (.inr hT) hT'
    (y := p) ⟨p, hp, mem_connectedComponentIn hp₁⟩
  obtain ⟨S⟩ : Nonempty (SeifertFibration
      ↥(connectedComponentIn (cutSet (collarOf hsub c)) p)) := by
    refine hYSA.resolve_right fun hA => ?_
    obtain ⟨z, hz, W, hW⟩ := hYb.isGeomAtoroidal hA _ hinner
    obtain ⟨G, W', hG, hW'⟩ := exists_isParallelBy_of_piece (TorusFamily.finite h)
      (TorusFamily.pairwiseDisjoint h) (fun R => TorusFamily.isIncompressibleTorus_of_mem h)
      hc₁ (fun v => h0 _) hint₁ hp₁
      (fun v hv => hline ⟨(⟨v, T, .inr hT, hv⟩, 0), hv, h0 _⟩) hz hW
    exact hnp T G W' (.inr hT) (hG.imp (fun hG' => ⟨.inl hG', fun e => hT' (e ▸ hG')⟩) id) hW'
  have hY := hYb.isToralPiece_of_seifertFibration S
  -- its fibre gives a loop on the torus
  obtain ⟨hQY, a, γ, -, hγi, hγ, hγT, hfa⟩ := exists_fibre_annulus hM hirr hfin hd hinc hc
    h0 hint hsub hY S (.inr hT) hT' x hp (mem_connectedComponentIn hp₁) (s := 1) (.inl rfl)
  have hfl : ∀ l : C(Circle, ↥(connectedComponentIn (cutSet (collarOf hsub c)) p)),
      (∀ z, (l z : M) = γ z) → IsFibreLike S l := fun l hl =>
    hfa.of_homotopic S (homotopic_collar hc.continuous γ (fun z t => hline ⟨(γ z, t), hγT z, rfl⟩)
      _ l hγ fun z => (hl z).trans (h0 _).symm)
  have hγp : (γ 1 : M) ∈ connectedComponentIn (cutSet (collarOf hsub c)) p :=
    hline ⟨(γ 1, 0), hγT 1, h0 _⟩
  let incl : ↥(⋃₀ 𝒯') → ↥(⋃₀ (𝒯 ∪ 𝒯')) := inclusion (sUnion_mono hsub')
  let γ' : C(Circle, ↥(⋃₀ 𝒯')) := ⟨fun z => ⟨γ z, T, hT, hγT z⟩,
    (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  have hdec : IsTorusDecomposition (𝓡∂ 3) (𝒯' \ {T}) := by
    refine isTorusDecomposition_sdiff_of_hasSlope hM h' hT hc₂ (fun q => h0 _) γ' hγT
      fun s hs => ?_
    exact exists_hasSlope_beside hM hirr h h' hsub hsub' subset_rfl hd hc h0 hint hnp hne hT
      hT' γ hγi hγT hp₁ hγp S hfl hs
  exact hleast' _ (sdiff_singleton_ssubset.2 hT) hdec

/-- **A matching step**: a torus of one minimal decomposition and one of another,
neither in common, bound a product that misses the other tori. -/
theorem exists_matching_step (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    {𝒯 𝒯' : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (h' : IsTorusDecomposition (𝓡∂ 3) 𝒯')
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮)
    (hleast' : ∀ 𝒮 ⊂ 𝒯', ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮)
    (hne : 𝒯 ≠ 𝒯') (hd : Disjoint (⋃₀ (𝒯 \ 𝒯')) (⋃₀ 𝒯')) :
    ∃ T ∈ 𝒯 \ 𝒯', ∃ T' ∈ 𝒯' \ 𝒯, ∃ W, IsParallelBy T' T W ∧
      W ⊆ (𝓡∂ 3).interior M ∧ Disjoint W (⋃₀ ((𝒯 ∪ 𝒯') \ {T, T'})) := by
  have hfin := TorusFamily.finite h
  have hfin' := TorusFamily.finite h'
  obtain ⟨T₀, hT₀, hT₀'⟩ : ∃ T, T ∈ 𝒯' ∧ T ∉ 𝒯 := by
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    exact hleast _ (ssubset_iff_subset_ne.2 ⟨hno, Ne.symm hne⟩) h'
  have hne₁ : 𝒯.Nonempty := nonempty_iff_ne_empty.2 fun e =>
    hleast' _ (e ▸ empty_ssubset.2 ⟨T₀, hT₀⟩) h
  have hd' : (𝒯 ∪ 𝒯').PairwiseDisjoint id := by
    intro A hA B hB hAB
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · exact TorusFamily.pairwiseDisjoint h hA hB hAB
    · by_cases hA' : A ∈ 𝒯'
      · exact TorusFamily.pairwiseDisjoint h' hA' hB hAB
      · exact hd.mono (subset_sUnion_of_mem (show A ∈ 𝒯 \ 𝒯' from ⟨hA, hA'⟩))
          (subset_sUnion_of_mem hB)
    · by_cases hB' : B ∈ 𝒯'
      · exact TorusFamily.pairwiseDisjoint h' hA hB' hAB
      · exact (hd.mono (subset_sUnion_of_mem (show B ∈ 𝒯 \ 𝒯' from ⟨hB, hB'⟩))
          (subset_sUnion_of_mem hA)).symm
    · exact TorusFamily.pairwiseDisjoint h' hA hB hAB
  obtain ⟨c, hc, h0, hint⟩ := exists_common_collar h h' hd'
  obtain ⟨A, G₀, W₀, hA, hG₀, hW₀⟩ :=
    exists_isParallelBy_of_minimal hM hirr h h' hne₁ hleast' hd' hT₀ hT₀' hc h0 hint
  have hinc : ∀ F ∈ 𝒯 ∪ 𝒯', IsIncompressibleTorus (𝓡∂ 3) F := fun F hF => hF.elim
    (TorusFamily.isIncompressibleTorus_of_mem h) (TorusFamily.isIncompressibleTorus_of_mem h')
  obtain ⟨G, W, hG, hW, -, hfree⟩ := exists_isParallelBy_innermost (hfin.union hfin') hd' hinc
    ⟨c, hc, h0⟩ hA hG₀ hW₀
  -- two tori of one family, or a torus and the boundary, are not parallel
  obtain ⟨hG, hGA⟩ := hG.resolve_right fun hGb => hA.elim
    (fun hA' => not_isParallelBy_of_minimal h hleast hA' (.inr hGb) hW)
    fun hA' => not_isParallelBy_of_minimal h' hleast' hA' (.inr hGb) hW
  have h1 : ¬ (A ∈ 𝒯 ∧ G ∈ 𝒯) := fun ⟨a, g⟩ =>
    not_isParallelBy_of_minimal h hleast a (.inl ⟨g, hGA⟩) hW
  have h2 : ¬ (A ∈ 𝒯' ∧ G ∈ 𝒯') := fun ⟨a, g⟩ =>
    not_isParallelBy_of_minimal h' hleast' a (.inl ⟨g, hGA⟩) hW
  have hWint : W ⊆ (𝓡∂ 3).interior M := by
    have hbd' : Canon.manifoldBoundary 3 M = (𝓡∂ 3).boundary M :=
      Canon.manifoldBoundary_eq_boundary
    have hi : ∀ F ∈ 𝒯 ∪ 𝒯', F ⊆ Canon.manifoldInterior 3 M := fun F hF v hv => not_not.1
      fun hb => disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary
        (hF.elim (TorusFamily.subset_interior_of_mem h)
          (TorusFamily.subset_interior_of_mem h') hv) (hbd'.subset hb)
    intro v hv
    have hv' := hW.subset_manifoldInterior Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
      (hi A hA) (hi G hG) hv
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ← hbd']
    exact fun hb => hb hv'
  have hdis : Disjoint W (⋃₀ ((𝒯 ∪ 𝒯') \ {A, G})) := disjoint_sUnion_right.2 fun F hF =>
    (hfree F hF.1 (fun e => hF.2 (.inl e)) fun e => hF.2 (.inr e)).symm
  rcases hA with hA | hA
  · have hG' : G ∈ 𝒯' := hG.resolve_left fun g => h1 ⟨hA, g⟩
    exact ⟨A, ⟨hA, fun a => h2 ⟨a, hG'⟩⟩, G, ⟨hG', fun g => h1 ⟨hA, g⟩⟩, W, hW.symm, hWint, hdis⟩
  · have hG' : G ∈ 𝒯 := hG.resolve_right fun g => h2 ⟨hA, g⟩
    exact ⟨G, ⟨hG', fun g => h2 ⟨hA, g⟩⟩, A, ⟨hA, fun a => h1 ⟨a, hG'⟩⟩, W, hW, hWint,
      by rwa [pair_comm] at hdis⟩

end NormalSurfaces.TorusUniqueness

end
