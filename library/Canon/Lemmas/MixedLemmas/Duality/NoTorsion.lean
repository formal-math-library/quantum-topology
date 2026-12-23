/-
Homology without torsion, by integral duality.
-/
import Canon.Lemmas.SingularHomology.MayerVietorisSymmetric
import Canon.Lemmas.MixedLemmas.Duality.All
import Canon.Lemmas.MixedLemmas.Duality.ConnectedEnd
import Canon.Lemmas.MixedLemmas.Duality.RelativeCycles

/-!
# Homology without torsion

Let `W` be a compact manifold of dimension `p + 2` whose boundary is path connected and carries the
first homology.  The torsion of the homology of degree `p` is dual to torsion of the cohomology with
compact support of degree two of the interior.  This group has no torsion, as the first homology of
the interior comes from the complements of its compact subsets.

## Main results

* `MixedLemmas.Duality.IsDual.mem_boundariesIn`: the dual cycles of coboundaries bound.
* `MixedLemmas.Duality.eq_zero_of_zsmul_eq_zero`: the homology of degree `p` has no torsion.
-/

open AlgebraicTopology CategoryTheory Set SingularHomology Topology TopManifold

noncomputable section

namespace MixedLemmas.Duality

/-- **The dual cycles of a coboundary with compact support bound.** -/
theorem IsDual.mem_boundariesIn {M : Type} [TopologicalSpace M] [T2Space M] {n p q : ℕ} {W : Set M}
    {α : singularCochain M ℤ (q + 1)} {z : singularChain M p} {O : singularChain M n → M → Prop}
    (hO : IsOrientation O) (hW : IsOpen W) (h : IsDual O W p (q + 1) α z) (hn : p + (q + 1) = n)
    (hα : IsCompactCoboundary W α) : z ∈ boundariesIn W p := by
  obtain ⟨K, hK, hKW, hαK⟩ := hα
  obtain ⟨μ, hμW, hμ⟩ := exists_isOrientedFundamentalChain_mem hO hK hW hKW
  have h1 := h.sub_mem_boundariesIn hO hW hn hK hKW
    (relativeCoboundaries_le_relativeCocycles_of _ _ hαK) hμW hμ
  obtain ⟨η, hη, rfl⟩ := mem_relativeCoboundaries_succ_iff.1 hαK
  have h2 := singularChainBoundary_capChain p q n (by omega) η μ
  rw [capChain_eq_zero_of_mem_relativeCochains hη hμ.1, zero_add] at h2
  have h3 : capChain p (q + 1) n (singularCoboundary ℤ M ℤ q η) μ ∈ boundariesIn W p := by
    have h4 : singularChainBoundary M (p + 1) (capChain (p + 1) q n η μ) ∈ boundariesIn W p :=
      ⟨_, capChain_mem η hμW, rfl⟩
    rw [h2] at h4
    simpa [smul_smul, ← mul_pow] using Submodule.smul_mem _ ((-1 : ℤ) ^ (p + 1)) h4
  simpa using sub_mem h3 h1

/-- **No torsion.**  The homology of degree `p` of a compact manifold of dimension `p + 2` has no
torsion, if the boundary is path connected and carries the first homology. -/
theorem eq_zero_of_zsmul_eq_zero {p : ℕ} {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
    [CompactSpace W] [PathConnectedSpace V] (hW : IsTopologicalManifold (p + 2) W)
    {i : C(V, W)} (hi : IsEmbedding i) (hr : range i = boundary (p + 2) W)
    (hH : Function.Surjective (integralH1.map i))
    {O : singularChain ↥(manifoldInterior (p + 2) W) (p + 2) →
      ↥(manifoldInterior (p + 2) W) → Prop} (hO : IsOrientation O)
    {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)} {r : ℤ} (hr0 : r ≠ 0) (hx : r • x = 0) :
    x = 0 := by
  have := hW.t2Space
  have hD : HasDuality O univ := hasDuality_of_isOpen hO (by omega) isOpen_univ
  have hmem : ∀ {q} (c : singularChain ↥(manifoldInterior (p + 2) W) q),
      c ∈ singularChainsIn _ univ q := fun c =>
    (mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _
  obtain ⟨y, rfl⟩ := (bijective_homologyMap_manifoldInterior hW p).2 x
  have hy : r • y = 0 := (bijective_homologyMap_manifoldInterior hW p).1 (by
    rw [map_zsmul, hx, map_zero])
  obtain ⟨L, hL, -, hker⟩ := FarTopology.Rank.exists_classMap (X := ↥(manifoldInterior (p + 2) W)) p
  obtain ⟨⟨z, hz⟩, rfl⟩ := hL y
  obtain ⟨b, hb⟩ := (hker (r • ⟨z, hz⟩)).1 ((map_zsmul L r _).trans hy)
  obtain ⟨α, hα⟩ := hD.exists_isDual (q := 2) rfl z (hmem z) hz
  have hrα : IsCompactCoboundary univ (r • α) := by
    refine hD.isCompactCoboundary (p := p) rfl ?_
    obtain ⟨K, hK, hKW, hαK, μ, hμW, hμ, w, hw, h⟩ := hα
    refine ⟨K, hK, hKW, Submodule.smul_mem _ r hαK, μ, hμW, hμ, r • w + b, hmem _, ?_⟩
    rw [map_add, map_smul, h, hb, capChain_zsmul_left, sub_zero]
    show r • (_ - z) + r • z = _
    rw [smul_sub, sub_add_cancel]
  obtain ⟨K, hK, -, hαK⟩ := hrα
  obtain ⟨η, hη, hηα⟩ := mem_relativeCoboundaries_succ_iff.1 hαK
  obtain ⟨K', hK', hKK', hc, hsurj⟩ := exists_isCompact_surjective_compl hW hi hr hH hK
  have hα' : IsCompactCoboundary univ α := by
    refine ⟨K', hK', subset_univ _, mem_relativeCoboundaries_of_forall (fun c hc' => ?_) (μ := 0)
      (fun k _ => smul_zero k) fun c hc' => ⟨0, ?_⟩⟩
    · have h1 := linearCombination_singularCoboundary_eq (R := ℤ) 1 η c
      rw [hηα, linearCombination_zsmul_fun,
        linearCombination_eq_zero_of_mem_relativeCochains hη
          (singularChainsIn_mono (compl_subset_compl.2 hKK') _ hc')] at h1
      exact (smul_eq_zero.1 h1).resolve_left hr0
    · rw [smul_zero]
      exact homologousRel_zero_of_surjective (injective_map_zero_of_pathConnectedSpace _ _) hsurj
        hc'
  obtain ⟨w, -, hw⟩ := hα.mem_boundariesIn hO isOpen_univ rfl hα'
  exact (congrArg _ ((hker ⟨z, hz⟩).2 ⟨w, hw⟩)).trans (map_zero _)

end MixedLemmas.Duality
