/-
Cocycles with compact support pushed along open embeddings.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Duality.SmallCochains

/-!
# Pushed cocycles

A cocycle of a space `P` with compact support extends along every open embedding of `P` in a
Hausdorff space to a cocycle with compact support in the image.

## Main results

* `FarTopology.CG.exists_pushedCochain`, `FarTopology.CG.exists_pushedCocycle`: the extension.
* `FarTopology.CG.exists_isCompact_mem_singularChainsIn`: chains are carried by compact sets.
-/

open AlgebraicTopology Set Topology CategoryTheory Simplicial Opposite

noncomputable section

namespace FarTopology.CG

variable {X : Type} [TopologicalSpace X] [T2Space X] {k : ℕ} {P : Type} [TopologicalSpace P]

/-- A cocycle vanishing off a compact set extends along an open embedding, in any coefficients. -/
theorem exists_pushedCochain {R : Type} [CommRing R] {ν : C(P, X)} (hν : IsOpenEmbedding ν)
    {A : Set P} (hA : IsCompact A) {τ : singularCochain P R k}
    (hτ : singularCoboundary R P R k τ = 0) (hτA : IsVanishingOn τ Aᶜ) :
    ∃ φ : singularCochain X R k, singularCoboundary R X R k φ = 0 ∧
      IsVanishingOn φ (ν '' A)ᶜ ∧ ∀ σ, φ (singularSimplexMap k ν σ) = τ σ := by
  classical
  let φ₀ : singularCochain X R k := Function.extend (singularSimplexMap k ν) τ 0
  have hinj := singularSimplexMap_injective k hν.injective
  have h₀ : ∀ σ, φ₀ (singularSimplexMap k ν σ) = τ σ := fun σ => hinj.extend_apply τ 0 σ
  have hV₀ : IsVanishingOn φ₀ (ν '' A)ᶜ := fun σ hσ => by
    by_cases h : ∃ σ', singularSimplexMap k ν σ' = σ
    · obtain ⟨σ', rfl⟩ := h
      rw [h₀]
      refine hτA σ' fun t ht => hσ t ?_
      rw [toMap_singularSimplexMap]
      exact ⟨_, ht, rfl⟩
    · exact Function.extend_apply' _ _ _ h
  have hU₀ : IsVanishingOn (singularCoboundary R X R k φ₀) (range ν) := by
    intro σ hσ
    obtain ⟨c, hc⟩ := exists_singularChainPush_eq_of_isEmbedding hν.isEmbedding
      (single_mem_singularChainsIn_of_forall_mem σ hσ 1)
    have h1 : singularCochainMap R R k ν φ₀ = τ := funext h₀
    have h2 := congrArg (singularCoboundary R P R k) h1
    rw [hτ, ← singularCochainMap_singularCoboundary] at h2
    have h3 := linearCombination_singularCochainMap_eq (R := R) (k + 1) ν
      (singularCoboundary R X R k φ₀) c
    rw [h2, hc, Finsupp.linearCombination_single, one_smul] at h3
    rw [← h3]
    simp
  obtain ⟨φ, hφd, hφU, hφV⟩ := exists_isVanishingOn_coboundary_union (R := R) hν.isOpen_range
    (hA.image ν.continuous).isClosed.isOpen_compl φ₀ hU₀ (hV₀.singularCoboundary R)
  refine ⟨φ, funext fun σ => hφd σ fun t => ?_, fun σ hσ => ?_, fun σ => ?_⟩
  · by_cases h : SingularSimplex.toMap σ t ∈ ν '' A
    exacts [Or.inl (image_subset_range _ _ h), Or.inr h]
  · have h := hφV σ hσ
    rwa [Pi.sub_apply, hV₀ σ hσ, sub_zero] at h
  · have h := hφU (singularSimplexMap k ν σ) fun t => by
      rw [toMap_singularSimplexMap]
      exact mem_range_self _
    rwa [Pi.sub_apply, h₀, sub_eq_zero] at h

/-- **A cocycle with compact support extends along an open embedding.** -/
theorem exists_pushedCocycle {ν : C(P, X)} (hν : IsOpenEmbedding ν) {A : Set P} (hA : IsCompact A)
    {τ : singularCochain P ℚ k} (hτ : singularCoboundary ℚ P ℚ k τ = 0)
    (hτA : IsVanishingOn τ Aᶜ) :
    ∃ φ ∈ compactSupportCocycles (range ν) k, IsVanishingOn φ (ν '' A)ᶜ ∧
      ∀ σ, φ (singularSimplexMap k ν σ) = τ σ :=
  have ⟨φ, hφ, hφA, hφv⟩ := exists_pushedCochain hν hA hτ hτA
  ⟨φ, ⟨⟨ν '' A, hA.image ν.continuous, image_subset_range _ _, hφA⟩, hφ⟩, hφA, hφv⟩

omit [T2Space X] in
/-- A chain is carried by a compact set. -/
theorem exists_isCompact_mem_singularChainsIn {n : ℕ} (z : singularChain X n) :
    ∃ L : Set X, IsCompact L ∧ z ∈ singularChainsIn X L n :=
  ⟨⋃ σ ∈ z.support, range (SingularSimplex.toMap σ),
    z.support.finite_toSet.isCompact_biUnion fun σ _ =>
      isCompact_range (SingularSimplex.toMap σ).continuous,
    (mem_singularChainsIn_iff z).2 fun _ hσ t => mem_biUnion hσ (mem_range_self t)⟩

end FarTopology.CG
