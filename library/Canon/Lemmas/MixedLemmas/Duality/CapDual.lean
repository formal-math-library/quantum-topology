/-
Dual cycles of cocycles with compact support.
-/
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.MixedLemmas.Duality.Basic

/-!
# Dual cycles

The relation between a cocycle with compact support and its dual cycles does not depend on the
fundamental chain, is additive, and passes to larger sets.

## Main results

* `MixedLemmas.Duality.IsDual.sub_mem_boundariesIn`: any fundamental chain gives the dual cycle.
* `MixedLemmas.Duality.IsDual.add`, `MixedLemmas.Duality.IsDual.neg`,
  `MixedLemmas.Duality.IsDual.mono`.
-/

open AlgebraicTopology CategoryTheory Set

noncomputable section

namespace MixedLemmas.Duality

variable {M : Type} [TopologicalSpace M] {n p q : ℕ} {W W' K K' : Set M}
  {α β : singularCochain M ℤ q} {z z' : singularChain M p} {O : singularChain M n → M → Prop}

/-- Boundaries in `W` are boundaries in every larger set. -/
theorem boundariesIn_mono (h : W ⊆ W') : boundariesIn W p ≤ boundariesIn W' p :=
  Submodule.map_mono (singularChainsIn_mono h _)

/-- The boundary of a chain carried by `W` is carried by `W`, in positive degrees. -/
theorem singularChainBoundary_mem {c : singularChain M (p + 1)}
    (hc : c ∈ singularChainsIn M W (p + 1)) :
    singularChainBoundary M (p + 1) c ∈ singularChainsIn M W p :=
  singularChainBoundary_mem_singularChainsIn (n := p + 1) hc

/-- The cap product with a chain carried by `W` is carried by `W`. -/
theorem capChain_mem (α : singularCochain M ℤ q) {c : singularChain M n}
    (hc : c ∈ singularChainsIn M W n) : capChain p q n α c ∈ singularChainsIn M W p := by
  rw [capChain, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun σ hσ => Submodule.smul_mem _ _ ?_
  refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) _
  rw [SingularSimplex.toMap_map_op_apply]
  exact (mem_singularChainsIn_iff c).1 hc σ hσ _

/-- A relative cocycle is one for every larger support. -/
theorem relativeCocycles_compl_mono (h : K ⊆ K') :
    relativeCocycles ℤ M ℤ Kᶜ q ≤ relativeCocycles ℤ M ℤ K'ᶜ q :=
  inf_le_inf_right _ (relativeCochains_le_of_subset (compl_subset_compl.2 h) q)

/-! ### Coboundaries with compact support -/

/-- A coboundary with compact support in `W` is one in every larger set. -/
theorem IsCompactCoboundary.mono (h : IsCompactCoboundary W α) (hW : W ⊆ W') :
    IsCompactCoboundary W' α := by
  obtain ⟨K, hK, hKW, hα⟩ := h
  exact ⟨K, hK, hKW.trans hW, hα⟩

/-- The sum of two coboundaries with compact support is one. -/
theorem IsCompactCoboundary.add (h : IsCompactCoboundary W α) (h' : IsCompactCoboundary W β) :
    IsCompactCoboundary W (α + β) := by
  obtain ⟨K, hK, hKW, hα⟩ := h
  obtain ⟨K', hK', hKW', hβ⟩ := h'
  refine ⟨K ∪ K', hK.union hK', union_subset hKW hKW', ?_⟩
  rw [mem_relativeCoboundaries_iff] at hα hβ ⊢
  obtain ⟨η, hη, rfl⟩ := hα
  obtain ⟨θ, hθ, rfl⟩ := hβ
  refine ⟨η + θ, Submodule.add_mem _
    (relativeCochains_le_of_subset (compl_subset_compl.2 subset_union_left) _ hη)
    (relativeCochains_le_of_subset (compl_subset_compl.2 subset_union_right) _ hθ), map_add _ _ _⟩

/-! ### Dual cycles -/

/-- A dual cycle in `W` is dual in every larger set. -/
theorem IsDual.mono (h : IsDual O W p q α z) (hW : W ⊆ W') : IsDual O W' p q α z := by
  obtain ⟨K, hK, hKW, hα, μ, hμW, hμ, hz⟩ := h
  exact ⟨K, hK, hKW.trans hW, hα, μ, singularChainsIn_mono hW _ hμW, hμ, boundariesIn_mono hW hz⟩

/-- A cycle homologous to a dual cycle is dual. -/
theorem IsDual.of_sub_mem (h : IsDual O W p q α z) (hz : z - z' ∈ boundariesIn W p) :
    IsDual O W p q α z' := by
  obtain ⟨K, hK, hKW, hα, μ, hμW, hμ, hz'⟩ := h
  exact ⟨K, hK, hKW, hα, μ, hμW, hμ, by simpa using Submodule.add_mem _ hz' hz⟩

/-- Minus a dual cycle is dual to minus the cocycle. -/
theorem IsDual.neg (h : IsDual O W p q α z) : IsDual O W p q (-α) (-z) := by
  obtain ⟨K, hK, hKW, hα, μ, hμW, hμ, hz⟩ := h
  refine ⟨K, hK, hKW, Submodule.neg_mem _ hα, μ, hμW, hμ, ?_⟩
  rw [capChain_neg_left, ← neg_sub_neg, neg_neg, neg_neg]
  simpa using Submodule.neg_mem _ hz

variable [T2Space M] (hO : IsOrientation O) (hW : IsOpen W)

include hO hW

/-- The cap products of a cocycle with two fundamental chains of its support are homologous. -/
theorem capChain_sub_mem_boundariesIn (hpq : p + q = n) (hK : IsCompact K) (hKW : K ⊆ W)
    (hα : α ∈ relativeCocycles ℤ M ℤ Kᶜ q) {μ μ' : singularChain M n}
    (hμW : μ ∈ singularChainsIn M W n) (hμ : IsOrientedFundamentalChain O K μ)
    (hμW' : μ' ∈ singularChainsIn M W n) (hμ' : IsOrientedFundamentalChain O K μ') :
    capChain p q n α μ - capChain p q n α μ' ∈ boundariesIn W p := by
  obtain ⟨w, hw, u, hu, h⟩ := hμ.exists_boundary_eq_of_mem hO hK hW hKW hμ' hμW hμW'
  refine ⟨capChain (p + 1) q (n + 1) α w, capChain_mem α hw, ?_⟩
  refine (capChain_singularChainBoundary p q (n + 1) (by omega) α hα.2 w).symm.trans ?_
  change capChain p q n α (singularChainBoundary M (n + 1) w) = _
  rw [h, map_sub, map_sub, capChain_eq_zero_of_mem_relativeCochains hα.1
    (singularChainsIn_mono inter_subset_right _ hu), sub_zero]

/-- **Any fundamental chain gives the dual cycle.** -/
theorem IsDual.sub_mem_boundariesIn (h : IsDual O W p q α z) (hpq : p + q = n) (hK : IsCompact K)
    (hKW : K ⊆ W) (hα : α ∈ relativeCocycles ℤ M ℤ Kᶜ q) {μ : singularChain M n}
    (hμW : μ ∈ singularChainsIn M W n) (hμ : IsOrientedFundamentalChain O K μ) :
    capChain p q n α μ - z ∈ boundariesIn W p := by
  obtain ⟨L, hL, hLW, hαL, ν, hνW, hν, hz⟩ := h
  obtain ⟨κ, hκW, hκ⟩ := exists_isOrientedFundamentalChain_mem hO (hK.union hL) hW
    (union_subset hKW hLW)
  have h1 := capChain_sub_mem_boundariesIn hO hW hpq hK hKW hα hμW hμ hκW
    (hκ.mono subset_union_left)
  have h2 := capChain_sub_mem_boundariesIn hO hW hpq hL hLW hαL hκW (hκ.mono subset_union_right)
    hνW hν
  have h3 := Submodule.add_mem _ (Submodule.add_mem _ h1 h2) hz
  rwa [sub_add_sub_cancel, sub_add_sub_cancel] at h3

/-- **Dual cycles add up**: the sum of two dual cycles is dual to the sum of the cocycles. -/
theorem IsDual.add (h : IsDual O W p q α z) (h' : IsDual O W p q β z') (hpq : p + q = n) :
    IsDual O W p q (α + β) (z + z') := by
  obtain ⟨K, hK, hKW, hα, -⟩ := id h
  obtain ⟨K', hK', hKW', hβ, -⟩ := id h'
  obtain ⟨μ, hμW, hμ⟩ := exists_isOrientedFundamentalChain_mem hO (hK.union hK') hW
    (union_subset hKW hKW')
  have hα := relativeCocycles_compl_mono (K' := K ∪ K') subset_union_left hα
  have hβ := relativeCocycles_compl_mono (K' := K ∪ K') subset_union_right hβ
  refine ⟨K ∪ K', hK.union hK', union_subset hKW hKW', Submodule.add_mem _ hα hβ, μ, hμW, hμ, ?_⟩
  rw [capChain_add_left, add_sub_add_comm]
  exact Submodule.add_mem _
    (h.sub_mem_boundariesIn hO hW hpq (hK.union hK') (union_subset hKW hKW') hα hμW hμ)
    (h'.sub_mem_boundariesIn hO hW hpq (hK.union hK') (union_subset hKW hKW') hβ hμW hμ)

end MixedLemmas.Duality
