/-
Local classes at a point pull back along open embeddings.
-/
import Canon.Lemmas.SingularHomology.SmallChainMap
import Mathlib.Topology.Separation.Basic

/-!
# Excision at a point on chains

If the image of a chain under an open embedding is a boundary plus a chain avoiding the image of
a point, then the chain itself is a boundary plus a chain avoiding the point.

## Main results

* `SingularSubdivision.range_subset_of_mem_support_toSmall`.
* `SingularSubdivision.exists_eq_sbdry_add_of_push`.
-/

noncomputable section

open Finsupp Set Topology

namespace SingularSubdivision

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The simplices in the small chain of a simplex lie in its image. -/
theorem range_subset_of_mem_support_toSmall {𝒰 : Set (Set X)} (σ : C(Splx n, X))
    {τ : C(Splx n, X)} (hτ : τ ∈ (toSmall 𝒰 n (single σ 1)).support) :
    range τ ⊆ range σ := by
  classical
  have h : toSmall 𝒰 n (single σ 1) =
      push σ n (toSmall (preimage σ '' 𝒰) n (single (ContinuousMap.id _) 1)) := by
    rw [push_toSmall (𝒱 := 𝒰) σ, push_single, ContinuousMap.comp_id]
    intro k ρ
    constructor
    · rintro ⟨U, hU, hρ⟩
      exact ⟨σ ⁻¹' U, ⟨U, hU, rfl⟩, by rintro _ ⟨t, rfl⟩; exact hρ ⟨t, rfl⟩⟩
    · rintro ⟨_, ⟨U, hU, rfl⟩, hρ⟩
      exact ⟨U, hU, by rintro _ ⟨t, rfl⟩; exact hρ ⟨t, rfl⟩⟩
  rw [h] at hτ
  obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
  exact range_comp_subset_range ρ σ

/-- A chain whose simplices lie in the image of an open embedding comes from the source. -/
theorem exists_push_eq {j : C(X, Y)} (hj : IsOpenEmbedding j) (c : SChain Y n)
    (hc : ∀ τ ∈ c.support, range τ ⊆ range j) : ∃ c₀ : SChain X n, push j n c₀ = c := by
  classical
  have : ∀ τ : C(Splx n, Y), range τ ⊆ range j → ∃ τ₀ : C(Splx n, X), j.comp τ₀ = τ := by
    intro τ hτ
    choose f hf using fun t => hτ (mem_range_self t)
    have hcont : Continuous f := hj.isInducing.continuous_iff.2
      (by rw [show (j ∘ f : _ → Y) = τ from funext hf]; exact τ.continuous)
    exact ⟨⟨f, hcont⟩, ContinuousMap.ext hf⟩
  choose l hl using this
  refine ⟨∑ τ ∈ c.support.attach, single (l τ.1 (hc τ.1 τ.2)) (c τ.1), ?_⟩
  simp only [map_sum, push_single, hl]
  rw [Finset.sum_attach c.support fun τ => single τ (c τ)]
  exact c.sum_single

/-- **Excision at a point.** If the image of a chain under an open embedding is a boundary plus a
chain avoiding the image of a point, the chain is a boundary plus a chain avoiding the point. -/
theorem exists_eq_sbdry_add_of_push [T1Space Y] {j : C(X, Y)} (hj : IsOpenEmbedding j) (x : X)
    (z : SChain X n) (b : SChain Y (n + 1)) (e : SChain Y n)
    (he : ∀ τ ∈ e.support, j x ∉ range τ) (h : push j n z = sbdry Y n b + e) :
    ∃ (b₀ : SChain X (n + 1)) (e₀ : SChain X n),
      z = sbdry X n b₀ + e₀ ∧ ∀ τ ∈ e₀.support, x ∉ range τ := by
  classical
  set 𝒰 : Set (Set Y) := {range j, {j x}ᶜ}
  have h𝒰 : ⋃ U ∈ 𝒰, interior U = univ := by
    simp only [𝒰, biUnion_insert, biUnion_singleton, hj.isOpen_range.interior_eq,
      isClosed_singleton.isOpen_compl.interior_eq]
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y = j x
    · exact Or.inl ⟨x, hy.symm⟩
    · exact Or.inr hy
  have hz : toSmall 𝒰 n (push j n z) = push j n z := by
    clear h
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single τ m =>
      rw [← smul_single_one, map_smul, map_smul, push_single,
        toSmall_of_isSmall ⟨range j, Or.inl rfl, range_comp_subset_range τ j⟩]
  set b' := toSmall 𝒰 (n + 1) b
  set e' := toSmall 𝒰 n e
  have hb' := smallSupp_toSmall h𝒰 b
  have he' : ∀ τ ∈ e'.support, j x ∉ range τ := fun τ hτ => by
    have hlin : e' = ∑ σ ∈ e.support, e σ • toSmall 𝒰 n (single σ 1) := by
      conv_lhs => rw [show e' = toSmall 𝒰 n (∑ σ ∈ e.support, e σ • single σ 1) by
        simp only [smul_single_one]
        rw [show (∑ σ ∈ e.support, single σ (e σ)) = e from e.sum_single]]
      simp only [map_sum, map_smul]
    rw [hlin] at hτ
    obtain ⟨σ, hσ, hτσ⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
    exact fun hx => he σ hσ
      (range_subset_of_mem_support_toSmall σ (Finsupp.support_smul hτσ) hx)
  set b₁ := b'.filter fun τ : C(Splx (n + 1), Y) => range τ ⊆ range j
  set b₂ := b'.filter fun τ : C(Splx (n + 1), Y) => ¬ range τ ⊆ range j
  obtain ⟨b₀, hb₀⟩ := exists_push_eq hj b₁ fun τ hτ => by
    rw [support_filter, Finset.mem_filter] at hτ
    exact hτ.2
  have hmain : push j n (z - sbdry X n b₀) = sbdry Y n b₂ + e' := by
    rw [map_sub, push_sbdry, hb₀, ← hz, h, map_add, ← sbdry_toSmall,
      show toSmall 𝒰 (n + 1) b = b₁ + b₂ from (filter_add_filter_not _ _).symm, map_add]
    abel
  refine ⟨b₀, z - sbdry X n b₀, (add_sub_cancel _ _).symm, fun τ hτ hx => ?_⟩
  have hinj : Function.Injective fun σ : C(Splx n, X) => j.comp σ := fun a c hac =>
    ContinuousMap.ext fun t => hj.injective (congrArg (fun f : C(Splx n, Y) => f t) hac)
  have hmem : j.comp τ ∈ (sbdry Y n b₂ + e').support := by
    rw [← hmain]
    show j.comp τ ∈ (mapDomain (fun σ : C(Splx n, X) => j.comp σ) _).support
    rw [mapDomain_support_of_injective hinj]
    exact Finset.mem_image_of_mem _ hτ
  have hxτ : j x ∈ range (j.comp τ) := by
    obtain ⟨t, rfl⟩ := hx
    exact ⟨t, rfl⟩
  rcases Finset.mem_union.1 (Finsupp.support_add hmem) with hm | hm
  · obtain ⟨ρ, i, hρ, heq⟩ : ∃ (ρ : C(Splx (n + 1), Y)) (i : Fin (n + 2)),
        ρ ∈ b₂.support ∧ j.comp τ = ρ.comp (face n i) := by
      rw [show sbdry Y n b₂ = ∑ ρ ∈ b₂.support, b₂ ρ • sbdry Y n (single ρ 1) by
        simp only [← map_smul, smul_single_one, ← map_sum]
        rw [show (∑ ρ ∈ b₂.support, single ρ (b₂ ρ)) = b₂ from b₂.sum_single]] at hm
      obtain ⟨ρ, hρ, hm⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hm)
      have hm' := Finsupp.support_smul hm
      rw [sbdry_single] at hm'
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hm')
      exact ⟨ρ, i, hρ, Finset.mem_singleton.1 (support_single_subset (Finsupp.support_smul hi))⟩
    rw [support_filter, Finset.mem_filter] at hρ
    obtain ⟨U, hU, hρU⟩ := hb' ρ hρ.1
    rcases hU with rfl | rfl
    · exact hρ.2 hρU
    · exact range_comp_subset hρU (face n i) (heq ▸ hxτ) rfl
  · exact he' _ hm hxτ

end SingularSubdivision
