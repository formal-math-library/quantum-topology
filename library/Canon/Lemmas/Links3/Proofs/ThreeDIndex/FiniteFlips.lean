import Canon.Published3.PointConfiguration.Flip
import Mathlib.Data.Finset.Union

/-!
# Flips of finite families of simplices

The official flips are between sets of sets of labels.  For a finite family of finite sets they are
written with finite sets: a flip keeps some simplices and exchanges the others.

## Main results

* `Published3.Links.FiniteFlip.isFlip_iff`: flips of finite families.
-/

open Finset

namespace Published3.Links.FiniteFlip

variable {J E : Type*} [DecidableEq J] [AddCommGroup E] [Module ℝ E] {p : J → E} {P N : Finset J}

/-- **Flips** in terms of finite sets: the simplices that the flip on the circuit with the parts `P`
and `N` exchanges, and those that it keeps. -/
theorem isFlip_iff {T T' : Finset (Finset J)} :
    PointConfiguration.IsFlip p (P : Set J) N ((↑) '' (T : Set (Finset J)))
        ((↑) '' (T' : Set (Finset J))) ↔
      PointConfiguration.IsCircuit p (P : Set J) N ∧
      ∃ L S : Finset (Finset J), L.Nonempty ∧ (∀ τ ∈ L, Disjoint τ (P ∪ N)) ∧
        (∀ σ ∈ S, ∀ x ∈ P, ¬(P ∪ N).erase x ⊆ σ) ∧
        T = S ∪ P.biUnion (fun x => L.image ((P ∪ N).erase x ∪ ·)) ∧
        T' = S ∪ N.biUnion (fun x => L.image ((P ∪ N).erase x ∪ ·)) := by
  have hcoe (R : Finset (Finset J)) (s : Finset J) :
      (s : Set J) ∈ ((↑) '' (R : Set (Finset J)) : Set (Set J)) ↔ s ∈ R :=
    coe_injective.mem_set_image
  have herase (x : J) : ((P : Set J) ∪ N) \ {x} = ((P ∪ N).erase x : Finset J) := by simp
  constructor
  · rintro ⟨hc, L, hL, hd, hlink, hT'⟩
    refine ⟨hc, ?_⟩
    obtain ⟨x₀, hx₀⟩ : P.Nonempty := by
      have := hc.nonempty_inter.mono Set.inter_subset_left
      rwa [convexHull_nonempty_iff, Set.image_nonempty, coe_nonempty] at this
    -- the link, as a finite set of finite sets
    have hfin : ∀ τ ∈ L, ∃ t : Finset J, (t : Set J) = τ := by
      intro τ hτ
      obtain ⟨⟨s, -, hs⟩, -⟩ := (hlink x₀ hx₀).ge ⟨τ, hτ, rfl⟩
      exact (s.finite_toSet.subset (hs ▸ Set.subset_union_right)).exists_finset_coe
    have hlink' (x : J) (hx : x ∈ P) (s : Finset J) : s ∈ T ∧ (P ∪ N).erase x ⊆ s ↔
        ∃ t : Finset J, (t : Set J) ∈ L ∧ (P ∪ N).erase x ∪ t = s := by
      have := Set.ext_iff.1 (hlink x hx) s
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hcoe, herase, coe_subset] at this
      rw [this]
      constructor
      · rintro ⟨τ, hτ, e⟩
        obtain ⟨t, rfl⟩ := hfin τ hτ
        exact ⟨t, hτ, by exact_mod_cast e.symm⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, by push_cast; rfl⟩
    have hcancel (t : Finset J) (ht : (t : Set J) ∈ L) (x : J) :
        ((P ∪ N).erase x ∪ t) \ (P ∪ N) = t := by
      have := hd t ht
      rw [← coe_union, disjoint_coe] at this
      rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 (erase_subset _ _), empty_union,
        sdiff_eq_left.2 this]
    let L' := (T.filter ((P ∪ N).erase x₀ ⊆ ·)).image (· \ (P ∪ N))
    have hL' (t : Finset J) : t ∈ L' ↔ (t : Set J) ∈ L := by
      simp only [L', mem_image, mem_filter, hlink' x₀ hx₀]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        rwa [hcancel t ht]
      · exact fun ht => ⟨_, ⟨t, ht, rfl⟩, hcancel t ht x₀⟩
    refine ⟨L', T.filter fun σ => ∀ x ∈ P, ¬(P ∪ N).erase x ⊆ σ, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨τ, hτ⟩ := hL
      obtain ⟨t, rfl⟩ := hfin τ hτ
      exact ⟨t, (hL' t).2 hτ⟩
    · intro t ht
      have := hd t ((hL' t).1 ht)
      rwa [← coe_union, disjoint_coe] at this
    · exact fun σ hσ => (mem_filter.1 hσ).2
    · ext σ
      simp only [mem_union, mem_filter, mem_biUnion, mem_image, hL']
      constructor
      · intro hσ
        by_cases hx : ∃ x ∈ P, (P ∪ N).erase x ⊆ σ
        · obtain ⟨x, hx, hs⟩ := hx
          exact Or.inr ⟨x, hx, (hlink' x hx σ).1 ⟨hσ, hs⟩⟩
        · push Not at hx
          exact Or.inl ⟨hσ, hx⟩
      · rintro (hσ | ⟨x, hx, hσ⟩)
        · exact hσ.1
        · exact ((hlink' x hx σ).2 hσ).1
    · ext σ
      rw [← hcoe T', hT']
      simp only [mem_union, mem_filter, mem_biUnion, mem_image, hL', Set.mem_union, herase,
        Set.mem_ofPred_eq, hcoe, coe_subset, mem_coe]
      refine or_congr Iff.rfl ?_
      constructor
      · rintro ⟨x, hx, τ, hτ, e⟩
        obtain ⟨t, rfl⟩ := hfin τ hτ
        exact ⟨x, hx, t, hτ, by exact_mod_cast e.symm⟩
      · rintro ⟨x, hx, t, ht, rfl⟩
        exact ⟨x, hx, t, ht, by push_cast; rfl⟩
  · rintro ⟨hc, L, S, hL, hd, hS, hT, rfl⟩
    have hmem (x : J) (hx : x ∈ P) (s : Finset J) : s ∈ T ∧ (P ∪ N).erase x ⊆ s ↔
        ∃ t ∈ L, (P ∪ N).erase x ∪ t = s := by
      rw [hT]
      simp only [mem_union, mem_biUnion, mem_image]
      constructor
      · rintro ⟨hs | ⟨y, hy, t, ht, rfl⟩, hsub⟩
        · exact absurd hsub (hS s hs x hx)
        · by_cases hxy : y = x
          · exact ⟨t, ht, by rw [hxy]⟩
          · rcases mem_union.1 (hsub (mem_erase.2 ⟨hxy, mem_union_left _ hy⟩)) with h | h
            · exact absurd h (notMem_erase y _)
            · exact absurd (mem_union_left _ hy) (disjoint_left.1 (hd t ht) h)
      · rintro ⟨t, ht, rfl⟩
        exact ⟨Or.inr ⟨x, hx, t, ht, rfl⟩, subset_union_left⟩
    refine ⟨hc, (↑) '' (L : Set (Finset J)), (coe_nonempty.2 hL).image _, ?_, fun x hx => ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      rw [← coe_union, disjoint_coe]
      exact hd t ht
    · ext σ
      rw [herase]
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hsub⟩
        obtain ⟨t, ht, rfl⟩ := (hmem x hx s).1 ⟨hs, coe_subset.1 hsub⟩
        exact ⟨t, ⟨t, ht, rfl⟩, coe_union _ _⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        rw [← coe_union]
        exact ⟨(hcoe _ _).2 ((hmem x hx _).2 ⟨t, ht, rfl⟩).1, coe_subset.2 subset_union_left⟩
    · ext σ
      simp only [herase]
      constructor
      · rintro ⟨s, hs, rfl⟩
        rw [mem_coe, mem_union] at hs
        rcases hs with hs | hs
        · exact Or.inl ⟨(hcoe _ _).2 (hT ▸ mem_union_left _ hs), fun x hx h =>
            hS s hs x hx (coe_subset.1 h)⟩
        · simp only [mem_biUnion, mem_image] at hs
          obtain ⟨x, hx, t, ht, rfl⟩ := hs
          exact Or.inr ⟨x, hx, t, ⟨t, ht, rfl⟩, coe_union _ _⟩
      · rintro (⟨⟨s, hs, rfl⟩, h⟩ | ⟨x, hx, _, ⟨t, ht, rfl⟩, rfl⟩)
        · rw [mem_coe, hT, mem_union] at hs
          refine (hcoe _ _).2 (mem_union_left _ (hs.resolve_right fun hs => ?_))
          simp only [mem_biUnion, mem_image] at hs
          obtain ⟨x, hx, t, ht, rfl⟩ := hs
          exact h x hx (coe_subset.2 subset_union_left)
        · rw [← coe_union]
          exact (hcoe _ _).2 (mem_union_right _ (mem_biUnion.2 ⟨x, hx, mem_image_of_mem _ ht⟩))

end Published3.Links.FiniteFlip
