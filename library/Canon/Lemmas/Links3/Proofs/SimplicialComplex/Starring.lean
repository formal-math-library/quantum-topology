import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.Stellar
import Canon.SimplicialComplex.Stellar

/-!
# Starring a complex given by bit masks

Some proofs compute with a finite simplicial complex as the list of its facets, where a facet is
the number whose binary digits mark its vertices, and with `Canon.FacetComplex.star`, which stars
a face of such a list at a new vertex. The complex of the new list is the official stellar
subdivision `PreAbstractSimplicialComplex.stellarSubdivisionB`, for every list, face and vertex.

## Main definitions

* `Published3.Links.complexOfMasks`: the complex of a list of facets.

## Main results

* `Published3.Links.exists_complexOfMasks_eq`: every finite complex on the natural numbers is the
  complex of a list.
* `Published3.Links.complexOfMasks_star`: starring is the stellar subdivision.
-/

namespace Published3.Links

open Canon.FacetComplex

/-- The simplicial complex of a list of facets: its faces are the nonempty finite sets that lie in
one of them. -/
def complexOfMasks (L : List ℕ) : PreAbstractSimplicialComplex ℕ where
  faces := {s | s.Nonempty ∧ ∃ t ∈ L, ∀ i ∈ s, t.testBit i}
  isRelLowerSet_faces := fun _ ⟨hs, t, ht, h⟩ =>
    ⟨hs, fun _ hu hn => ⟨hn, t, ht, fun i hi => h i (hu hi)⟩⟩

/-- The faces of the complex of a list of facets. -/
theorem mem_complexOfMasks {L : List ℕ} {s : Finset ℕ} :
    s ∈ (complexOfMasks L).faces ↔ s.Nonempty ∧ ∃ t ∈ L, ∀ i ∈ s, t.testBit i := Iff.rfl

/-- Every finite complex on the natural numbers is the complex of a list of facets. -/
theorem exists_complexOfMasks_eq {K : PreAbstractSimplicialComplex ℕ} (hK : K.faces.Finite) :
    ∃ L : List ℕ, complexOfMasks L = K := by
  refine ⟨(hK.toFinset.image fun s => maskOf s.toList).toList,
    PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)⟩
  simp only [mem_complexOfMasks, Finset.mem_toList, Finset.mem_image, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨hs, _, ⟨u, hu, rfl⟩, h⟩
    exact (K.isRelLowerSet_faces hu).2
      (fun i hi => Finset.mem_toList.1 (testBit_maskOf.1 (h i hi))) hs
  · exact fun hs => ⟨(K.isRelLowerSet_faces hs).1, _, ⟨s, hs, rfl⟩,
      fun i hi => testBit_maskOf.2 (Finset.mem_toList.2 hi)⟩

/-- The facets that replace a facet `t`: a vertex `i` of `t` is taken out and `w` is put in. -/
theorem testBit_replace {t i : ℕ} (hi : t.testBit i) (w j : ℕ) :
    ((t ^^^ 2 ^ i) ||| 2 ^ w).testBit j ↔ t.testBit j ∧ j ≠ i ∨ j = w := by
  simp only [Nat.testBit_lor, Nat.testBit_xor, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_iff, eq_comm (a := w)]
  refine or_congr_left ?_
  by_cases h : i = j
  · simp [← h, hi]
  · simp [h, Ne.symm h]

/-- **Starring.** For every list `L` of facets, every list `σ` of vertices and every `w`, the
complex of `Canon.FacetComplex.star w σ L` is the official stellar subdivision of the complex of
`L` on the set `σ` with new vertex `w`. -/
theorem complexOfMasks_star (w : ℕ) (σ L : List ℕ) :
    complexOfMasks (star w σ L) = (complexOfMasks L).stellarSubdivisionB σ.toFinset w := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
  have hsub (u : Finset ℕ) : ¬ σ.toFinset ⊆ u ↔ ∃ i ∈ σ, i ∉ u := by
    simp [Finset.subset_iff]
  simp only [PreAbstractSimplicialComplex.stellarSubdivisionB, Set.mem_union, Set.mem_ofPred_eq,
    mem_complexOfMasks, hsub]
  constructor
  · rintro ⟨hs, u, hu, h⟩
    obtain ⟨t, ht, ⟨hσ, i, hi, rfl⟩ | ⟨hσ, rfl⟩⟩ := mem_star.1 hu
    · have h' (j : ℕ) (hj : j ∈ s) := (testBit_replace (hσ i hi) w j).1 (h j hj)
      by_cases hw : w ∈ s
      · refine Or.inr ⟨hw, ⟨i, hi, fun hi' => ?_⟩, ⟨i, by simp [hi]⟩, t, ht, fun j hj => ?_⟩
        · obtain ⟨hiw, his⟩ := Finset.mem_erase.1 hi'
          exact (h' i his).elim (fun h => h.2 rfl) hiw
        · rcases Finset.mem_union.1 hj with hj | hj
          · obtain ⟨hjw, hjs⟩ := Finset.mem_erase.1 hj
            exact (h' j hjs).elim And.left fun h => absurd h hjw
          · exact hσ j (List.mem_toFinset.1 hj)
      · have hne (j : ℕ) (hj : j ∈ s) : t.testBit j ∧ j ≠ i :=
          (h' j hj).resolve_right fun e => hw (e ▸ hj)
        exact Or.inl ⟨⟨hs, t, ht, fun j hj => (hne j hj).1⟩, i, hi, fun his => (hne i his).2 rfl⟩
    · refine Or.inl ⟨⟨hs, u, ht, h⟩, ?_⟩
      obtain ⟨i, hi⟩ := not_forall.1 hσ
      obtain ⟨hi, hiu⟩ := not_forall.1 hi
      exact ⟨i, hi, fun his => hiu (h i his)⟩
  · rintro (⟨⟨hs, t, ht, h⟩, i, hi, his⟩ | ⟨hw, ⟨i, hi, his⟩, -, t, ht, h⟩)
    · by_cases hσ : ∀ j ∈ σ, t.testBit j
      · exact ⟨hs, _, mem_star.2 ⟨t, ht, Or.inl ⟨hσ, i, hi, rfl⟩⟩, fun j hj =>
          (testBit_replace (hσ i hi) w j).2 (Or.inl ⟨h j hj, fun e => his (e ▸ hj)⟩)⟩
      · exact ⟨hs, t, mem_star.2 ⟨t, ht, Or.inr ⟨hσ, rfl⟩⟩, h⟩
    · have hσ (j : ℕ) (hj : j ∈ σ) : t.testBit j :=
        h j (Finset.mem_union_right _ (List.mem_toFinset.2 hj))
      refine ⟨⟨w, hw⟩, _, mem_star.2 ⟨t, ht, Or.inl ⟨hσ, i, hi, rfl⟩⟩, fun j hj =>
        (testBit_replace (hσ i hi) w j).2 ?_⟩
      by_cases hjw : j = w
      · exact Or.inr hjw
      · have hj' := Finset.mem_erase.2 ⟨hjw, hj⟩
        exact Or.inl ⟨h j (Finset.mem_union_left _ hj'), fun e => his (e ▸ hj')⟩

end Published3.Links
