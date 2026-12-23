import Canon.Lemmas.Links3.SimplicialComplex.Exchange
import Canon.Lemmas.SimplicialComplex.Pachner.Faces

/-!
# Exchanges of sets of faces and of complexes

The proof that combinatorial manifolds are related by bistellar moves handles a complex `K` as the
set `Pachner.augment K` of its simplices together with the empty one. In this form the boundaries of
simplices, the pairs along which a stellar exchange can be made, and those among them that give
bistellar moves are the official ones.

## Main results

* `Published3.Links.PachnerExchange.augment_simplexBoundary`: the boundaries of simplices agree.
* `Published3.Links.PachnerExchange.isExchange_augment_iff`: the exchange pairs agree.
* `Published3.Links.PachnerExchange.isExchange_and_isAdmissible_augment_iff`: the exchange pairs
  that satisfy the extra condition for `n + 2` vertices are the bistellar pairs.
* `Published3.Links.PachnerExchange.isAdmissible_none`: in the stellar case the extra condition is
  empty.
-/

open Pachner

namespace Published3.Links.PachnerExchange

variable {V : Type*}

/-- **Boundaries.** The proper faces of a simplex are the simplices of its official boundary and the
empty one. -/
theorem augment_simplexBoundary {A : Finset V} (hA : A.Nonempty) :
    augment (simplexBoundary A) = Pachner.boundary A := by
  ext t
  rw [mem_augment]
  constructor
  · rintro (rfl | h)
    · exact hA.empty_ssubset
    · exact h.2
  · intro h
    exact t.eq_empty_or_nonempty.imp id fun ht => ⟨ht, h⟩

variable [DecidableEq V] {K : PreAbstractSimplicialComplex V} {A B : Finset V}

/-- **Exchange pairs.** An exchange of the set of faces of a complex can be made along `A` and `B`
exactly when the official stellar exchange can. -/
theorem isExchange_augment_iff : IsExchange (augment K) A B ↔ IsExchangePair K A B := by
  have hne {t : Finset V} (hA : A.Nonempty) : A ∪ t ∈ augment K ↔ A ∪ t ∈ K.faces :=
    mem_augment_iff_of_nonempty (hA.mono Finset.subset_union_left)
  rw [isExchangePair_iff]
  constructor
  · intro h
    have hA := h.nonempty_left
    refine ⟨(mem_augment_iff_of_nonempty hA).1 h.mem, h.nonempty_right,
      fun hB => h.not_mem (Or.inr hB), h.disjoint, fun t ht => ⟨fun hAt => ⟨fun hB => ?_, ?_⟩,
      fun hAt => (hne hA).1 (h.union_mem t ht.symm hAt.1 ((hne hA).2 hAt.2))⟩⟩
    · exact h.not_mem (Or.inr ((K.isRelLowerSet_faces hAt).2
        (hB.trans Finset.subset_union_right) h.nonempty_right))
    · exact (K.isRelLowerSet_faces hAt).2 (Finset.union_subset_union_right Finset.sdiff_subset)
        (hA.mono Finset.subset_union_left)
  · rintro ⟨hA, hB, hB', hd, h⟩
    have hA' := (K.isRelLowerSet_faces hA).1
    exact ⟨hA', hB, hd, Or.inr hA, fun h' => hB' ((mem_augment_iff_of_nonempty hB).1 h'),
      fun t ht hBt hAt => (hne hA').2 ((h t ht.symm).2 ⟨hBt, (hne hA').1 hAt⟩)⟩

/-- **Bistellar pairs.** An exchange of the set of faces of a complex that satisfies the extra
condition for `n + 2` vertices is an official bistellar move of dimension `n`. -/
theorem isExchange_and_isAdmissible_augment_iff {n : ℕ} :
    IsExchange (augment K) A B ∧ IsAdmissible (some (n + 1)) (augment K) A B ↔
      IsBistellarPair n K A B := by
  rw [isExchange_augment_iff]
  constructor
  · rintro ⟨h, hadm⟩
    obtain ⟨hcard, hw⟩ := hadm _ rfl
    obtain ⟨hA, -, -, hd, hiff⟩ := isExchangePair_iff.1 h
    have hA' := (K.isRelLowerSet_faces hA).1
    refine ⟨h.mem, h.nonempty, h.notMem,
      PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_), by omega⟩
    constructor
    · rintro ⟨hn, ht, hK⟩
      rw [Finset.union_comm] at hK
      obtain ⟨hB, hK'⟩ := (hiff t ht).1 hK
      exact ⟨hn, Finset.sdiff_eq_empty_iff_subset.1 (hw _ (ht.symm.mono_right Finset.sdiff_subset)
        Finset.disjoint_sdiff (Or.inr hK')), hB⟩
    · rintro ⟨hn, ht⟩
      have hdt : Disjoint t A := hd.symm.mono_left ht.1
      refine ⟨hn, hdt, ?_⟩
      rw [Finset.union_comm]
      exact (hiff t hdt).2 ⟨ht.2, by rwa [Finset.sdiff_eq_empty_iff_subset.2 ht.1,
        Finset.union_empty]⟩
  · intro h
    refine ⟨h.isExchangePair, ?_⟩
    rintro _ ⟨⟩
    refine ⟨by have := h.card_add_card; omega, fun w hA hB hw => ?_⟩
    by_contra hne
    have hn := Finset.nonempty_iff_ne_empty.2 hne
    have hl : w ∈ (K.link A).faces := ⟨hn, hA.symm, by
      rw [Finset.union_comm]
      exact (mem_augment_iff_of_nonempty (hn.mono Finset.subset_union_right)).1 hw⟩
    rw [h.link_eq] at hl
    exact hne (Finset.disjoint_self_iff_empty _ |>.1 (hB.mono_left hl.2.1))

/-- For stellar equivalence there is no extra condition. -/
theorem isAdmissible_none (K : Set (Finset V)) (A B : Finset V) : IsAdmissible none K A B :=
  fun _ h => absurd h (Option.not_mem_none _)

end Published3.Links.PachnerExchange
