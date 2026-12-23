import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Associativity
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityTest
import Canon.Lemmas.Subfactor.Gap.Graded

/-!
# The associativity tests hold for standard λ-lattices

For a standard λ-lattice the twisted edges between the two principal graphs are read in the
graphs through the matching of duality, and they satisfy the associativity constraint. Hence
every truncation of the two graphs, from any even depth on, passes the associativity filters.

## Main results

* `SmallIndexSubfactors.isTwist_twistedAdj`: the matching and the twisted edges.
* `SmallIndexSubfactors.soundFrom_assocFilters_depthMatching`: the soundness of the filters.
-/

namespace SmallIndexSubfactors

open LambdaLattice Enumeration

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- Edges of the principal graph join consecutive depths. -/
theorem adj_eq_zero_of_not_next (L : LambdaLattice 𝔄) {v w : L.PrincipalVertex}
    (h : ¬(L.wgraph.depth v = L.wgraph.depth w + 1 ∨ L.wgraph.depth w = L.wgraph.depth v + 1)) :
    L.wgraph.adj v w = 0 := by
  rw [not_or] at h
  have h1 : ¬v.1 = w.1 + 1 := h.1
  have h2 : ¬w.1 = v.1 + 1 := h.2
  change (if w.1 = v.1 + 1 then _ else if v.1 = w.1 + 1 then _ else 0) = 0
  rw [if_neg h2, if_neg h1]

/-- The twisted edges of a standard λ-lattice are those of the matching of duality. -/
theorem isTwist_twistedAdj (hst : L.IsStandard) :
    IsTwist (depthMatching L hst) (twistedAdj L) where
  twist_left := by
    rintro z z' w ⟨n, hn, x, rfl, rfl⟩ hw -
    rw [twistedAdj_eq_adj_matching hst hn hw ((depthMatching L hst).across n hn x) ⟨w, rfl⟩,
      Equiv.symm_apply_apply]
    exact (L.isGraded_wgraph hst).adj_comm _ _
  twist_right := by
    rintro z z' v ⟨n, hn, x, rfl, rfl⟩ hv -
    rw [twistedAdj_eq_dual_adj_matching hst hv hn ⟨v, rfl⟩ x]
    exact (L.dual.isGraded_wgraph (L.dual_isStandard hst)).adj_comm _ _
  assoc := by
    classical
    intro v w l l' hl hl' hmem hmem'
    have hfin := (L.isGraded_wgraph hst).finite_depth
    have hfin' := (L.dual.isGraded_wgraph (L.dual_isStandard hst)).finite_depth
    obtain ⟨k, hk⟩ : ∃ k, L.dual.wgraph.depth v = k := ⟨_, rfl⟩
    have key := sum_twistedAdj_mul_adj_eq L v w
      (l.toFinset ∪ (hfin (k + 1)).toFinset ∪ (hfin (k - 1)).toFinset)
      (fun x hx => by
        simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        have h1 : L.wgraph.depth x = x.1 := rfl
        have h2 : L.dual.wgraph.depth v = v.1 := rfl
        omega)
      (l'.toFinset ∪ (hfin' (k + 1)).toFinset ∪ (hfin' (k - 1)).toFinset)
      (fun x hx => by
        simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        have h1 : L.dual.wgraph.depth x = x.1 := rfl
        have h2 : L.dual.wgraph.depth v = v.1 := rfl
        omega)
    rw [← List.sum_toFinset _ hl, ← List.sum_toFinset _ hl']
    refine (Finset.sum_subset (fun x hx => by simp [hx]) fun x _ hx => ?_).trans
      (key.trans (Finset.sum_subset (fun x hx => by simp [hx]) fun x _ hx => ?_).symm)
    · rw [List.mem_toFinset, hmem] at hx
      by_contra hne
      refine hx ⟨fst_eq_of_twistedAdj_ne_zero L (left_ne_zero_of_mul hne), ?_⟩
      by_contra hc
      exact right_ne_zero_of_mul hne (adj_eq_zero_of_not_next L hc)
    · rw [List.mem_toFinset, hmem'] at hx
      by_contra hne
      refine hx ⟨?_, (fst_eq_of_twistedAdj_ne_zero L (right_ne_zero_of_mul hne)).symm⟩
      by_contra hc
      exact left_ne_zero_of_mul hne (adj_eq_zero_of_not_next L.dual fun h => hc h.symm)

/-- **The associativity filters are sound for standard λ-lattices.** -/
theorem soundFrom_assocFilters_depthMatching (hst : L.IsStandard) (m : ℕ) :
    assocFilters.SoundFrom (depthMatching L hst) m :=
  soundFrom_assocFilters (L.isGraded_wgraph hst)
    (L.dual.isGraded_wgraph (L.dual_isStandard hst)) (isTwist_twistedAdj hst)

end SmallIndexSubfactors
