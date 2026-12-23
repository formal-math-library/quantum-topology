/-
The filters of the search for pairs of principal graphs.
-/
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityLattice
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.NormFilters

/-!
# The filters of the search

The search drops a state when it fails the associativity test or when a piece of one of its
graphs has norm squared at least `p / q`. The two tests together are sound for the truncations of a
standard λ-lattice of squared modulus below `p / q`.

* `SmallIndexSubfactors.Enumeration.StateFilters.inter`: the conjunction of two filters.
* `SmallIndexSubfactors.Enumeration.searchFilters`: the filters of the search.
* `SmallIndexSubfactors.soundFrom_searchFilters`: their soundness.
-/

namespace SmallIndexSubfactors

open LambdaLattice Enumeration Subfactor.Gap

namespace Enumeration

/-- The filters that pass what both of two filters pass, the first tried first. -/
def StateFilters.inter (F F' : StateFilters) : StateFilters where
  paired s u := F.paired s u && F'.paired s u
  orbitLeft s u := F.orbitLeft s u && F'.orbitLeft s u
  orbitRight s u := F.orbitRight s u && F'.orbitRight s u
  whole s := F.whole s && F'.whole s

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'}

/-- The conjunction of two sound filters is sound. -/
theorem StateFilters.SoundFrom.inter {F F' : StateFilters} {D : DepthMatching G G'} {m : ℕ}
    (h : F.SoundFrom D m) (h' : F'.SoundFrom D m) : (F.inter F').SoundFrom D m where
  paired lv lv' s hs ho ws hn u hu :=
    Bool.and_eq_true_iff.2 ⟨h.paired lv lv' s hs ho ws hn u hu, h'.paired lv lv' s hs ho ws hn u hu⟩
  orbitLeft lv lv' s hs he os hn u hu :=
    Bool.and_eq_true_iff.2
      ⟨h.orbitLeft lv lv' s hs he os hn u hu, h'.orbitLeft lv lv' s hs he os hn u hu⟩
  orbitRight lv lv' s hs he os hn u hu :=
    Bool.and_eq_true_iff.2
      ⟨h.orbitRight lv lv' s hs he os hn u hu, h'.orbitRight lv lv' s hs he os hn u hu⟩
  whole lv lv' s hs :=
    Bool.and_eq_true_iff.2 ⟨h.whole lv lv' s hs, h'.whole lv lv' s hs⟩

/-- The filters of the search: associativity, then the norm at the bound `p / q`. -/
noncomputable def searchFilters (p q : ℕ) : StateFilters :=
  assocFilters.inter (normFilters p q)

end Enumeration

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- **The filters of the search are sound.** For a standard λ-lattice of squared modulus below
`p / q` every truncation of the two principal graphs passes them. -/
theorem soundFrom_searchFilters (hst : L.IsStandard) {p q : ℕ}
    (hpq : L.modulus ^ 2 * q < p) (m : ℕ) :
    (searchFilters p q).SoundFrom (depthMatching L hst) m :=
  (soundFrom_assocFilters_depthMatching hst m).inter
    (soundFrom_normFilters (L.isGraded_wgraph hst)
      (L.dual.isGraded_wgraph (L.dual_isStandard hst)) hpq (L.dual_modulus.symm ▸ hpq) _ m)

end SmallIndexSubfactors
