import Canon.Lemmas.TopologicalTheories.Subfactor.DualityConstraint.Test
import Canon.Lemmas.SmallIndexSubfactors.Completeness.CrossDead
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.QuadPoint
import Canon.Lemmas.SmallIndexSubfactors.Completeness.StableDead
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Table

/-!
# The leaves of the search at squared modulus in `(5, 21/4]`

A state is dead when one of four obstructions accepts it: the count of self-dual branches, the
triple point obstruction, a stable step followed by one that is not stable, and the quadruple
point with two univalent branches. The other leaves of the search are listed: up to relabelling,
the states of a given list.

## Main definitions

* `FarTopology.Subf.fiveQuarterDead`: the dead states.
* `FarTopology.Subf.listedLeaf`: a dead state or one of a list, up to relabelling.

## Main results

* `FarTopology.Subf.false_of_fiveQuarterDead`: no lattice has a dead truncation.
* `FarTopology.Subf.exists_mem_of_listedLeaf`: a leaf gives a truncation recorded by a state of
  the list.
-/

open Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration

namespace FarTopology.Subf

/-- The test for impossible states behind `r` chain edges at squared modulus in `(5, 21/4]`. -/
noncomputable def fiveQuarterDead (r : ℕ) (s : List LevelUnits) : Bool :=
  dualityDead r s || crossDead r s || (Nat.ble 1 r && stableBreakDead r s) || quadDead r s

/-- A dead state, or one of `res` up to relabelling; the sizes of the depths are compared
first. -/
noncomputable def listedLeaf (r : ℕ) (res : List (List LevelUnits)) (s : List LevelUnits) : Bool :=
  fiveQuarterDead r s || res.any fun t => sameSizes s t && sameUpTo s t

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **Soundness of the test.** -/
theorem false_of_fiveQuarterDead (hst : L.IsStandard) (hd : 5 ≤ L.modulus ^ 2) {m r : ℕ}
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    (hn : ¬ L.wgraph.IsChain (m + r + 2)) {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : fiveQuarterDead r s = true) : False := by
  have h2 : 2 < L.modulus := by nlinarith [L.modulus_pos]
  simp only [fiveQuarterDead, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hdead
  rcases hdead with ((hdead | hdead) | ⟨hr, hdead⟩) | hdead
  · exact false_of_dualityDead hst hc hc' h hdead
  · exact false_of_crossDead hst h2 hc hc' h hdead
  · exact false_of_stableBreakDead hst h2 hr hc hn h hdead
  · exact false_of_quadDead_of_five_le L hst hd hc hc' h hdead

/-- **A leaf gives a state of the list.** -/
theorem exists_mem_of_listedLeaf (hst : L.IsStandard) (hd : 5 ≤ L.modulus ^ 2) {m r : ℕ}
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    (hn : ¬ L.wgraph.IsChain (m + r + 2)) {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' s) {res : List (List LevelUnits)}
    (hl : listedLeaf r res s = true) :
    ∃ t ∈ res, ∃ kv kv', IsTruncationFrom (depthMatching L hst) m kv kv' t := by
  simp only [listedLeaf, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hl
  rcases hl with hl | ⟨t, ht, -, hst'⟩
  · exact (false_of_fiveQuarterDead hst hd hc hc' hn h hl).elim
  · exact ⟨t, ht, h.exists_of_sameUpTo hst'⟩

end FarTopology.Subf
