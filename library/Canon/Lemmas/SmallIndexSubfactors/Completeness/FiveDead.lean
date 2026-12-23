import Canon.Lemmas.SmallIndexSubfactors.Completeness.CrossDead
import Canon.Lemmas.SmallIndexSubfactors.Completeness.QuadDead
import Canon.Lemmas.SmallIndexSubfactors.Completeness.SpokeYDead
import Canon.Lemmas.SmallIndexSubfactors.Completeness.StableDead
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeightDead

/-!
# The impossible states of the search at index five

A state is dead when one of the five obstructions accepts it: the triple point obstruction, the
quadruple point with two univalent branches, the short spoke, a stable step followed by one that is
not stable, or a certificate that no weights fit it.

## Main results

* `SmallIndexSubfactors.false_of_fiveDead`: soundness of the test.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace SmallIndexSubfactors

/-- The test for impossible states behind `r` chain edges at index five, with certificates for
the weights from the table. -/
noncomputable def fiveDead (table : List (List LevelUnits × WeightCertificate)) (r : ℕ)
    (s : List LevelUnits) : Bool :=
  crossDead r s || quadDead r s || spokeYDead r s || (Nat.ble 1 r && stableBreakDead r s) ||
    weightDead table r s

/-- **Soundness of the test.** -/
theorem false_of_fiveDead {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    {L : LambdaLattice 𝔄} (hst : L.IsStandard) (hd : L.modulus = √5)
    {table : List (List LevelUnits × WeightCertificate)} {m r : ℕ} (hm : Even m)
    (hmr : m = 0 ∨ 4 ≤ r) {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    (hn : ¬ L.wgraph.IsChain (m + r + 2)) {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' s) (hdead : fiveDead table r s = true) :
    False := by
  have h2 : 2 < L.modulus := by rw [hd, Real.lt_sqrt (by norm_num)]; norm_num
  simp only [fiveDead, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hdead
  rcases hdead with (((hdead | hdead) | hdead) | ⟨hr, hdead⟩) | hdead
  · exact false_of_crossDead hst h2 hc hc' h hdead
  · exact false_of_quadDead L hst hd hc hc' h hdead
  · exact false_of_spokeYDead L hst hd hc hc' h hdead
  · exact false_of_stableBreakDead hst h2 hr hc hn h hdead
  · exact false_of_weightDead hst hd hm hmr hc hc' h hdead

end SmallIndexSubfactors
