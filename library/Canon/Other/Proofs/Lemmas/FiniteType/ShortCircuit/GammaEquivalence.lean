import Canon.Other.Proofs.FiniteType.Goussarov.GammaEquiv
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.ConnectedSumWord
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.DiagramValue
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.GammaTransitive
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.KnotNormalForm
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.LongWords
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.Splice
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumExists
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSymm

/-!
# The relation of changes by deep pure braids on knots

Knots are `γₙ`-equivalent exactly when words of theirs differ by a change. The relation is an
equivalence that connected sums respect.

## Main results

* `Canon.GammaEquiv.iff_gammaChange`
* `Canon.GammaEquiv.equivalence`
* `Canon.GammaEquiv.sum_congr`
-/

namespace Canon

open SlicedTangle BraidGroup

namespace GammaEquiv

variable {n : ℕ} {K K' K'' : Knot}

/-- Pure braids differ by `γₙ` in the pure braid group exactly when they do so among braids. -/
theorem mem_pureGamma_iff {N : ℕ} (x y : pureBraidGroup N) :
    (x : BraidGroup N) * (y : BraidGroup N)⁻¹ ∈ pureGamma n N ↔
      x * y⁻¹ ∈ (⊤ : Subgroup (pureBraidGroup N)).lowerCentralSeries (n - 1) := by
  rw [pureGamma, show (x : BraidGroup N) * (y : BraidGroup N)⁻¹ =
    (pureBraidGroup N).subtype (x * y⁻¹) by simp,
    Subgroup.mem_map_iff_mem (pureBraidGroup N).subtype_injective]

/-- Knots are `γₙ`-equivalent exactly when words of theirs differ by a change. -/
theorem iff_gammaChange : GammaEquiv n K K' ↔
    ∃ v v', K.HasWord v ∧ K'.HasWord v' ∧ GammaChange n v v' := by
  constructor
  · rintro ⟨k, ⟨x, hx⟩, ⟨y, hy⟩, hK, hK', h⟩
    obtain ⟨w, rfl, hw⟩ := (isKnotShortCircuitClosure_iff hx).1 hK
    obtain ⟨w', rfl, hw'⟩ := (isKnotShortCircuitClosure_iff hy).1 hK'
    exact ⟨_, _, hw, hw', gammaChange_shortCircuit hx hy ((mem_pureGamma_iff _ _).2 h)⟩
  · rintro ⟨v, v', hv, hv', h⟩
    obtain ⟨k, w, w', hw, hw', hd, i, i'⟩ := gammaChange_normalForm h hv
    exact ⟨k, ⟨_, hw⟩, ⟨_, hw'⟩, (isKnotShortCircuitClosure_iff hw).2 ⟨w, rfl, hv.congr i⟩,
      (isKnotShortCircuitClosure_iff hw').2 ⟨w', rfl, hv'.congr i'⟩,
      (mem_pureGamma_iff ⟨_, hw⟩ ⟨_, hw'⟩).1 hd⟩

/-- Isotopic knots are equivalent. -/
theorem of_isIsotopic (h : K.1.IsIsotopic K'.1) : GammaEquiv n K K' := by
  obtain ⟨v, hv⟩ := K.exists_hasWord
  exact iff_gammaChange.2 ⟨v, v, hv, hv.of_isIsotopic h,
    .refl (hv.plainIsotopic hv K.1.isIsotopic_refl)⟩

/-- Equivalence by changes of depth `n` is an equivalence relation. -/
theorem equivalence (n : ℕ) : Equivalence (GammaEquiv n) where
  refl K := of_isIsotopic K.1.isIsotopic_refl
  symm h := by
    obtain ⟨v, v', hv, hv', hc⟩ := iff_gammaChange.1 h
    exact iff_gammaChange.2 ⟨v', v, hv', hv, hc.symm⟩
  trans {_ K' _} h h' := by
    obtain ⟨v, v', hv, hv', hc⟩ := iff_gammaChange.1 h
    obtain ⟨u, u', hu, hu', hc'⟩ := iff_gammaChange.1 h'
    exact iff_gammaChange.2 ⟨v, u', hv, hu',
      hc.trans ((GammaChange.refl (hv'.plainIsotopic hu K'.1.isIsotopic_refl)).trans hc')⟩

/-- Every knot has a closed short-circuit word. -/
theorem exists_shortCircuit_hasWord (K : Knot) : ∃ (k : ℕ) (w : BraidWord (2 * k + 1)),
    ofWord w ∈ pureBraidGroup (2 * k + 1) ∧ K.HasWord (closeLong (shortCircuitWord w)) := by
  obtain ⟨v, hv⟩ := K.exists_hasWord
  obtain ⟨k, w, -, hw, -, -, i, -⟩ := gammaChange_normalForm
    (GammaChange.refl (n := 1) (hv.plainIsotopic hv K.1.isIsotopic_refl)) hv
  exact ⟨k, w, hw, hv.congr i⟩

/-- Equivalent knots have equivalent sums with one knot. -/
theorem sum_left {K₁ K₁' K₂ L L' : Knot} (h : GammaEquiv n K₁ K₁')
    (hL : K₁.IsConnectedSum K₂ L) (hL' : K₁'.IsConnectedSum K₂ L') : GammaEquiv n L L' := by
  obtain ⟨v, v', hv, hv', hc⟩ := iff_gammaChange.1 h
  obtain ⟨k, w, w', hw, hw', hd, i, i'⟩ := gammaChange_normalForm hc hv
  obtain ⟨l, u, hu, hK₂⟩ := exists_shortCircuit_hasWord K₂
  have hs := Knot.hasWord_connectedSum (hv.congr i) hK₂ (isPath_shortCircuitWord hw)
    (isPath_shortCircuitWord hu) hL
  have hs' := Knot.hasWord_connectedSum (hv'.congr i') hK₂ (isPath_shortCircuitWord hw')
    (isPath_shortCircuitWord hu) hL'
  obtain ⟨m, a, a', ha, ha', j, j', hda⟩ := exists_shortCircuit_append n hw hw' hu
  exact iff_gammaChange.2 ⟨_, _, hs.congr (plainIsotopic_closeLong j).symm,
    hs'.congr (plainIsotopic_closeLong j').symm, gammaChange_shortCircuit ha ha' (hda hd)⟩

/-- Equivalent summands give equivalent sums. -/
theorem sum_congr {K₁ K₁' K₂ K₂' L L' : Knot} (h₁ : GammaEquiv n K₁ K₁')
    (h₂ : GammaEquiv n K₂ K₂') (hL : K₁.IsConnectedSum K₂ L)
    (hL' : K₁'.IsConnectedSum K₂' L') : GammaEquiv n L L' := by
  obtain ⟨M, hM⟩ := Knot.exists_isConnectedSum K₁' K₂
  exact (equivalence n).trans (sum_left h₁ hL hM)
    (sum_left h₂ (Link.IsConnectedSum.comm hM) (Link.IsConnectedSum.comm hL'))

/-- A knot with the empty long word is neutral. -/
theorem sum_neutral {O L : Knot} (hO : O.HasWord (closeLong [])) (hL : K.IsConnectedSum O L) :
    GammaEquiv n L K := by
  obtain ⟨k, w, hw, hK⟩ := exists_shortCircuit_hasWord K
  have hs := Knot.hasWord_connectedSum hK hO (isPath_shortCircuitWord hw)
    (show IsPath (Coupon := NoCoupon Unit) [downEnd] [] [downEnd] from rfl) hL
  rw [List.append_nil] at hs
  exact of_isIsotopic (hs.isIsotopic hK (hs.plainIsotopic hs L.1.isIsotopic_refl))

end GammaEquiv

end Canon
