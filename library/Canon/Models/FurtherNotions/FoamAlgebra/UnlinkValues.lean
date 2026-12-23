/-
The values of unlinks in foam homology.
-/
import Canon.Lemmas.KhovanovStudies.EmptyLink.Value
import Canon.Lemmas.Lasagna.UnlinkValues
import Canon.Models.FurtherNotions.FoamAlgebra.SplitDiagrams

/-!
# The values of unlinks in foam homology

`gl₂` foam homology over a field has one line on the empty link, that of the empty diagram, one in
each of the bidegrees `(0, ±1)` on the round unknot, with a dot in the upper one, and it is monoidal
on split diagrams.

## Main result

* `FoamCat.IsFoamKhRAlgebra.hasUnlinkValues`.
-/

open KhovanovStudies Lasagna Lasagna.Theory Module
open scoped DirectSum

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {A : Theory.{0} k 2}

/-- The classes of the empty link of bidegree `(0, 0)` are one line. -/
private theorem exists_span_empty (hA : IsFoamKhRAlgebra A) :
    ∃ w : A.space emptySphereLink (0, 0), w ≠ 0 ∧ ∀ y, ∃ c : k, c • w = y := by
  have h : finrank k (A.space emptySphereLink (0, 0)) = 1 :=
    (EmptyLink.finrank_space hA (0, 0)).trans (if_pos rfl)
  have := nontrivial_of_finrank_pos (one_pos.trans_eq h.symm)
  obtain ⟨w, hw⟩ := exists_ne (0 : A.space emptySphereLink (0, 0))
  exact ⟨w, hw, exists_smul_eq_of_finrank_eq_one h hw⟩

/-- The diagram of the round unknot is one circle. -/
private theorem isPlainCircle_target : IsPlainCircle RoundCircle.target.diagram := by
  unfold RoundCircle.target
  exact IsPlainCircle.diamond

/-- The round unknot has one line in each of the bidegrees `(0, ±1)`. -/
private theorem finrank_roundUnknot (hA : IsFoamKhRAlgebra A) {p : ℤ × ℤ}
    (hp : p = (0, 1) ∨ p = (0, -1)) : finrank k (A.space roundUnknot p) = 1 := by
  obtain ⟨e, -, -⟩ := exists_equivs_of_isFoamKhRAlgebra hA (X := RoundCircle.target)
    (Y := RoundCircle.target) rfl rfl isVerticalLink_roundUnknot isVerticalLink_roundUnknot
  rw [(e p).finrank_eq]
  obtain rfl | rfl := hp
  · exact isPlainCircle_target.finrank_part k (N := 2) (i := 1) one_lt_two
  · exact isPlainCircle_target.finrank_part k (N := 2) (i := 0) two_pos

/-- The round unknot has no classes in other bidegrees. -/
private theorem eq_zero_of_roundUnknot (hA : IsFoamKhRAlgebra A) {p : ℤ × ℤ}
    (y : A.space roundUnknot p) (hp : p ≠ (0, 1)) (hp' : p ≠ (0, -1)) : y = 0 := by
  obtain ⟨e, -, -⟩ := exists_equivs_of_isFoamKhRAlgebra hA (X := RoundCircle.target)
    (Y := RoundCircle.target) rfl rfl isVerticalLink_roundUnknot isVerticalLink_roundUnknot
  have : Subsingleton (KhR.part 2 k RoundCircle.target.diagram p) :=
    isPlainCircle_target.subsingleton_part k fun h i hi h' => by
      interval_cases i
      · exact hp' (Prod.ext h h')
      · exact hp (Prod.ext h h')
  exact (e p).map_eq_zero_iff.1 (Subsingleton.elim _ _)

/-- **`gl₂` foam homology over a field has the values of `gl₂` homology on unlinks.** -/
theorem IsFoamKhRAlgebra.hasUnlinkValues (hA : IsFoamKhRAlgebra A) : A.HasUnlinkValues where
  unitClass_ne_zero := by
    obtain ⟨w, hw, -⟩ := exists_span_empty hA
    exact A.unitClass_ne_zero hw
  unitSpans := by
    obtain ⟨w, hw, hspan⟩ := exists_span_empty hA
    exact unitSpans_of_line (fun p => LinearEquiv.refl k (A.space emptySphereLink p)) hw hspan
      fun p hp y => (EmptyLink.subsingleton_space hA hp).elim y 0
  eq_zero_of_empty _ y hp := (EmptyLink.subsingleton_space hA hp).elim y 0
  exists_isDot := exists_isDot_of_isFoamKhRAlgebra two_pos hA
  eq_zero_of_unknot _ y hp hp' := eq_zero_of_roundUnknot hA y hp hp'
  exists_smul_eq_of_unknot p z y hz := by
    by_cases hp : p = (0, 1) ∨ p = (0, -1)
    · exact exists_smul_eq_of_finrank_eq_one (finrank_roundUnknot hA hp) hz y
    · exact (hz (eq_zero_of_roundUnknot hA z (fun h => hp (.inl h)) fun h => hp (.inr h))).elim
  bijective_totalEvaluate hE := KhRTwo.bijective_totalEvaluate_of_isSplit hA hE

end FoamCat

end
