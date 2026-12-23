/-
What tangles with equivalent tangle diagrams have in common: the words of signs on the two
boundary lines, the number of crossings and whether some crossing is positive.
-/
import Canon.Lemmas.Tangle.DiagramEquivalence
import Canon.Lemmas.Tangle.ElementaryDiagram

/-!
# Invariants of equivalent tangle diagrams

Each move between equivalent tangle diagrams keeps the words of signs on the two boundary lines
and the number of crossings, and carries positive crossings to positive crossings, so tangles with
equivalent diagrams agree in these.

## Main results

* `TangleB.DiagramEquivalent.topWord_eq`, `TangleB.DiagramEquivalent.botWord_eq`: the words of
  signs.
* `TangleB.DiagramEquivalent.encard_crossings_eq`: the number of crossings.
* `TangleB.DiagramEquivalent.exists_isPositiveCrossing_iff`: whether a crossing is positive.
-/

namespace TangleB.DiagramEquivalent

variable {a c : ℕ} {T T' : TangleB a c}

/-- Tangles with equivalent diagrams have the same word of signs on the top boundary line. -/
theorem topWord_eq (h : T.DiagramEquivalent T') : T.topWord = T'.topWord :=
  h.apply_eq TangleB.topWord fun _ _ hm => (words_eq_of_move hm).1

/-- Tangles with equivalent diagrams have the same word of signs on the bottom boundary line. -/
theorem botWord_eq (h : T.DiagramEquivalent T') : T.botWord = T'.botWord :=
  h.apply_eq TangleB.botWord fun _ _ hm => (words_eq_of_move hm).2

/-- Tangles with equivalent diagrams have the same number of crossings. -/
theorem encard_crossings_eq (h : T.DiagramEquivalent T') :
    T.crossings.encard = T'.crossings.encard :=
  h.apply_eq (fun S => S.crossings.encard) fun _ _ hm => encard_crossings_eq_of_move hm

/-- Of two tangles with equivalent diagrams, one has no crossing exactly when the other has
none. -/
theorem crossings_eq_empty_iff (h : T.DiagramEquivalent T') :
    T.crossings = ∅ ↔ T'.crossings = ∅ := by
  rw [← Set.encard_eq_zero, ← Set.encard_eq_zero, h.encard_crossings_eq]

/-- Of two tangles with equivalent diagrams, one has a positive crossing exactly when the other
has one. -/
theorem exists_isPositiveCrossing_iff (h : T.DiagramEquivalent T') :
    (∃ x, T.IsPositiveCrossing x) ↔ ∃ x, T'.IsPositiveCrossing x := by
  refine iff_of_eq (h.apply_eq (fun S => ∃ x, S.IsPositiveCrossing x) fun S S' hm => propext ?_)
  obtain ⟨H, r, hH, -, -, -, T₀, hre, hc⟩ := exists_stripMap_of_move hm
  have e : {x | T₀.IsPositiveCrossing x} = H '' {x | S.IsPositiveCrossing x} :=
    Covers.setOf_isPositiveCrossing_eq hc hH
  constructor
  · rintro ⟨x, hx⟩
    have hm : H x ∈ {y | T₀.IsPositiveCrossing y} := e ▸ ⟨x, hx, rfl⟩
    exact ⟨H x, (isPositiveCrossing_congr_orientedCarrier hre.orientedCarrier_eq.symm _).1 hm⟩
  · rintro ⟨y, hy⟩
    have hm : y ∈ {y | T₀.IsPositiveCrossing y} := (isPositiveCrossing_congr_orientedCarrier hre.orientedCarrier_eq.symm _).2 hy
    rw [e] at hm
    obtain ⟨x, hx, -⟩ := hm
    exact ⟨x, hx⟩

end TangleB.DiagramEquivalent
