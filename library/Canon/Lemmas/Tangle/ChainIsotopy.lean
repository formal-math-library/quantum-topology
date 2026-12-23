import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.MoveIsotopy

/-!
# A step between plane diagrams is a fixed-end isotopy

An isotopy of plane diagrams and each of the three Reidemeister moves of
`Canon.Tangle.DiagramMoves`, in either direction, relate two tangles in one box, and the first is
fixed-end isotopic to a tangle with the image of the second.  This is the single step of the easy
direction of Reidemeister's theorem for tangles.

## Main results

* `TangleB.DiagramIsotopic.exists_fixedEndIsotopic`: an isotopy of diagrams is a fixed-end isotopy
  up to the parametrisations of its two ends.
* `TangleB.exists_fixedEndIsotopic_of_step`: the same for an isotopy of diagrams or a Reidemeister
  move, together with the equality of the boxes.
-/

namespace TangleB

variable {a c : ℕ}

/-- Tangles with isotopic plane diagrams are fixed-end isotopic up to the parametrisation of the
second: the family of the isotopy of diagrams is a fixed-end isotopy between a tangle with the
image of the first and a tangle with the image of the second. -/
theorem DiagramIsotopic.exists_fixedEndIsotopic {D D' : TangleB a c} (h : D.DiagramIsotopic D') :
    ∃ D'' : TangleB a c, D''.carrier = D'.carrier ∧ D.FixedEndIsotopic D'' := by
  obtain ⟨-, -, F, hF, hE, -, hw0, hh0, hc0, hc1⟩ := h
  obtain ⟨D'', hD'', hiso⟩ := exists_fixedEndIsotopic_of_carrier_eq hw0.symm hh0.symm hc0.symm
    (⟨F, hF, hE, .refl _, .refl _⟩ : (F 0).FixedEndIsotopic (F 1))
  exact ⟨D'', hD''.trans hc1, hiso⟩

/-- Two tangles related by an isotopy of plane diagrams or by a Reidemeister move lie in the same
box, and the first is fixed-end isotopic to a tangle with the image of the second. -/
theorem exists_fixedEndIsotopic_of_step {D D' : TangleB a c}
    (h : D.DiagramIsotopic D' ∨ D.IsCurlMove false D' ∨ D.IsCurlMove true D' ∨
      D.IsTangencyMove D' ∨ D.IsTriplePointMove D') :
    D.width = D'.width ∧ D.height = D'.height ∧
      ∃ D'' : TangleB a c, D''.carrier = D'.carrier ∧ D.FixedEndIsotopic D'' := by
  have curl : ∀ {positive : Bool}, D.IsCurlMove positive D' →
      D.width = D'.width ∧ D.height = D'.height ∧
        ∃ D'' : TangleB a c, D''.carrier = D'.carrier ∧ D.FixedEndIsotopic D'' := by
    rintro positive (h | h)
    · obtain ⟨p, q, hA, -⟩ := id h
      exact ⟨hA.1, hA.2.1, h.exists_fixedEndIsotopic⟩
    · obtain ⟨p, q, hA, -⟩ := id h
      exact ⟨hA.1.symm, hA.2.1.symm,
        exists_fixedEndIsotopic_carrier_symm hA.1 hA.2.1 h.exists_fixedEndIsotopic⟩
  rcases h with h | h | h | h | h
  · exact ⟨h.1, h.2.1, h.exists_fixedEndIsotopic⟩
  · exact curl h
  · exact curl h
  · rcases h with h | h
    · obtain ⟨p, q, hA, -⟩ := id h
      exact ⟨hA.1, hA.2.1, h.exists_fixedEndIsotopic⟩
    · obtain ⟨p, q, hA, -⟩ := id h
      exact ⟨hA.1.symm, hA.2.1.symm,
        exists_fixedEndIsotopic_carrier_symm hA.1 hA.2.1 h.exists_fixedEndIsotopic⟩
  · obtain ⟨p, q, hA, -⟩ := id h
    exact ⟨hA.1, hA.2.1, h.exists_fixedEndIsotopic⟩

end TangleB
