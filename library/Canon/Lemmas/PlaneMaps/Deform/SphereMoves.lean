/-
The moves of drawings on the sphere are isotopies.
-/
import Canon.Lemmas.PlaneMaps.Deform.BendVertex
import Canon.Lemmas.PlaneMaps.Deform.Exchange
import Canon.Lemmas.PlaneMaps.Deform.OverInfinity

/-!
# The moves of drawings on the sphere are isotopies

Two drawings that differ by one of the moves of drawings on the sphere show isotopic graphs.

## Main results

* `CategoryTheory.PivotalCategoryB.SphereMove.isotopicDrawings`: a move is an isotopy.
* `CategoryTheory.PivotalCategoryB.isotopicDrawings_of_eqvGen`: so is a sequence of moves.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe t v u

namespace CategoryTheory.PivotalCategoryB

open GraphMarks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {K : Empty → SignedCoupon obj} [PivotalCategoryB C]

/-- **A move of drawings on the sphere is an isotopy.** -/
theorem SphereMove.isotopicDrawings {D D' : drawingRow K [] ⟶ drawingRow K []}
    (h : SphereMove K D D') : IsotopicDrawings K D D' := by
  rw [isotopicDrawings_iff]
  have h₁ : ∀ {a b : List (L × Bool)} {d d' : drawingRow K a ⟶ drawingRow K b},
      LocallyDeforms K d d' → DifferBy K D D' d d' → Deforms (marks K D) (marks K D') := by
    rintro a b d d' hd ⟨p, q, pre, post, rfl, rfl⟩
    exact hd.deforms K p q pre post
  rcases h with ⟨a, a', c, c', d, e, h⟩ | ⟨x, b, h⟩ | ⟨x, b, h⟩ | ⟨x, b, l, φ, h⟩ |
    ⟨x, b, d, rfl, rfl⟩
  · exact h₁ (locallyDeforms_exchange K d e) h
  · exact h₁ (locallyDeforms_zigzag K x b) h
  · exact h₁ (locallyDeforms_zigzag' K x b) h
  · exact h₁ (locallyDeforms_bendVertex K x b l φ) h
  · exact deforms_close K x b d

/-- **Drawings that are joined by moves show isotopic graphs.** -/
theorem isotopicDrawings_of_eqvGen {D D' : drawingRow K [] ⟶ drawingRow K []}
    (h : Relation.EqvGen (SphereMove K) D D') : IsotopicDrawings K D D' := by
  rw [isotopicDrawings_iff]
  induction h with
  | rel D D' h => exact (isotopicDrawings_iff K).1 h.isotopicDrawings
  | refl D => exact ⟨_, .refl _, by simp [funext Mark.map_id]⟩
  | symm D D' _ h => exact h.symm
  | trans D D' D'' _ _ h h' => exact h.trans h'

end CategoryTheory.PivotalCategoryB
