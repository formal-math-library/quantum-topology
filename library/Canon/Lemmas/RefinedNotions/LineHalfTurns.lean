/-
The lines of a defect theory and the half turns of its 2-morphisms.
-/
import Canon.DefectTQFT.Gray.Diagram

/-!
# Lines and half turns

The cylinders over the vertices of the computad of defect data give lines that point down. The dual
of a 2-morphism is its half turn, which exchanges the two stacks of surfaces and turns the lines
over. The lines that arise in this way are exactly those of `DefectTQFT.LineLabel`.

## Main results

* `RefinedNotions.exists_line_iff_halfTurn`: the lines are the smallest family that holds the vertices
  and is closed under the half turn.
-/

universe u

open DefectTQFT

namespace RefinedNotions

variable {D : DefectData₃.{u}} {a b : D.D3}

/-- **The lines are the smallest family with duals.** A label `X` and an orientation `η` belong to a
line from `f` to `g` exactly if `F f g X η` holds for every family `F` of labelled, oriented lines
between stacks of surfaces that holds the vertices of the computad, drawn downwards, and with each
line also its half turn, from the second stack to the first with the opposite orientation. -/
theorem exists_line_iff_halfTurn (f g : SurfaceWord D a b) (X : D.D1) (η : ℤˣ) :
    (∃ l : LineLabel f g, l.label = X ∧ l.sign = η) ↔
      ∀ F : SurfaceWord D a b → SurfaceWord D a b → D.D1 → ℤˣ → Prop,
        (∀ h k (v : LineVertex h k), F h k v.label (-1)) →
        (∀ h k Y ε, F h k Y ε → F k h Y (-ε)) → F f g X η := by
  constructor
  · rintro ⟨⟨X, ε, h⟩, rfl, rfl⟩ F hF hF'
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact hF' g f X (-1) (hF g f ⟨X, h.trans (if_pos rfl)⟩)
    · exact hF f g ⟨X, h.trans (if_neg (by decide))⟩
  · refine fun h => h (fun h k Y ε => ∃ l : LineLabel h k, l.label = Y ∧ l.sign = ε)
      (fun h k v => ⟨⟨v.label, -1, v.fold_eq.trans (if_neg (by decide)).symm⟩, rfl, rfl⟩) ?_
    rintro h k _ _ ⟨⟨Y, ε, e⟩, rfl, rfl⟩
    refine ⟨⟨Y, -ε, e.trans ?_⟩, rfl, rfl⟩
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

end RefinedNotions
