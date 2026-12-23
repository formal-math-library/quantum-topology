import Canon.Other.Proofs.Knot.Tangle.CodeMoves
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso
import Mathlib.Logic.Relation

/-!
# Equivalence of tangle codes by Reidemeister moves

To show that a function of codes is invariant it is enough to compare the two sides of each of
the moves, for planar codes.
-/

namespace Canon

namespace VirtualTangleDiagram

variable {b : ℕ} (D : VirtualTangleDiagram b)

/-- Equivalence of codes by moves and isomorphisms. -/
def MoveEquiv : VirtualTangleDiagram b → VirtualTangleDiagram b → Prop :=
  Relation.EqvGen fun D D' => D.IsIso D' ∨ D.ReidemeisterStep D'

variable {D} {D' : VirtualTangleDiagram b}

/-- An equivalence relation kept by isomorphisms and by each move of planar codes is kept by
equivalence of codes. -/
theorem MoveEquiv.induction {r : VirtualTangleDiagram b → VirtualTangleDiagram b → Prop}
    (hr : Equivalence r)
    (hiso : ∀ E E', E.IsIso E' → r E E')
    (hone : ∀ E E' : VirtualTangleDiagram b,
        E.IsPlanar → E'.IsPlanar → E.IsReidemeisterOne E' → r E E')
    (htwo : ∀ E E' : VirtualTangleDiagram b,
        E.IsPlanar → E'.IsPlanar → E.IsReidemeisterTwo E' → r E E')
    (hthree : ∀ E E' : VirtualTangleDiagram b, E.IsPlanar → E'.IsPlanar → E.IsReidemeisterThree E' →
      r E E')
    (h : D.MoveEquiv D') : r D D' := by
  induction h with
  | rel E E' h =>
    rcases h with h | ⟨E₁, E₂, h₁, h₂, p₁, p₂, hm⟩
    · exact hiso E E' h
    · refine hr.trans (hiso E E₁ h₁) (hr.trans ?_ (hr.symm (hiso E' E₂ h₂)))
      rcases hm with hm | hm | hm | hm | hm | hm
      exacts [hone _ _ p₁ p₂ hm, htwo _ _ p₁ p₂ hm, hthree _ _ p₁ p₂ hm,
        hr.symm (hone _ _ p₂ p₁ hm), hr.symm (htwo _ _ p₂ p₁ hm), hr.symm (hthree _ _ p₂ p₁ hm)]
  | refl E => exact hr.refl E
  | symm E E' _ ih => exact hr.symm ih
  | trans E E' E'' _ _ ih ih' => exact hr.trans ih ih'

end VirtualTangleDiagram

end Canon
