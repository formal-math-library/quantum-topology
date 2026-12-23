/-
The undotted part of a drawn Kirby tangle.
-/
import Canon.Lemmas.StatementNotions.DrawnEnds
import Canon.Lemmas.StatementNotions.KirbyDrawing.SimpleCrossings

/-!
# The ends joined by a Kirby tangle

## Main results

* `StatementNotions.Draws.admits_iff`: the undotted arcs of a Kirby tangle join the ends which its
  diagram joins.
-/

open CategoryTheory MonoidalCategory Kirby TangleB
open FurtherTheory.KirbyArcs (arcLabels)

namespace StatementNotions

variable {a c m : ℕ} {K : KirbyTangle a c m}

/-- **The undotted arcs of a Kirby tangle join the ends which its diagram joins.** -/
theorem Draws.admits_iff {α : Type*} [Nonempty α] {p q : ℕ} {D : KirbyDiagram p q} (h : Draws D K)
    {x y : List α} : K.toTangleB.Admits x y ↔ arcLabels D x y := by
  have hp {a c p q : ℕ} {D : KirbyDiagram p q} {K : KirbyTangle a c 0} (h : IsPiece D K)
      {x y : List α} : K.toTangleB.Admits x y ↔ arcLabels D x y := by
    obtain ⟨-, -, -, v, w, F, hF, hK⟩ := h
    exact hK.admits_iff.symm.trans hF.admits_iff
  induction h generalizing x y with
  | id v h => exact hp (isPiece_strands h)
  | crossing o s t h => exact hp (isPiece_crossing h)
  | cup s h => exact hp (isPiece_cup h)
  | cap s h => exact hp (isPiece_cap h)
  | bundleCrossing o m n _ ih => exact ih.trans (arcLabels_simpleCrossings x y)
  | ring v s => exact admits_strands_iff v
  | comp _ _ h _ _ ih₁ ih₂ => exact h.admits_iff.trans (exists_congr fun z => and_congr ih₁ ih₂)
  | tensor _ _ h _ _ ih₁ ih₂ =>
    rw [h.admits_iff]
    simp only [ih₁, ih₂]
    rfl
  | planarIsotopy _ h ih => exact h.freeEndIsotopic.admits_iff.symm.trans ih

end StatementNotions
