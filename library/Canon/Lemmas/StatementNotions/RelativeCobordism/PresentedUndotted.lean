/-
Undotted circles in the place of dotted unknots present the same cobordisms.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnUndotted
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugClass

/-!
# Presented cobordisms and dots

A diagram of a Kirby tangle presents the same cobordisms when its dots are erased: the dotted
unknots are taken with framing `0` in any case.

## Main results

* `StatementNotions.PresentsCobordism.eraseDots`
-/

open TangleB FiniteTypeFoundations Kirby
open StatementNotions.KirbyReading (eraseDots_meridianCircle)

namespace StatementNotions

/-- What a diagram draws is drawn by the diagram without dots. -/
theorem DrawsClass.eraseDots {a b : ℕ} {D : KirbyDiagram a b} {v w : FT} {F : v ⟶ w}
    (h : DrawsClass D F) : DrawsClass (KirbyReading.eraseDots D) F := by
  induction h with
  | id v => exact .id v
  | comp _ _ h h' => exact h.comp h'
  | tensor _ _ h h' => exact h.tensor h'
  | crossing v w => exact .crossing v w
  | crossingInv v w => exact .crossingInv v w
  | cup s => exact .cup s
  | cap s => exact .cap s
  | ring _ h => rwa [eraseDots_meridianCircle] at h

/-- **What a diagram presents is presented by the diagram without dots.** -/
theorem PresentsCobordism.eraseDots {s t : ℕ} {D : KirbyDiagram (2 * s) (2 * t)}
    {x : CobordismClass t s} (h : PresentsCobordism D x) :
    PresentsCobordism (KirbyReading.eraseDots D) x :=
  let ⟨v, w, F, hD, hF⟩ := presentsCobordism_iff.1 h
  presentsCobordism_iff.2 ⟨v, w, F, hD.eraseDots, hF⟩

end StatementNotions
