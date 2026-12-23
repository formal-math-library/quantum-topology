/-
The signed number of ends of a tangle.
-/
import Canon.Lemmas.Tangle.Ribbon.Generation
import Mathlib.Data.List.Count

/-!
# Tangles keep the signed number of points

A framed oriented tangle between two sign words exists only when the numbers of upward points
minus downward points of the two words agree.

* `TangleB.FramedHom.signedCount_eq`: the statement.
-/

namespace TangleB

/-- The number of upward points of a sign word minus that of downward points. -/
def signedCount (v : List Bool) : ℤ :=
  (v.count false : ℤ) - v.count true

theorem signedCount_append (v w : List Bool) :
    signedCount (v ++ w) = signedCount v + signedCount w := by
  simp only [signedCount, List.count_append, Nat.cast_add]
  ring

/-- **A tangle keeps the signed number of points.** -/
theorem FramedHom.signedCount_eq {v w : List Bool} (f : FramedHom v w) :
    signedCount v = signedCount w := by
  induction isGenerated f with
  | strands v => rfl
  | crossing p s t => cases s <;> cases t <;> rfl
  | cup s => cases s <;> rfl
  | cap s => cases s <;> rfl
  | comp _ _ hf hg => exact hf.trans hg
  | tensor _ _ hf hg => rw [signedCount_append, signedCount_append, hf, hg]

end TangleB
