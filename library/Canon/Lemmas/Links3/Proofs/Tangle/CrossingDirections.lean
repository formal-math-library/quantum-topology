import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Defs

/-!
# Directions at a crossing

The four ends of strands at a crossing are numbered anticlockwise. An official code names them in
any turn and says whether the strand through the ends `1` and `3` is on top; the codes of the
proofs number them from the end at which the strand underneath enters. This file has the change
from the one to the other.
-/

namespace Published3.Links

/-- Directions `f` at the four ends of a crossing, counted from the one at which the strand
underneath enters: that strand leaves at the opposite end, and the upper one leaves at the next end
if the crossing is positive and at the previous one if it is negative. -/
theorem apply_add_entry (o : Bool) (f : Fin 4 → Bool) (h : ∀ p, f (p + 2) = !f p) (p : Fin 4) :
    f (p + ((if o then 0 else 1) + if f (if o then 0 else 1) then 2 else 0)) =
      ![false, (f 0 == f 1) != o, true, !((f 0 == f 1) != o)] p := by
  revert o f p
  decide

/-- Turning the numbering of the ends at a crossing by `r` turns the end at which the strand
underneath enters, and does not change the sign. -/
theorem entry_add (o o' : Bool) (f f' : Fin 4 → Bool) (h : ∀ p, f (p + 2) = !f p) (r : Fin 4)
    (hf : ∀ p, f' (p + r) = f p) (ho : o' = (o != decide (r = 1 ∨ r = 3))) :
    (if o' then 0 else 1) + (if f' (if o' then 0 else 1) then 2 else 0) =
        ((if o then 0 else 1) + (if f (if o then 0 else 1) then 2 else 0) + r : Fin 4) ∧
      ((f' 0 == f' 1) != o') = ((f 0 == f 1) != o) := by
  subst ho
  obtain rfl : f' = fun p => f (p - r) := funext fun p => by rw [← hf, sub_add_cancel]
  revert o f r
  decide

end Published3.Links
