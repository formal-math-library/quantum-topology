import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Pi

namespace Disc3Model

/-- The 4-cocycle identity, with the three terms of each side in the order of the faces of the
associahedron. -/
def IsCocycle4 (f : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3) : Prop :=
  ∀ a b c d e : ZMod 3,
    f a b c d + f a b (c + d) e + f (a + b) c d e = f b c d e + f a (b + c) d e + f a b c (d + e)

/-- The carry of the addition of two residues mod 3: `1` when their representatives in
`{0, 1, 2}` add up to `3` or more, `0` otherwise (the 2-cocycle of the extension `ℤ/9`). -/
def carry (a b : ZMod 3) : ZMod 3 := if 3 ≤ a.val + b.val then 1 else 0

/-- The cup square of the carry: `(a, b, c, d) ↦ carry a b * carry c d`. -/
def carryCup (a b c d : ZMod 3) : ZMod 3 := carry a b * carry c d

/-- The point mass at `(1, 1, 1, 1)`. -/
def deltaOne (a b c d : ZMod 3) : ZMod 3 := if a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 then 1 else 0

/-- The carry cup square is a 4-cocycle (checked on all 243 quintuples). -/
theorem isCocycle4_carryCup : IsCocycle4 carryCup := by
  unfold IsCocycle4
  decide

/-- The carry cup square is not zero: its value at `(1, 2, 1, 2)` is `1`. -/
theorem carryCup_one_two : carryCup 1 2 1 2 = 1 := by decide

/-- The point mass at `(1, 1, 1, 1)` violates the 4-cocycle identity at `(1, 1, 1, 1, 2)`: the
left side is `1`, the right side `0`. -/
theorem not_isCocycle4_deltaOne : ¬ IsCocycle4 deltaOne := fun h => by
  have := h 1 1 1 1 2
  revert this
  decide

end Disc3Model
