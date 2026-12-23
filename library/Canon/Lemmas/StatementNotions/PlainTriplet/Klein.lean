/-
Plain Hopf pairings whose contraction tells three crossing parallel curves from two.
-/
import Canon.Lemmas.StatementNotions.PlainTriplet.Codes

/-!
# The triplet of Klein's four-group

The permutations of Klein's four-group `K` contain its translations as a normal subgroup, and the
bicharacter of `K` with value `-1` at two different elements other than the unit is invariant
under all of them.  So the functions on the permutations, twice, and their group algebra carry
three plain Hopf pairings that satisfy the identity of a triplet, for which the contractions of
`StatementNotions.PlainTriplet.hexagon` and `StatementNotions.PlainTriplet.bigon` differ.

## Main results

* `StatementNotions.PlainTriplet.isPerfect_kleinChar`.
* `StatementNotions.PlainTriplet.isInvariant_kleinChar`.
-/

open Coalgebra WithConv HopfAlgebra Trisection Module

noncomputable section

namespace StatementNotions.PlainTriplet

open HandleCalculus HandleCalculus.PlainPairings

/-- Klein's four-group. -/
abbrev Klein : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- The sign of two elements: `-1` if they generate the group. -/
def kleinSign (v w : Klein) : ℤ :=
  if v = 1 ∨ w = 1 ∨ v = w then 1 else -1

/-- The bicharacter of Klein's four-group. -/
def kleinChar (v w : Klein) : ℂ :=
  kleinSign v w

theorem isPerfect_kleinChar : IsPerfect kleinChar where
  mul_right v w w' := by
    have : ∀ v w w', kleinSign v (w * w') = kleinSign v w * kleinSign v w' := by decide
    rw [kleinChar, this, Int.cast_mul]
    rfl
  symm v w := by
    have : ∀ v w, kleinSign v w = kleinSign w v := by decide
    rw [kleinChar, this]
    rfl
  sum_eq_zero v hv := by
    have : ∀ v, v ≠ 1 → ∑ w, kleinSign v w = 0 := by decide
    simpa [kleinChar] using congrArg (Int.cast : ℤ → ℂ) (this v hv)
  one_right v := by simp [kleinChar, kleinSign]

/-- The translations. -/
def translation : Klein →* Equiv.Perm Klein :=
  MulAction.toPermHom Klein Klein

theorem translation_injective : Function.Injective translation := fun v w h => by
  simpa [translation] using congrArg (fun x : Equiv.Perm Klein => x 1) h

/-- Every permutation is affine. -/
theorem perm_mul (x : Equiv.Perm Klein) (v w : Klein) : x (v * w) = x v * (x 1)⁻¹ * x w := by
  revert x v w
  decide

theorem isInvariant_kleinChar : IsInvariant translation kleinChar := fun x => by
  refine ⟨x.trans (Equiv.mulRight (x 1)⁻¹), fun v => Equiv.ext fun w => ?_, fun v w => ?_⟩
  · exact perm_mul x v w
  · simp [kleinChar, kleinSign, mul_inv_eq_one]

end StatementNotions.PlainTriplet

end
