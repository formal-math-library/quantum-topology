/-
A primitive tenth root of unity in the field with eleven elements.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# A primitive tenth root of unity in the field with eleven elements

The Turaev–Viro state sums of level `5` are taken at a primitive tenth root of unity `A` of a
field.  The field `ZMod 11` has such roots, for instance `7`, with the inverse `8`; there the
state sums of a small triangulation are evaluated by a finite computation, and this gives values
at a root of unity, at the level `5`, of the kind that the sources consider.
-/

namespace TuraevViro

/-- The number `11` is prime, so that `ZMod 11` is a field. -/
theorem fact_prime_eleven : Fact (Nat.Prime 11) :=
  ⟨by norm_num⟩

/-- The residue `7`, whose inverse is `8`, is a primitive tenth root of unity modulo `11`: its
powers are `7, 5, 2, 3, 10, 4, 6, 9, 8, 1`. -/
theorem isPrimitiveRoot_seven_zmod_eleven :
    IsPrimitiveRoot (Units.mk (7 : ZMod 11) 8 (by decide) (by decide)) 10 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by ext; decide) ?_
  intro l hl hl' h
  have h' := congrArg Units.val h
  interval_cases l <;> revert h' <;> decide

end TuraevViro
