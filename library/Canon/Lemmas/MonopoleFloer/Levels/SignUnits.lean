/-
Rings whose units are signs.
-/
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.ZMod.Basic

/-!
# Rings whose units are signs

The generators of a Floer complex are determined up to signs.  We count with coefficients in rings
whose units square to one: the integers and the integers modulo two.
-/

namespace MonopoleFloer.LevelComplex

instance : Fact (∀ u : ℤˣ, u * u = 1) := ⟨Int.units_mul_self⟩

instance : Fact (∀ u : (ZMod 2)ˣ, u * u = 1) := ⟨by decide⟩

/-- Signs square to one. -/
theorem sign_mul_self {R : Type*} [CommRing R] [h : Fact (∀ u : Rˣ, u * u = 1)] (u : Rˣ) :
    (u * u : R) = 1 :=
  congrArg Units.val (h.1 u)

end MonopoleFloer.LevelComplex
