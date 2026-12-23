/-
Right modules over a monoid object, bundled and as a structure on an object.
-/
import Canon.AlgebraicTopology.SimplicialObject.Bar
import Canon.TensorCat.RightModule

/-!
# Two forms of right modules over a monoid object

`CategoryTheory.RightModObj A Y` is the structure of a right module over the monoid object `A` on
an object `Y` of a monoidal category; `TensorCat.RightMod A` bundles the object with the action.

## Main results

* `bijective_toRightModObj`: the right modules are the objects with such a structure.
-/

namespace SharedLemmasB.RightModuleObjects

open CategoryTheory MonoidalCategory TensorCat

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A]

/-- The underlying object of a right module, with its action. -/
def toRightModObj (M : RightMod A) : Σ Y : C, RightModObj A Y :=
  ⟨M.X, ⟨M.act, M.act_one, M.act_mul⟩⟩

/-- The right modules over `A` are the objects with the structure of a right module over `A`. -/
theorem bijective_toRightModObj : Function.Bijective (toRightModObj A) := by
  refine ⟨?_, fun ⟨Y, a⟩ => ⟨⟨Y, a.smul, a.smul_one, a.smul_mul⟩, rfl⟩⟩
  rintro ⟨X, a, _, _⟩ ⟨Y, b, _, _⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl : a = b := congrArg (fun s : RightModObj A X => s.smul) (eq_of_heq h)
  rfl

end SharedLemmasB.RightModuleObjects
