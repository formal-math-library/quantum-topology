/-
Two notations for the tensor powers of an object.
-/
import Canon.BraidRep.Basic
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.LeftProduct

/-!
# The tensor powers of an object

The powers `Canon.tensorPow` are the official powers `BraidRep.tensorPow`. Rebracketing makes the
powers bracketed to the left, `GluingPattern.tensorPow`, isomorphic to both.

## Main results

* `SharedLemmasB.tensorPow_eq`
* `SharedLemmasB.tensorPowIso`
-/

open CategoryTheory MonoidalCategory FactorizationHomology

universe v u

namespace SharedLemmasB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C)

/-- The two notations stand for the same objects. -/
theorem tensorPow_eq : ∀ n, Canon.tensorPow X n = BraidRep.tensorPow X n
  | 0 => rfl
  | n + 1 => congrArg (X ⊗ ·) (tensorPow_eq n)

/-- The powers bracketed to the left are isomorphic to the official ones by rebracketing. -/
def tensorPowIso (n : ℕ) : GluingPattern.tensorPow X n ≅ BraidRep.tensorPow X n :=
  Bridge.rebracket X n ≪≫ eqToIso (tensorPow_eq X n)

end SharedLemmasB
