/-
A product of two étale algebras is étale.
-/
import Mathlib.RingTheory.Etale.Pi

/-!
# Products of étale algebras

## Main results

* `EtaleCohomology.etale_prod`
-/

universe u

namespace StatementNotions

/-- A product of two étale algebras is étale. -/
lemma EtaleCohomology.etale_prod (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra.Etale A B] [Algebra.Etale A C] :
    Algebra.Etale A (B × C) := by
  let F : Bool → Type u := fun b ↦ cond b B C
  let (b : Bool) : CommRing (F b) := by cases b <;> (dsimp [F]; infer_instance)
  let (b : Bool) : Algebra A (F b) := by cases b <;> (dsimp [F]; infer_instance)
  have (b : Bool) : Algebra.Etale A (F b) := by cases b <;> (dsimp [F]; infer_instance)
  let e : (Π b, F b) ≃ₐ[A] B × C :=
    { toFun f := (f true, f false)
      invFun x := Bool.rec x.2 x.1
      left_inv f := by ext b; cases b <;> rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl
      commutes' _ := rfl }
  exact .of_equiv e

end StatementNotions
