import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Duals of projective covers

A projective cover of an object `X` is an epimorphism `p : P ⟶ X` from a projective object
that is essential: a morphism `z` to `P` is an epimorphism as soon as `z ≫ p` is one.
Everything is in terms of Mathlib and of `TensorCat.HasFiniteLength`; no notion is defined
here.
-/

namespace SatakePackage.TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

section Projective

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor product of a projective object with an object that has a dual which has a
dual, both on the right, is projective. -/
theorem projective_tensor_of_exactPairing (P Z Z' Z'' : C) [Projective P] [ExactPairing Z Z']
    [ExactPairing Z' Z''] : Projective (P ⊗ Z) := by
  have := Functor.preservesEpimorphisms_of_adjunction (tensorRightAdjunction Z' Z'')
  exact (tensorRightAdjunction Z Z').map_projective P inferInstance

end Projective

end SatakePackage.TensorCat
