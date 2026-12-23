import Canon.Other.Proofs.Category.SemisimpleLinearCategory
import Canon.Other.Proofs.Lemmas.Category.FGModuleCat.Finite

/-!
# Finite-dimensional vector spaces as a finite semisimple linear category

The unit of the tensor product of finite semisimple linear categories.
-/

universe u

noncomputable section

namespace Canon.SemisimpleLinearCategory

open CategoryTheory

/-- The category of finite-dimensional vector spaces as a finite semisimple linear category.

-/
def vect (k : Type u) [Field k] : SemisimpleLinearCategory.{u, u, u + 1} k where
  carrier := FGModuleCat.{u} k
  finiteDimensional_hom := fun X Y => inferInstanceAs (Module.Finite k (X ⟶ Y))
  finite_simpleClass := IsFiniteCategory.finite_simpleClass (k := k)

end Canon.SemisimpleLinearCategory
