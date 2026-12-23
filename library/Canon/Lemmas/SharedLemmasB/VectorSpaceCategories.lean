import Canon.Algebra.Category.FinVect
import Canon.TensorCat.TC.Vect

/-!
# The two categories of finite-dimensional vector spaces

`FinVect k` is the tensor category of finite-dimensional vector spaces over a field, and
`TensorCat.FinTensorCat.vect k` is the same category as a finite tensor category, the unit of the
3-category of finite tensor categories.

## Main result

* `vect_eq_finVect`: objects, morphisms, linear structure and tensor product are the same.
-/

universe u

open CategoryTheory

namespace SharedLemmasB.VectorSpaceCategories

/-- **The finite tensor category of vector spaces is the tensor category of vector spaces**: it has
the same morphisms, sums and multiples of morphisms and tensor product. -/
theorem vect_eq_finVect (k : Type u) [Field k] :
    (TensorCat.FinTensorCat.vect k).carrier = FinVect k ∧
      (TensorCat.FinTensorCat.vect k).category = (inferInstance : Category.{u} (FinVect k)) ∧
      (TensorCat.FinTensorCat.vect k).preadditive = (inferInstance : Preadditive (FinVect k)) ∧
      (TensorCat.FinTensorCat.vect k).linear = (inferInstance : Linear k (FinVect k)) ∧
      (TensorCat.FinTensorCat.vect k).monoidal = (inferInstance : MonoidalCategory (FinVect k)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end SharedLemmasB.VectorSpaceCategories
