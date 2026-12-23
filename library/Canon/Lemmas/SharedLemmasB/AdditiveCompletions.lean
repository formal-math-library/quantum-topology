/-
The two completions of a linear monoidal category under finite direct sums.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Completion
import Canon.TensorCat.AdditiveCompletion.Basic

/-!
# The completion under finite direct sums, with and without the tensor product

The completion `TensorCat.additiveCompletion C` of a linear monoidal category `C` is the completion
`CategoryTheory.AdditiveCompletion C` of the preadditive category `C` with its tensor product.

## Main results

* `SharedLemmasB.AdditiveCompletions.monoidalCategory_eq`: the two tensor products are equal.
* `SharedLemmasB.AdditiveCompletions.exists_equivalence`: the two completions are equivalent monoidal
  categories, by an additive functor that is the identity on objects.
-/

open CategoryTheory

universe w v u

namespace SharedLemmasB.AdditiveCompletions

variable {k : Type w} [Field k] (C : LinearMonoidalCat.{w, v, u} k)

/-- The tensor product of the completion of a linear monoidal category is that of the completion of
the preadditive category. -/
theorem monoidalCategory_eq : (TensorCat.additiveCompletion C).monoidalCategory =
    (Mat_.monoidalCategory C : MonoidalCategory (AdditiveCompletion C)) :=
  (Mat_.monoidalCategory_eq C).symm

/-- The completion of a linear monoidal category and the completion of the preadditive category are
equivalent as preadditive monoidal categories: every finite family of objects goes to itself. -/
theorem exists_equivalence :
    ∃ (F : (TensorCat.additiveCompletion C).carrier ⥤ AdditiveCompletion C) (_ : F.Monoidal),
      F.IsEquivalence ∧ F.Additive ∧ ∀ X, F.obj X = X := by
  have key (m : MonoidalCategory (AdditiveCompletion C)) (hm : m = Mat_.monoidalCategory C) :
      ∃ (F : AdditiveCompletion C ⥤ AdditiveCompletion C)
        (_ : @Functor.Monoidal _ _ m _ _ (Mat_.monoidalCategory C) F),
        F.IsEquivalence ∧ F.Additive ∧ ∀ X, F.obj X = X := by
    subst hm
    exact ⟨𝟭 _, inferInstance, inferInstance, inferInstance, fun _ => rfl⟩
  exact key _ (monoidalCategory_eq C)

end SharedLemmasB.AdditiveCompletions
