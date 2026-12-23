import Canon.TensorCat.QuotientBraided

/-!
# The braiding of the quotient by a tensor ideal: basic properties

The quotient functor of a linear braided monoidal category by a tensor ideal sends the braiding
to the braiding, so that it is a braided functor; the quotient of a symmetric category is
symmetric; and the automorphism of the identity induced on the quotient is computed on
representatives.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

namespace TensorIdeal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (I : TensorIdeal k C)

section Braided

variable [BraidedCategory C]

/-- The braiding of two objects of the quotient is the class of the braiding of their
underlying objects. -/
theorem Quotient.braiding_hom (X Y : I.Quotient) :
    (β_ X Y).hom = I.quotientFunctor.map (β_ X.as Y.as).hom := rfl

/-- The quotient functor by a tensor ideal of a braided category is a braided functor. -/
instance quotientFunctor_braided : I.quotientFunctor.Braided where
  braided X Y := by
    change I.quotientFunctor.map (𝟙 (X ⊗ Y)) ≫ I.quotientFunctor.map (β_ X Y).hom =
      I.quotientFunctor.map (β_ X Y).hom ≫ I.quotientFunctor.map (𝟙 (Y ⊗ X))
    simp

end Braided

/-- The quotient of a symmetric linear monoidal category by a tensor ideal is symmetric. -/
instance Quotient.symmetricCategory [SymmetricCategory C] : SymmetricCategory I.Quotient where
  symmetry := by
    rintro ⟨X⟩ ⟨Y⟩
    change I.quotientFunctor.map (β_ X Y).hom ≫ I.quotientFunctor.map (β_ Y X).hom =
      I.quotientFunctor.map (𝟙 (X ⊗ Y))
    rw [← Functor.map_comp, SymmetricCategory.symmetry]

end TensorIdeal

end CategoryTheory
