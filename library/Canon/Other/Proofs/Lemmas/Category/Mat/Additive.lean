import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Additivity of the extension of a functor to formal direct sums

An additive functor extended entrywise to matrices is additive.
-/

namespace CategoryTheory

variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]

/-- An additive functor stays additive on matrices. -/
instance Functor.mapMat_additive (F : C ⥤ D) [F.Additive] : F.mapMat_.Additive where
  map_add {M N f g} := Mat_.hom_ext _ _ fun i j =>
    (congrArg F.map (Mat_.add_apply f g i j)).trans F.map_add

end CategoryTheory
