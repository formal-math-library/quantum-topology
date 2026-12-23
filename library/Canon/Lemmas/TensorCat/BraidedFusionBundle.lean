/-
The two forms of a braided fusion category: a structure on a category and a bundled category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.BraidedEquivalenceBicategory
import Canon.TensorCat.BraidedFusion

/-!
# Bundled braided fusion categories

An object of `EqBr` is a category with a structure of braided fusion category in the sense of
`TensorCat.BraidedFusionCategory`, and every such structure gives an object.
-/

universe w v u

namespace CategoryTheory.BraidedFusionCat

open MonoidalCategory

variable {k : Type w} [Field k]

/-- An object carries the structure of a braided fusion category, with its own braiding. -/
theorem exists_braidedFusionCategory (A : BraidedFusionCat.{w, v, u} k) :
    ∃ B : TensorCat.BraidedFusionCategory k A.carrier, B.braiding = A.braided :=
  ⟨⟨A.isFusion, A.braided⟩, rfl⟩

/-- Every structure of a braided fusion category is that of an object with the same category,
tensor product and braiding. -/
theorem exists_eq_braidedFusionCategory {C : Type u} [c : Category.{v} C] [Preadditive C]
    [Linear k C] [m : MonoidalCategory C] (B : TensorCat.BraidedFusionCategory k C) :
    ∃ A : BraidedFusionCat.{w, v, u} k,
      A.carrier = C ∧ HEq A.category c ∧ HEq A.monoidal m ∧ HEq A.braided B.braiding :=
  ⟨@BraidedFusionCat.mk k _ C c _ _ m B.braiding B.isFusion, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end CategoryTheory.BraidedFusionCat
