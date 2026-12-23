import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The tensor product of linear categories

For linear categories `C` and `D` over a commutative ring `k`, the tensor product has pairs of
objects as objects and tensor products of spaces of morphisms as spaces of morphisms.
-/

universe w v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory
open scoped TensorProduct

/-- The objects of the tensor product of two linear categories: pairs of objects, as a type
synonym for the product, as their morphisms are not pairs of morphisms. Here `k` may be any
commutative ring; the spaces of morphisms and composition are given by `LinearTensor.category`. -/
@[implicit_reducible]
def LinearTensor (_k : Type w) (C : Type u₁) (D : Type u₂) := C × D

namespace LinearTensor

variable {k : Type w} [CommRing k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- Composition in the tensor product, as a bilinear map: it composes the two factors
separately. -/
noncomputable def compBilin (X Y Z : LinearTensor k C D) :
    (X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd) →ₗ[k]
      (Y.fst ⟶ Z.fst) ⊗[k] (Y.snd ⟶ Z.snd) →ₗ[k] (X.fst ⟶ Z.fst) ⊗[k] (X.snd ⟶ Z.snd) :=
  TensorProduct.map₂ (Linear.comp X.fst Y.fst Z.fst) (Linear.comp X.snd Y.snd Z.snd)

/-- The tensor product of linear categories: a morphism of pairs is an element of the tensor
product of the two spaces of morphisms, and `(f ⊗ g) ≫ (f' ⊗ g') = (f ≫ f') ⊗ (g ≫ g')`. It is
linear, by the instances of `Canon.Category.LinearTensor.Linear`.


-/
noncomputable instance category {k : Type w} [CommRing k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] :
    Category (LinearTensor k C D) where
  Hom X Y := (X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd)
  id X := 𝟙 X.fst ⊗ₜ[k] 𝟙 X.snd
  comp {X Y Z} f g := compBilin X Y Z f g
  id_comp {X Y} f := by
    induction f using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [compBilin]
    | add a b ha hb => simp [ha, hb]
  comp_id {X Y} f := by
    induction f using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [compBilin]
    | add a b ha hb => simp [ha, hb]
  assoc {W X Y Z} f g h := by
    induction f using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul a b =>
      induction g using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => simp [hc, hd]
      | tmul c d =>
        induction h using TensorProduct.induction_on with
        | zero => simp
        | add e f he hf => simp [he, hf]
        | tmul e f => simp [compBilin]

end LinearTensor

end Canon
