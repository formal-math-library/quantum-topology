/-
Coend algebras of a braided monoidal category.
-/
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.CoendDictionary

/-!
# The two notions of a coend algebra agree

A coend algebra of a braided monoidal category is `CategoryTheory.BraidedCategory.CoendAlgebra`,
which lists the coend maps, the product and the unit with their laws, and `Canon.CoendAlgebra`,
which has a universal family and an algebra object. They are the same structures: the equivalence
keeps the object, the coend maps, the product and the unit.

## Main definitions

* `SharedLemmasB.coendAlgebraEquiv`.

## Main results

* `SharedLemmasB.coendAlgebraEquiv_ι`, `SharedLemmasB.coendAlgebraEquiv_mul`,
  `SharedLemmasB.coendAlgebraEquiv_one`: the coend maps, the product and the unit are kept.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory

namespace SharedLemmasB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **The two notions of a coend algebra agree.** -/
def coendAlgebraEquiv : CoendAlgebra C ≃ Canon.CoendAlgebra C where
  toFun A :=
    { pt := A.X
      ι := A.ι
      dinatural := fun {V W} _ _ f => (A.dinatural V W f).symm
      isUniversal := fun d => A.universal d.pt d.ι fun _ _ _ _ f => (d.dinatural f).symm
      tensor_hom_ext := fun _ _ h => A.tensor_ext fun V W _ _ => h V W
      monObj :=
        { one := A.one
          mul := A.mul
          one_mul := A.one_mul
          mul_one := A.mul_one
          mul_assoc := A.mul_assoc }
      mul_ι := A.mul_ι
      one_ι := A.one_eq }
  invFun := FactorizationHomology.Bridge.coendOfOther
  left_inv _ := rfl
  right_inv _ := rfl

variable (A : CoendAlgebra C)

/-- The coend maps are kept. -/
theorem coendAlgebraEquiv_ι (V : C) [HasRightDual V] : (coendAlgebraEquiv A).ι V = A.ι V :=
  rfl

/-- The product is kept. -/
theorem coendAlgebraEquiv_mul : (coendAlgebraEquiv A).monObj.mul = A.mul :=
  rfl

/-- The unit is kept. -/
theorem coendAlgebraEquiv_one : (coendAlgebraEquiv A).monObj.one = A.one :=
  rfl

end SharedLemmasB
