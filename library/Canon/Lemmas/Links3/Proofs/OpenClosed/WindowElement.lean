import Canon.CategoryTheory.Monoidal.FrobeniusAlgebra.WindowElement
import Canon.Lemmas.Frobenius.OpenClosed.Identities

/-!
# The window element of a Frobenius object

The proofs on open-closed surfaces call the composite `η ≫ Δ ≫ μ` of a Frobenius object its handle
(`OpenClosedTFT.StateSum.handle`). It is the official window element
`CategoryTheory.FrobeniusAlgebraIn.windowElement` of the same Frobenius algebra. Frobenius objects
and official Frobenius algebras are the same data.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

universe v u

namespace Published3.Links

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The Frobenius objects of a monoidal category are its official Frobenius algebras, with the same
underlying object, unit, counit, comultiplication and multiplication. -/
def frobeniusObjEquiv : Frob.Obj C ≃ FrobeniusAlgebraIn C where
  toFun X :=
    { Q := X.X
      v := η[X.X]
      v' := ε[X.X]
      w := Δ[X.X]
      w' := μ[X.X]
      frobenius := ⟨(FrobeniusObj.mul_comul' X.X).symm, FrobeniusObj.mul_comul X.X⟩
      counit := ⟨counit_comul X.X, comul_counit X.X⟩
      unit := ⟨one_mul X.X, mul_one X.X⟩
      coassoc := (comul_assoc X.X).symm
      assoc := mul_assoc X.X }
  invFun A :=
    letI : FrobeniusObj A.Q :=
      { one := A.v
        mul := A.w'
        one_mul := A.unit.1
        mul_one := A.unit.2
        mul_assoc := A.assoc
        counit := A.v'
        comul := A.w
        counit_comul := A.counit.1
        comul_counit := A.counit.2
        comul_assoc := A.coassoc.symm
        mul_comul := A.frobenius.2
        mul_comul' := A.frobenius.1.symm }
    ⟨A.Q⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The window element.** The handle of a Frobenius object is the official window element of the
same Frobenius algebra. -/
theorem windowElement_agreement (X : C) [FrobeniusObj X] :
    (frobeniusObjEquiv ⟨X⟩).windowElement = OpenClosedTFT.StateSum.handle X :=
  (Category.assoc _ _ _).symm

end Published3.Links
