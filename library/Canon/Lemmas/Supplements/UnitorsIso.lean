/-
The comparison of the two unitors of the unit of a monoidal bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism

/-!
# The two unitors of the unit

The 2-unitors `λ` and `μ` of a monoidal bicategory give a canonical isomorphism between the left
and the right unitor of the unit.

## Main definitions

* `CategoryTheory.Bicategory.TwoUnitors.unitorsIso`: this isomorphism.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

universe w v u

namespace CategoryTheory.Bicategory.TwoUnitors

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}

/-- The canonical comparison `l ≅ r` of the two unitors of the unit. -/
def unitorsIso (ν : TwoUnitors U) : U.lApp U.unit ≅ U.rApp U.unit :=
  let L := U.rApp (S.tensorObj U.unit U.unit)
  let cancel {f g : S.tensorObj U.unit U.unit ⟶ U.unit} (e : L ≫ f ≅ L ≫ g) : f ≅ g :=
    (λ_ _).symm ≪≫ whiskerRightIso (U.rCounitIso _).symm f ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (U.rCounitIso _) g ≪≫ λ_ _
  cancel ((U.rNat (U.lApp U.unit)).symm ≪≫
    whiskerRightIso (ν.lambda U.unit U.unit ≪≫ whiskerLeftIso _ U.lAppTensorUnit.symm ≪≫
      (ν.mu U.unit U.unit).symm) _ ≪≫ U.rNat (U.rApp U.unit))

end CategoryTheory.Bicategory.TwoUnitors
