import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.CategoryTheory.Monoidal.TensorCategory.Grothendieck
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.Subcategory
import Canon.Other.Proofs.Category.Fusion.Subcategory
import Canon.TensorCat.FusionSubcategory

/-!
# Tensor subcategories and fusion subcategories

`Canon.TensorSubcategory C` is a class of objects of a rigid abelian tensor category that contains
the unit object and is closed under tensor products, duals, subobjects, quotients and finite direct
sums.  In a fusion category over an algebraically closed field this is the same as the official
`TensorCat.FusionSubcategory`, where closure under duals is a theorem and subobjects and quotients
are direct summands.

## Main results

* `fusionSubcategoryEquiv`: the fusion subcategories of a fusion category are its tensor
  subcategories.
* `isFusionSubcategory_iff_ofRetracts`: they are the subcategories that
  `Canon.TensorSubcategory.ofRetracts` builds.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace Published3.Links.FusionSubcategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [TensorCat.IsFusion k C]

/-- A tensor subcategory of a fusion category is a fusion subcategory. -/
theorem isFusionSubcategory_prop (S : Canon.TensorSubcategory C) :
    TensorCat.IsFusionSubcategory k S.prop where
  prop_biprod _ hb hX hY := S.prop.prop_of_isLimit_binaryFan hb.isLimit hX hY

variable [IsAlgClosed k] [Canon.IsSemisimpleCategory C]

/-- **Fusion subcategories.**  The fusion subcategories of a fusion category over an algebraically
closed field are its tensor subcategories. -/
def fusionSubcategoryEquiv : TensorCat.FusionSubcategory k C ≃ Canon.TensorSubcategory C where
  toFun S :=
    haveI := S.isFusionSubcategory
    haveI := TensorCat.IsFusionSubcategory.isThickMonoidal k S.obj
    .ofRetracts S.obj (fun _ => TensorCat.IsThickMonoidal.prop_rightDual k S.obj)
      fun _ => TensorCat.IsThickMonoidal.prop_leftDual k S.obj
  invFun S := ⟨S.prop, isFusionSubcategory_prop k S⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A fusion subcategory and the tensor subcategory that corresponds to it have the same
objects. -/
@[simp]
theorem fusionSubcategoryEquiv_prop (S : TensorCat.FusionSubcategory k C) :
    (fusionSubcategoryEquiv k S).prop = S.obj :=
  rfl

/-- The fusion subcategories of a fusion category over an algebraically closed field are the
subcategories that `Canon.TensorSubcategory.ofRetracts` builds. -/
theorem isFusionSubcategory_iff_ofRetracts (P : ObjectProperty C) :
    TensorCat.IsFusionSubcategory k P ↔
      ∃ (Q : ObjectProperty C) (_ : Q.IsMonoidal) (_ : Q.IsStableUnderRetracts)
        (_ : Q.IsClosedUnderFiniteProducts) (hr : ∀ X, Q X → Q Xᘁ) (hl : ∀ X, Q X → Q (ᘁX)),
        (Canon.TensorSubcategory.ofRetracts Q hr hl).prop = P := by
  constructor
  · intro h
    have := TensorCat.IsFusionSubcategory.isThickMonoidal k P
    exact ⟨P, inferInstance, inferInstance, inferInstance,
      fun _ => TensorCat.IsThickMonoidal.prop_rightDual k P,
      fun _ => TensorCat.IsThickMonoidal.prop_leftDual k P, rfl⟩
  · rintro ⟨Q, _, _, _, hr, hl, rfl⟩
    exact isFusionSubcategory_prop k _

end Published3.Links.FusionSubcategory
