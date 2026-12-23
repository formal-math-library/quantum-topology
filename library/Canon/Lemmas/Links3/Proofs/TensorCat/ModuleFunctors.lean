import Canon.DefectTQFT.ModuleCategory.Bicategory
import Canon.Other.Proofs.Category.Fusion.DualCategory
import Canon.TensorCat.ModuleEnd

/-!
# Identities and composites of module functors

The proofs have identities and composites of the right exact module functors
`Canon.ModuleFunctor`.  For endofunctors of one module category these are the unit object and the
tensor products of the official dual category.  For functors between linear module categories they
are the identity and the composites of the official bicategory of module categories, whose functors
need not be right exact.

## Main definitions

* `Published3.Links.ModuleFunctors.endEquivalence`: the isomorphism of the two dual categories.
* `Published3.Links.ModuleFunctors.endMonoidal`: it is monoidal, with identities as constraints.
* `Published3.Links.ModuleFunctors.homEquiv`: the module functors of the proofs are the right exact
  1-morphisms of the bicategory of module categories.

## Main results

* `Published3.Links.ModuleFunctors.obj_id` and `homEquiv_id`: identities agree.
* `Published3.Links.ModuleFunctors.obj_comp` and `homEquiv_comp`: composites agree.
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory Limits DefectTQFT

namespace Published3.Links.ModuleFunctors

section DualCategory

variable (k : Type w) [Semiring k] (C : Type u') [Category.{v'} C] [MonoidalCategory C]
  (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- **The dual category.**  Both versions have the right exact linear module endofunctors of `M` as
objects and the same natural transformations as morphisms. -/
def endEquivalence : Canon.ModuleFunctor k C M M ≌ TensorCat.ModuleEnd k C M where
  functor :=
    { obj := fun F => ⟨F.functor, F.additive, F.linear, F.rightExact, F.leftLinear⟩
      map := fun α => ⟨α.natTrans, fun c m => (α.comm c m).symm⟩ }
  inverse :=
    { obj := fun F =>
        { functor := F.toFunctor
          leftLinear := F.leftLinear
          additive := F.additive
          linear := F.linear
          rightExact := F.preservesFiniteColimits }
      map := fun α => ⟨α.1, fun c m => (α.2 c m).symm⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- **The identity module functor** is the unit object of the dual category. -/
theorem obj_id : (endEquivalence k C M).functor.obj (Canon.ModuleFunctor.id k C M) =
    𝟙_ (TensorCat.ModuleEnd k C M) :=
  rfl

variable {k C M}

/-- **Composites of module endofunctors** are the tensor products of the dual category. -/
theorem obj_comp (F G : Canon.ModuleFunctor k C M M) :
    (endEquivalence k C M).functor.obj (F.comp G) =
      (endEquivalence k C M).functor.obj F ⊗ (endEquivalence k C M).functor.obj G :=
  rfl

variable (k C M)

/-- The isomorphism of the two dual categories is monoidal, with identities as constraints. -/
def endMonoidal : (endEquivalence k C M).functor.CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f X := (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right X f := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity X Y Z := TensorCat.ModuleEnd.hom_ext fun m => by
    change 𝟙 (X.functor.obj (Y.functor.obj (Z.functor.obj m))) ≫ 𝟙 _ ≫ 𝟙 _ =
      𝟙 _ ≫ X.functor.map (𝟙 _) ≫ 𝟙 _
    simp
  left_unitality X := TensorCat.ModuleEnd.hom_ext fun m => by
    change 𝟙 (X.functor.obj m) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  right_unitality X := TensorCat.ModuleEnd.hom_ext fun m => by
    change 𝟙 (X.functor.obj m) = X.functor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
    simp

end DualCategory

section Bicategory

variable {k : Type w} [Field k] {C : Type u'} [Category.{v'} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The module functors of the proofs between two linear module categories are the right exact
1-morphisms of the official bicategory. -/
def homEquiv (M N : LinearModuleCat.{w, v, u} k C) :
    Canon.ModuleFunctor k C M.carrier N.carrier ≃
      {F : M ⟶ N // PreservesFiniteColimits (LinearModuleCat.Hom.functor F)} where
  toFun F := ⟨⟨F.functor⟩, F.rightExact⟩
  invFun F :=
    { functor := LinearModuleCat.Hom.functor F.1
      rightExact := F.2 }
  left_inv _ := rfl
  right_inv _ := rfl

variable {M N P : LinearModuleCat.{w, v, u} k C}

/-- **The identity module functor** is the identity of the bicategory of module categories. -/
theorem homEquiv_id : (homEquiv M M (Canon.ModuleFunctor.id k C M.carrier)).1 = 𝟙 M :=
  rfl

/-- **Composites of module functors** are those of the bicategory of module categories. -/
theorem homEquiv_comp (F : Canon.ModuleFunctor k C N.carrier P.carrier)
    (G : Canon.ModuleFunctor k C M.carrier N.carrier) :
    (homEquiv M P (F.comp G)).1 = (homEquiv M N G).1 ≫ (homEquiv N P F).1 :=
  rfl

end Bicategory

end Published3.Links.ModuleFunctors
