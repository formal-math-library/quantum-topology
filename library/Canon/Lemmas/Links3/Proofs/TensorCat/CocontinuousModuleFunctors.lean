import Canon.DefectTQFT.ModuleCategory.Bicategory
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Composition

/-!
# Composition of cocontinuous module functors

The proofs have a category of module functors that preserve small colimits, with a composition
bifunctor.  Between linear module categories this category is the full subcategory of the official
one on the functors that preserve small colimits, and its composition is that of the official
bicategory of module categories.

## Main definitions

* `Published3.Links.CocontinuousModuleFunctors.equivalence`: the isomorphism of the two categories
  of module functors that preserve small colimits.
* `Published3.Links.CocontinuousModuleFunctors.toHom`: the inclusion into all module functors.

## Main results

* `Published3.Links.CocontinuousModuleFunctors.toHom_comp`: composites agree.
* `Published3.Links.CocontinuousModuleFunctors.toHom_compMapLeft`: so do whiskerings.
* `Published3.Links.CocontinuousModuleFunctors.compFunctor_toHom`: so do the composition bifunctors.
-/

universe w v u u'

open CategoryTheory Limits DefectTQFT

namespace Published3.Links.CocontinuousModuleFunctors

variable {k : Type w} [Field k] {C : Type u'} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Preservation of small colimits, as a property of module functors. -/
def preservesColimits (M N : LinearModuleCat.{w, v, u} k C) : ObjectProperty (M ⟶ N) :=
  fun F => PreservesColimitsOfSize.{v, v} (LinearModuleCat.Hom.functor F)

/-- **Cocontinuous module functors.**  Those of the proofs are the 1-morphisms of the official
bicategory that preserve small colimits, with the same morphisms. -/
def equivalence (M N : LinearModuleCat.{w, v, u} k C) :
    Canon.CocontinuousModuleFunctor k C M.carrier N.carrier ≌
      (preservesColimits M N).FullSubcategory where
  functor :=
    { obj := fun F => ⟨⟨F.obj.functor⟩, F.property⟩
      map := fun α => ObjectProperty.homMk
        ⟨α.hom.natTrans, fun c m => (α.hom.comm c m).symm⟩ }
  inverse :=
    { obj := fun F => Canon.CocontinuousModuleFunctor.of (LinearModuleCat.Hom.functor F.obj)
        ⟨inferInstance, inferInstance, F.property⟩
      map := fun α => ObjectProperty.homMk ⟨α.hom.1, fun c m => (α.hom.2 c m).symm⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The inclusion of the cocontinuous module functors into all module functors. -/
def toHom (M N : LinearModuleCat.{w, v, u} k C) :
    Canon.CocontinuousModuleFunctor k C M.carrier N.carrier ⥤ (M ⟶ N) :=
  (equivalence M N).functor ⋙ (preservesColimits M N).ι

variable {M N P : LinearModuleCat.{w, v, u} k C}

/-- **Composites** of cocontinuous module functors are those of the official bicategory. -/
theorem toHom_comp (F : Canon.CocontinuousModuleFunctor k C M.carrier N.carrier)
    (G : Canon.CocontinuousModuleFunctor k C N.carrier P.carrier) :
    (toHom M P).obj (F.comp G) = (toHom M N).obj F ≫ (toHom N P).obj G :=
  rfl

/-- **Whiskering** with a functor applied afterwards is that of the official bicategory. -/
theorem toHom_compMapLeft {F F' : Canon.CocontinuousModuleFunctor k C M.carrier N.carrier}
    (α : F ⟶ F') (G : Canon.CocontinuousModuleFunctor k C N.carrier P.carrier) :
    (toHom M P).map (Canon.CocontinuousModuleFunctor.compMapLeft α G) =
      Bicategory.whiskerRight ((toHom M N).map α) ((toHom N P).obj G) :=
  rfl

variable (M N P)

/-- **The composition bifunctor** is the restriction of that of the official bicategory. -/
theorem compFunctor_toHom :
    Canon.CocontinuousModuleFunctor.compFunctor ⋙
        (Functor.whiskeringRight _ _ _).obj (toHom M P) =
      toHom M N ⋙ Bicategory.precomposing M N P ⋙
        (Functor.whiskeringLeft _ _ _).obj (toHom N P) :=
  rfl

end Published3.Links.CocontinuousModuleFunctors
