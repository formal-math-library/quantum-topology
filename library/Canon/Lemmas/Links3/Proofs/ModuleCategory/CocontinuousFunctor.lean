import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Identity
import Canon.Published3.ModuleCategory.CocontinuousModuleFunctor

/-!
# Cocontinuous module functors

The proofs and the official version have the same category of cocontinuous module functors, the
structure isomorphisms being written in the two directions.

## Main definitions and results

* `Published3.Links.CocontinuousFunctor.equivalence`: the isomorphism of the two categories.
* `Published3.Links.CocontinuousFunctor.equivalence_idObj`: the identity functors correspond.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.CocontinuousFunctor

universe u

variable (k : Type u) [Field k] (C : Type (u + 1)) [Category.{u} C] [MonoidalCategory C]
  (M : Type (u + 1)) [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]

/-- **Cocontinuous module functors.**  The two categories have the same objects and morphisms. -/
def equivalence :
    Canon.CocontinuousModuleFunctor k C M L ≌ Published3.CocontinuousModuleFunctor k C M L where
  functor :=
    { obj := fun F => ⟨⟨F.obj.functor⟩, F.obj.additive, F.obj.linear, F.property⟩
      map := fun α => ObjectProperty.homMk ⟨α.hom.natTrans, α.hom.comm⟩ }
  inverse :=
    { obj := fun F => Canon.CocontinuousModuleFunctor.of F.obj.toFunctor
        ⟨F.property.1, F.property.2.1, F.property.2.2⟩
      map := fun α => ObjectProperty.homMk ⟨α.hom.natTrans, α.hom.comm⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- **The identity** of a module category as a cocontinuous module functor. -/
theorem equivalence_idObj :
    ((equivalence k C M M).functor.obj (Canon.CocontinuousModuleFunctor.idObj k C M)).obj =
      ⟨𝟭 M⟩ :=
  rfl

end Published3.Links.CocontinuousFunctor
