import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CompositeExtension
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# Actions by cocontinuous linear endofunctors

An action all of whose translations are cocontinuous and linear is a monoidal functor to
cocontinuous linear endofunctors, for the two orders of composition according to the side, and
conversely.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v v₁ u u₁

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] {K : Type u₁} [Category.{v₁} K] [MonoidalCategory K]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

section Left

variable [MonoidalLeftAction K P]
  (hK : ∀ p : K, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft P p))

/-- The translations of a left action as cocontinuous linear endofunctors. -/
def leftTranslations : K ⥤ (CocontinuousLinearFunctor k P P)ᴹᵒᵖ where
  obj p := mop ⟨MonoidalLeftAction.actionLeft P p, hK p⟩
  map {p q} f := (ObjectProperty.homMk (X := ⟨_, hK p⟩) (Y := ⟨_, hK q⟩)
    ((MonoidalLeftAction.curriedAction K P).map f)).mop
  map_id p := MonoidalOpposite.hom_ext
    (ObjectProperty.hom_ext _ ((MonoidalLeftAction.curriedAction K P).map_id p))
  map_comp f g := MonoidalOpposite.hom_ext
    (ObjectProperty.hom_ext _ ((MonoidalLeftAction.curriedAction K P).map_comp f g))

noncomputable instance : (leftTranslations hK).Monoidal :=
  let F := MonoidalLeftAction.curriedActionMop K P
  Functor.CoreMonoidal.toMonoidal
    { εIso := (ObjectProperty.isoMk _ (Functor.Monoidal.εIso F).unmop).mop
      μIso := fun p q ↦ (ObjectProperty.isoMk _ (Functor.Monoidal.μIso F p q).unmop).mop
      μIso_hom_natural_left := fun f q ↦ by exact MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _
        (congrArg Quiver.Hom.unmop (μ_natural_left F f q)))
      μIso_hom_natural_right :=
          fun p f ↦ by exact MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _
        (congrArg Quiver.Hom.unmop (μ_natural_right F p f)))
      associativity := fun p q r ↦ by exact MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _
        (congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.associativity F p q r)))
      left_unitality := fun p ↦ by exact MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _
        (congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.left_unitality F p)))
      right_unitality := fun p ↦ by exact MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _
        (congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.right_unitality F p))) }

end Left

section Right

variable [MonoidalRightAction K P]
  (hK : ∀ p : K, IsCocontinuousLinear k (MonoidalRightAction.actionRight P p))

/-- The translations of a right action as cocontinuous linear endofunctors. -/
def rightTranslations : K ⥤ CocontinuousLinearFunctor k P P where
  obj p := ⟨MonoidalRightAction.actionRight P p, hK p⟩
  map {p q} f := ObjectProperty.homMk (X := ⟨_, hK p⟩) (Y := ⟨_, hK q⟩)
    ((MonoidalRightAction.curriedAction K P).map f)
  map_id p := ObjectProperty.hom_ext _ ((MonoidalRightAction.curriedAction K P).map_id p)
  map_comp f g := ObjectProperty.hom_ext _ ((MonoidalRightAction.curriedAction K P).map_comp f g)

noncomputable instance : (rightTranslations hK).Monoidal :=
  let F := MonoidalRightAction.curriedAction K P
  Functor.CoreMonoidal.toMonoidal
    { εIso := ObjectProperty.isoMk _ (Functor.Monoidal.εIso F)
      μIso := fun p q ↦ ObjectProperty.isoMk _ (Functor.Monoidal.μIso F p q)
      μIso_hom_natural_left := fun f q ↦ by exact ObjectProperty.hom_ext _ (μ_natural_left F f q)
      μIso_hom_natural_right := fun p f ↦ by exact ObjectProperty.hom_ext _ (μ_natural_right F p f)
      associativity := fun p q r ↦ by
        exact ObjectProperty.hom_ext _ (Functor.LaxMonoidal.associativity F p q r)
      left_unitality := fun p ↦ by
        exact ObjectProperty.hom_ext _ (Functor.LaxMonoidal.left_unitality F p)
      right_unitality := fun p ↦ by
        exact ObjectProperty.hom_ext _ (Functor.LaxMonoidal.right_unitality F p) }

end Right

/-- The functor on monoidal opposites of the inclusion of cocontinuous linear endofunctors. -/
def cocontinuousMopι : (CocontinuousLinearFunctor k P P)ᴹᵒᵖ ⥤ (P ⥤ P)ᴹᵒᵖ where
  obj F := mop F.unmop.obj
  map f := f.unmop.hom.mop

noncomputable instance : (cocontinuousMopι (k := k) (P := P)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun _ _ _ ↦ by
        apply MonoidalOpposite.hom_ext
        ext
        simp [cocontinuousMopι]
      left_unitality := fun _ ↦ by
        apply MonoidalOpposite.hom_ext
        ext
        simp [cocontinuousMopι]
      right_unitality := fun _ ↦ by
        apply MonoidalOpposite.hom_ext
        ext
        simp [cocontinuousMopι] }

/-- A monoidal functor to cocontinuous linear endofunctors composed in the opposite order as a left
action. -/
@[instance_reducible]
noncomputable def leftActionOfCocontinuous
    (G : K ⥤ (CocontinuousLinearFunctor k P P)ᴹᵒᵖ) [G.Monoidal] : MonoidalLeftAction K P :=
  actionOfMonoidalFunctorToEndofunctorMop (G ⋙ cocontinuousMopι)

/-- A monoidal functor to cocontinuous linear endofunctors as a right action. -/
@[instance_reducible]
noncomputable def rightActionOfCocontinuous
    (G : K ⥤ CocontinuousLinearFunctor k P P) [G.Monoidal] : MonoidalRightAction K P :=
  actionOfMonoidalFunctorToEndofunctor (G ⋙ ObjectProperty.ι _)

end Canon
