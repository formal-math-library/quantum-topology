import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Bimodule
import Canon.Published3.ModuleCategory.TransportBimodule

/-!
# The bimodule category of module functors with small spaces of morphisms

The proofs make the copy of a category of cocontinuous module functors with small spaces of
morphisms a bimodule category by hand.  Its actions and its middle associativity isomorphism are
those of the official transport of the bimodule structure along the equivalence with the copy.

## Main definition

* `Published3.Links.ShrinkBimodule.bimoduleAction`: the bimodule structure before the copy.

## Main results

* `Published3.Links.ShrinkBimodule.shrinkHomsLeftAction_eq`
* `Published3.Links.ShrinkBimodule.shrinkHomsRightAction_eq`
* `Published3.Links.ShrinkBimodule.shrinkMiddle_eq`
-/

open CategoryTheory Limits MonoidalCategory Canon Canon.CocontinuousModuleFunctor
open MonoidalLeftAction MonoidalRightAction

namespace Published3.Links.ShrinkBimodule

universe w v u₁ u₂ u₃ u₄ u₅ v' u u'

section Actions

variable {A : Type u'} [Category.{v'} A] [MonoidalCategory A]

/-- Left actions with the same action on objects and on morphisms and the same isomorphisms are
equal. -/
theorem leftAction_ext {Y : Type*} [Category Y] {S : MonoidalLeftAction A Y}
    (T : MonoidalLeftAction A Y) {h} (h₁ : h = @T.actionHom) {f} (h₂ : f = T.actionAssocIso) {g}
    (h₃ : g = T.actionUnitIso) (hS : S.toMonoidalLeftActionStruct =
      { T.toMonoidalLeftActionStruct with
        actionHom := @h, actionAssocIso := f, actionUnitIso := g }) : S = T := by
  subst h₁ h₂ h₃
  cases S
  cases T
  cases hS
  rfl

/-- Right actions with the same action on objects and on morphisms and the same isomorphisms are
equal. -/
theorem rightAction_ext {Y : Type*} [Category Y] {S : MonoidalRightAction A Y}
    (T : MonoidalRightAction A Y) {h} (h₁ : h = @T.actionHom) {f} (h₂ : f = T.actionAssocIso) {g}
    (h₃ : g = T.actionUnitIso) (hS : S.toMonoidalRightActionStruct =
      { T.toMonoidalRightActionStruct with
        actionHom := @h, actionAssocIso := f, actionUnitIso := g }) : S = T := by
  subst h₁ h₂ h₃
  cases S
  cases T
  cases hS
  rfl

variable {X : Type u} [Category.{v} X] [LocallySmall.{w} X]

/-- **The left action on the copy is the transported one.** -/
theorem shrinkHomsLeftAction_eq [MonoidalLeftAction A X] :
    shrinkHomsLeftAction = transportLeftAction (A := A) (ShrinkHoms.equivalence.{w} X) := by
  let S := shrinkHomsLeftAction (E := A) (X := X)
  let T := transportLeftAction (A := A) (ShrinkHoms.equivalence.{w} X)
  have h₁ : @S.actionHom = @T.actionHom := by
    funext a a' x x' f g
    exact (S.actionHom_def f g).trans (T.actionHom_def f g).symm
  have h₂ : S.actionAssocIso = T.actionAssocIso := funext fun a ↦ funext fun a' ↦ funext fun x ↦
    Iso.ext (congrArg (ShrinkHoms.functor X).map ((congrArg (_ ≫ ·)
      (MonoidalLeftAction.actionHomRight_id a _)).trans (Category.comp_id _)).symm)
  exact leftAction_ext T h₁ h₂ (funext fun x ↦ Iso.ext (Category.comp_id _).symm) rfl

/-- **The right action on the copy is the transported one.** -/
theorem shrinkHomsRightAction_eq [MonoidalRightAction A X] :
    shrinkHomsRightAction = transportRightAction (B := A) (ShrinkHoms.equivalence.{w} X) := by
  let S := shrinkHomsRightAction (E := A) (X := X)
  let T := transportRightAction (B := A) (ShrinkHoms.equivalence.{w} X)
  have h₁ : @S.actionHom = @T.actionHom := by
    funext a a' x x' f g
    exact (S.actionHom_def f g).trans (T.actionHom_def f g).symm
  have h₂ : S.actionAssocIso = T.actionAssocIso := funext fun x ↦ funext fun a ↦ funext fun a' ↦
    Iso.ext (congrArg (ShrinkHoms.functor X).map ((congrArg (_ ≫ ·)
      (MonoidalRightAction.id_actionHomLeft a' _)).trans (Category.comp_id _)).symm)
  exact rightAction_ext T h₁ h₂ (funext fun x ↦ Iso.ext (Category.comp_id _).symm) rfl

end Actions

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₄} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₅} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {L : Type u₃} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
  [MonoidalRightAction D M] [BimoduleCategory k C D M]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  [MonoidalRightAction E L] [BimoduleCategory k C E L]
  [∀ e : E, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight L e)]

/-- The commuting actions on cocontinuous module functors between bimodule categories. -/
@[instance_reducible]
noncomputable def bimoduleAction : BimoduleAction D E (CocontinuousModuleFunctor k C M L) where
  middleAssoc := middleIso
  middleAssoc_naturality_left f F e := hom_ext fun m ↦
    (Category.comp_id _).trans (Category.id_comp _).symm
  middleAssoc_naturality_mid d _ _ g e := hom_ext fun m ↦
    (Category.comp_id _).trans (Category.id_comp _).symm
  middleAssoc_naturality_right d F _ _ h := hom_ext fun m ↦
    (Category.comp_id _).trans (Category.id_comp _).symm
  pentagon_left d d' F e := hom_ext fun m ↦ by
    refine (Category.id_comp _).trans (Eq.trans ?_
      ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)).symm)
    rfl
  pentagon_right d F e e' := hom_ext fun m ↦ by
    refine (Category.id_comp _).trans (Eq.trans ?_
      ((congrArg (_ ≫ ·) ((Category.comp_id _).trans
        (MonoidalRightAction.id_actionHomLeft _ _))).trans (Category.comp_id _)).symm)
    rfl
  triangle_left F e := hom_ext fun m ↦ (Category.id_comp _).trans rfl
  triangle_right d F := hom_ext fun m ↦ (Category.id_comp _).trans rfl

attribute [local instance] bimoduleAction shrinkHomsLeftAction shrinkHomsRightAction

variable [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]

/-- **The middle associativity isomorphism of the copy is the transported one**: it is that of the
official transport of the bimodule structure along the equivalence with the copy. -/
theorem shrinkMiddle_eq (d : D) (X : ShrinkHoms (CocontinuousModuleFunctor k C M L)) (e : E) :
    letI i := ShrinkHoms.equivalence.{v} (CocontinuousModuleFunctor k C M L)
    letI := transportLeftAction (A := D) i
    letI := transportRightAction (B := E) i
    shrinkMiddle d X e = (transportBimodule (A := D) (B := E) i).middleAssoc d X e := by
  let F := ShrinkHoms.fromShrinkHoms X
  let i := ShrinkHoms.equivalence.{v} (CocontinuousModuleFunctor k C M L)
  have h : (actActIso i d F e).hom = (middleIso d F e).hom := hom_ext fun m ↦
    (congrArg₂ (· ≫ ·) (MonoidalRightAction.id_actionHomLeft e (F.obj.functor.obj (m ⊙ᵣ d)))
      (Category.id_comp (𝟙 _))).trans (Category.id_comp _)
  exact Iso.ext (congrArg i.functor.map h.symm)

end Published3.Links.ShrinkBimodule
