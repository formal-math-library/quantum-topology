import Canon.Other.Proofs.AlgebraicGroup.Representation
import Canon.Other.Proofs.Lemmas.Category.PresentableLinearCategory.Module
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Representations of a trivial group functor

If every group of points is trivial, a representation is a module, so the representations form a
locally presentable category and every restriction between such categories is an equivalence.
-/

open CategoryTheory Limits TensorProduct

noncomputable section

namespace Canon.AlgebraicRep

universe u

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- The underlying module of a representation. -/
@[simps]
def forgetAction : AlgebraicRep G ⥤ ModuleCat.{u} k where
  obj V := V.module
  map f := ModuleCat.ofHom f.hom

theorem action_eq_self [∀ R, Subsingleton (G.obj R)] (V : AlgebraicRep G) (R : CommAlgCat.{u} k)
    (g : G.obj R) (x : R ⊗[k] V.module) : V.action R g x = x := by
  rw [Subsingleton.elim g 1, map_one]
  rfl

/-- A module with the trivial action. -/
def trivial (V : ModuleCat.{u} k) : AlgebraicRep G where
  module := V
  action _ := 1
  natural _ _ _ := rfl

/-- The equivalence of representations of a trivial group functor with modules. -/
def equivalenceOfSubsingleton [∀ R, Subsingleton (G.obj R)] :
    AlgebraicRep G ≌ ModuleCat.{u} k where
  functor := forgetAction G
  inverse :=
    { obj := trivial G
      map := fun {V W} f => (⟨f.hom, fun R g x =>
        (congrArg _ (action_eq_self G (trivial G V) R g x)).trans
          (action_eq_self G (trivial G W) R g _).symm⟩ : trivial G V ⟶ trivial G W) }
  unitIso := NatIso.ofComponents (fun V =>
    { hom := (⟨LinearMap.id, fun R g x =>
        (congrArg _ (action_eq_self G V R g x)).trans
          (action_eq_self G (trivial G V.module) R g _).symm⟩ : V ⟶ trivial G V.module)
      inv := (⟨LinearMap.id, fun R g x =>
        (congrArg _ (action_eq_self G (trivial G V.module) R g x)).trans
          (action_eq_self G V R g _).symm⟩ : trivial G V.module ⟶ V)
      hom_inv_id := hom_ext rfl
      inv_hom_id := hom_ext rfl }) fun f => hom_ext rfl
  counitIso := Iso.refl _

variable [∀ R, Subsingleton (G.obj R)]

theorem isLocallyPresentable_of_subsingleton :
    IsLocallyPresentable.{u} (AlgebraicRep G) := by
  have := isLocallyPresentable_moduleCat k
  exact (equivalenceOfSubsingleton G).symm.isLocallyPresentable

theorem preservesColimits_restrict_of_subsingleton {H : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    [∀ R, Subsingleton (H.obj R)] (α : H ⟶ G) :
    PreservesColimitsOfSize.{u, u} (restrict α) := by
  have e : restrict α ⋙ forgetAction H ≅ forgetAction G := Iso.refl _
  have : (forgetAction H).IsEquivalence := (equivalenceOfSubsingleton H).isEquivalence_functor
  have : (forgetAction G).IsEquivalence := (equivalenceOfSubsingleton G).isEquivalence_functor
  have : (restrict α ⋙ forgetAction H).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  have : (restrict α).IsEquivalence := Functor.isEquivalence_of_comp_right _ (forgetAction H)
  infer_instance

end Canon.AlgebraicRep

end
