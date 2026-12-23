/-
Looped actions equivalent to module categories with loops, as maps of attachments.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftModule
import Canon.Lemmas.Supplements.AnnulusTensor.Proofs.Balanced
import Canon.Lemmas.Supplements.AnnulusTensor.Proofs.Transformations
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Looped actions and module categories with loops

An equivalence of a looped action and a module category with loops gives a map between their pairs
of attachments with a braided module category, along which universal shifts can be moved.

* `Supplements.actionMap`: the map.
* `Supplements.isNatural_moduleAttachments`, `Supplements.isNatural_actionAttachments`: the
  isomorphisms of both pairs are natural.
-/

universe w uE

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Canon (BraidedModuleCategory LoopedAction)
open FactorizationHomology.Bridge

noncomputable section

namespace Supplements

attribute [local instance] endofunctorMonoidalCategory

variable {A : Type (w + 1)} [Category.{w} A] [MonoidalCategory A] [BraidedCategory A]
  {N : Type (w + 1)} [Category.{w} N] [MonoidalLeftAction A N]

/-- Attaching two discs in turn is natural in the object to which they are attached. -/
theorem actionHomRight_braiding {n n' : N} (g : n ⟶ n') (a b : A) :
    b ⊴ₗ a ⊴ₗ g ≫ (αₗ b a n').inv ≫ (β_ b a).hom ⊵ₗ n' =
      ((αₗ b a n).inv ≫ (β_ b a).hom ⊵ₗ n) ≫ (a ⊗ b) ⊴ₗ g := by
  rw [Category.assoc, ← MonoidalLeftAction.action_exchange, tensor_actionHomRight_assoc,
    Iso.inv_hom_id_assoc]

variable [BraidedModuleCategory A N] {E : Type uE} [Category.{w} E] {act : A ⥤ E ⥤ E}
  [act.Monoidal] (L : LoopedAction act) {M : Type (w + 1)} [Category.{w} M]
  [MonoidalRightAction A M] {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a}

theorem isNatural_moduleAttachments : IsNatural (moduleAttachments N L) where
  assocOut g a b := (Functor.LaxMonoidal.μ act a b).naturality g
  assocIn g a b := actionHomRight_braiding g a b
  unitOut g := (Functor.OplaxMonoidal.η act).naturality g
  unitIn g := (MonoidalLeftAction.actionUnitIso_hom_naturality g).symm
  loopOut g a := (L.loop a).hom.naturality g
  loopIn g a := BraidedModuleCategory.loop_naturality_right a g

theorem isNatural_actionAttachments
    (hΓ : ∀ {m m' : M} (f : m ⟶ m') (a : A), f ⊵ᵣ a ≫ (Γ m' a).hom = (Γ m a).hom ≫ f ⊵ᵣ a) :
    IsNatural (actionAttachments Γ fun (n : N) (a : A) => BraidedModuleCategory.loop a n) where
  assocOut {m m'} g a b := by
    change (g ⊵ᵣ a) ⊵ᵣ b ≫ (αᵣ m' a b).inv = (αᵣ m a b).inv ≫ g ⊵ᵣ (a ⊗ b)
    simp
  assocIn g a b := actionHomRight_braiding g a b
  unitOut g := (MonoidalRightAction.actionUnitIso_hom_naturality g).symm
  unitIn g := (MonoidalLeftAction.actionUnitIso_hom_naturality g).symm
  loopOut g a := hΓ g a
  loopIn g a := BraidedModuleCategory.loop_naturality_right a g

variable (Γ N) in
open Functor.OplaxRightLinear in
/-- A functor of module categories that takes the loops of an action to those of a module category,
as a map of attachments. -/
def actionMap :
    letI := actionOfMonoidalFunctorToEndofunctor act
    ∀ (Φ : E ⥤ M) [Φ.OplaxRightLinear A] [∀ (X : E) (x : A), IsIso (δᵣ Φ X x)],
      (∀ (X : E) (x : A), Φ.map ((L.loop x).hom.app X) ≫ δᵣ Φ X x =
        δᵣ Φ X x ≫ (Γ (Φ.obj X) x).hom) →
      (moduleAttachments N L).Map
        (actionAttachments Γ fun (n : N) (a : A) => BraidedModuleCategory.loop a n) :=
  letI := actionOfMonoidalFunctorToEndofunctor act
  fun Φ _ _ hl =>
  { left := Φ
    right := 𝟭 N
    mulIso _ _ := Iso.refl _
    braid_comm _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
    oneIso := Iso.refl _
    outIso X x := (asIso (δᵣ Φ X x) :)
    outIso_natural f x := δᵣ_naturality_left Φ f x
    outIso_natural_disc X _ _ f := δᵣ_naturality_right Φ X f
    intoIso _ _ := Iso.refl _
    intoIso_natural _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
    intoIso_natural_disc _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
    assocOut_comm X x y := by
      change Φ.map (αᵣ X x y).inv ≫ δᵣ Φ X (x ⊗ y) ≫ Φ.obj X ⊴ᵣ 𝟙 (x ⊗ y) =
        δᵣ Φ _ y ≫ δᵣ Φ X x ⊵ᵣ y ≫ (αᵣ (Φ.obj X) x y).inv
      rw [MonoidalRightAction.actionHomRight_id, Category.comp_id, δᵣ_associativity_inv]
    assocIn_comm n a b := by
      let t : b ⊙ₗ a ⊙ₗ n ⟶ (a ⊗ b) ⊙ₗ n := ((moduleAttachments N L).assocIn n a b).hom
      change t ≫ 𝟙 _ ≫ 𝟙 (a ⊗ b) ⊵ₗ n = 𝟙 _ ≫ b ⊴ₗ 𝟙 (a ⊙ₗ n) ≫ t
      simp
    unitOut_comm X := by
      change Φ.map (ρᵣ X).hom = δᵣ Φ X (𝟙_ A) ≫ Φ.obj X ⊴ᵣ 𝟙 (𝟙_ A) ≫ (ρᵣ (Φ.obj X)).hom
      rw [MonoidalRightAction.actionHomRight_id, Category.id_comp, δᵣ_unitality_hom]
    unitIn_comm n := by
      change (λₗ n).hom = 𝟙 _ ≫ 𝟙 (𝟙_ A) ⊵ₗ n ≫ (λₗ n).hom
      simp
    loopOut_comm X x := hl X x
    loopIn_comm _ _ := (Category.comp_id _).trans (Category.id_comp _).symm }

end Supplements

end
