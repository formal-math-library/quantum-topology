/-
The internal Hom functor out of an object of a module category is a module functor.
-/
import Canon.Lemmas.Ostrik.Functor

/-!
# The lineator of the internal Hom functor

Let a monoidal category `C` act on a category `M`, with a choice `ih` of internal Homs out of
an object `m`. The morphism

`TensorCat.Ostrik.tau ih X n : X ⊗ Hom(m, n) ⟶ Hom(m, X ⊙ₗ n)`

is the one whose evaluation is the evaluation of `Hom(m, n)` acted on by `X` (`tau_ev`). It is
natural in `X` and `n`, compatible with the associativity and unit constraints of the action,
and a morphism of right modules over the algebra `Hom(m, m)`. It is an isomorphism when `X`
has a dual (`isIso_tau`), because `X ⊗ Hom(m, n)` is then an internal Hom from `m` to
`X ⊙ₗ n`.
-/

universe v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TensorCat.Ostrik

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {m : M} (ih : ∀ n : M, InternalHom C m n)

/-- The lineator of the internal Hom functor: the morphism `X ⊗ Hom(m, n) ⟶ Hom(m, X ⊙ₗ n)`
whose evaluation is the evaluation of `Hom(m, n)` acted on by `X`. -/
def tau (X : C) (n : M) : X ⊗ (ih n).obj ⟶ (ih (X ⊙ₗ n)).obj :=
  (ih (X ⊙ₗ n)).homEquiv _ ((αₗ X (ih n).obj m).hom ≫ X ⊴ₗ (ih n).ev)

/-- The evaluation of the lineator is the evaluation of `Hom(m, n)` acted on by `X`. -/
@[reassoc]
theorem tau_ev (X : C) (n : M) :
    tau ih X n ⊵ₗ m ≫ (ih (X ⊙ₗ n)).ev = (αₗ X (ih n).obj m).hom ≫ X ⊴ₗ (ih n).ev :=
  InternalHom.homEquiv_actionHomLeft_comp_ev _ _

/-- The lineator is natural in the acting object. -/
@[reassoc]
theorem tau_naturality_left {X X' : C} (f : X ⟶ X') (n : M) :
    f ▷ (ih n).obj ≫ tau ih X' n = tau ih X n ≫ ihomMap ih (f ⊵ₗ n) := by
  apply (ih (X' ⊙ₗ n)).hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, tau_ev, comp_actionHomLeft, Category.assoc,
    ihomMap_ev, tau_ev_assoc, whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, action_exchange]

/-- The lineator is natural in the object acted on. -/
@[reassoc]
theorem tau_naturality_right (X : C) {n n' : M} (g : n ⟶ n') :
    X ◁ ihomMap ih g ≫ tau ih X n' = tau ih X n ≫ ihomMap ih (X ⊴ₗ g) := by
  apply (ih (X ⊙ₗ n')).hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, tau_ev, comp_actionHomLeft, Category.assoc,
    ihomMap_ev, tau_ev_assoc, whiskerLeft_actionHomLeft, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ← actionHomRight_comp, ← actionHomRight_comp, ihomMap_ev]

/-- The lineator is compatible with the associativity constraints. -/
@[reassoc]
theorem tau_associativity (X Y : C) (n : M) :
    tau ih (X ⊗ Y) n ≫ ihomMap ih (αₗ X Y n).hom =
      (α_ X Y (ih n).obj).hom ≫ X ◁ tau ih Y n ≫ tau ih X (Y ⊙ₗ n) := by
  apply (ih (X ⊙ₗ Y ⊙ₗ n)).hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, ihomMap_ev, tau_ev_assoc, comp_actionHomLeft,
    comp_actionHomLeft, Category.assoc, Category.assoc, tau_ev, whiskerLeft_actionHomLeft,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp, tau_ev,
    actionHomRight_comp, associator_actionHom_assoc, tensor_actionHomRight, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The lineator is compatible with the unit constraints. -/
theorem tau_unitality (n : M) :
    (λ_ (ih n).obj).hom = tau ih (𝟙_ C) n ≫ ihomMap ih (λₗ n).hom := by
  apply (ih n).hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, ihomMap_ev, tau_ev_assoc, leftUnitor_actionHom,
    Category.assoc, actionUnitIso_hom_naturality]

/-- The lineator is a morphism of right modules over the algebra of internal endomorphisms. -/
@[reassoc]
theorem tau_ract (X : C) (n : M) :
    tau ih X n ▷ (ih m).obj ≫ ract ih (X ⊙ₗ n) =
      (α_ X (ih n).obj (ih m).obj).hom ≫ X ◁ ract ih n ≫ tau ih X n := by
  apply (ih (X ⊙ₗ n)).hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, ract_ev, whiskerRight_actionHomLeft, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, ← action_exchange_assoc, tau_ev,
    comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc, tau_ev,
    whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← actionHomRight_comp, ract_ev, actionHomRight_comp, actionHomRight_comp,
    associator_actionHom_assoc, tensor_actionHomRight, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- The evaluation of the internal Hom `X ⊗ Hom(M₁, M₂)` from `M₁` to `X ⊙ₗ M₂`, for an object
`X` with a dual, is the evaluation of `Hom(M₁, M₂)` acted on by `X`. -/
theorem _root_.TensorCat.InternalHom.tensorLeft_ev {M₁ M₂ : M} (h : InternalHom C M₁ M₂)
    (X X' : C) [ExactPairing X X'] :
    (InternalHom.tensorLeft h X X').ev = (αₗ X h.obj M₁).hom ≫ X ⊴ₗ h.ev := by
  -- the inverse of the adjunction bijection is acting by `X'`, followed by the counit
  have hsymm : ∀ g : (X ⊗ h.obj) ⊙ₗ M₁ ⟶ X ⊙ₗ M₂,
      (InternalHom.actionHomEquiv X X' ((X ⊗ h.obj) ⊙ₗ M₁) M₂).symm g =
        X' ⊴ₗ g ≫ (αₗ X' X M₂).inv ≫ ε_ X X' ⊵ₗ M₂ ≫ (λₗ M₂).hom := fun g => rfl
  have ht : (tensorLeftHomEquiv (X ⊗ h.obj) X X' h.obj).symm (𝟙 (X ⊗ h.obj)) =
      (α_ X' X h.obj).inv ≫ ε_ X X' ▷ h.obj ≫ (λ_ h.obj).hom := by
    simp [tensorLeftHomEquiv]
  have ha : (α_ X' X h.obj).inv ⊵ₗ M₁ = (αₗ X' (X ⊗ h.obj) M₁).hom ≫
      X' ⊴ₗ (αₗ X h.obj M₁).hom ≫ (αₗ X' X (h.obj ⊙ₗ M₁)).inv ≫
        (αₗ (X' ⊗ X) h.obj M₁).inv := by
    have h2 := associator_actionHom X' X h.obj M₁
    rw [← cancel_epi ((α_ X' X h.obj).hom ⊵ₗ M₁), hom_inv_actionHomLeft, reassoc_of% h2]
    simp
  have hr : X' ⊴ₗ X ⊴ₗ h.ev ≫ (αₗ X' X M₂).inv ≫ ε_ X X' ⊵ₗ M₂ ≫ (λₗ M₂).hom =
      (αₗ X' X (h.obj ⊙ₗ M₁)).inv ≫ ε_ X X' ⊵ₗ (h.obj ⊙ₗ M₁) ≫ (λₗ (h.obj ⊙ₗ M₁)).hom ≫
        h.ev := by
    rw [actionUnitIso_hom_naturality, ← action_exchange_assoc, tensor_actionHomRight]
    simp
  -- the evaluation is matched with the identity: unfold the four bijections
  change InternalHom.actionHomEquiv X X' ((X ⊗ h.obj) ⊙ₗ M₁) M₂
    ((αₗ X' (X ⊗ h.obj) M₁).inv ≫ (h.homEquiv (X' ⊗ (X ⊗ h.obj))).symm
      ((tensorLeftHomEquiv (X ⊗ h.obj) X X' h.obj).symm (𝟙 (X ⊗ h.obj))) ≫ 𝟙 M₂) = _
  rw [← Equiv.eq_symm_apply, hsymm, Category.comp_id, InternalHom.homEquiv_symm_apply, ht,
    comp_actionHomLeft, comp_actionHomLeft, ha, whiskerRight_actionHomLeft,
    leftUnitor_actionHom, actionHomRight_comp]
  simp only [Category.assoc]
  rw [hr]
  simp

/-- The lineator is an isomorphism at an object with a dual. -/
theorem isIso_tau (X X' : C) [ExactPairing X X'] (n : M) : IsIso (tau ih X n) := by
  obtain ⟨i, hi, -⟩ := InternalHom.existsUnique_iso_ev (InternalHom.tensorLeft (ih n) X X')
    (ih (X ⊙ₗ n))
  have : tau ih X n = i.hom := by
    apply (ih (X ⊙ₗ n)).hom_ext_ev
    exact (tau_ev ih X n).trans ((InternalHom.tensorLeft_ev (ih n) X X').symm.trans hi.symm)
  rw [this]
  exact i.isIso_hom

end TensorCat.Ostrik
