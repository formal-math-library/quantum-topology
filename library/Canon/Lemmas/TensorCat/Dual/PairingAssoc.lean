/-
The comparison of the internal Hom and the internal co-Hom of a bimodule category.
-/
import Canon.Lemmas.Ostrik.Lineator
import Canon.Lemmas.TensorCat.ActionCounit
import Canon.Lemmas.TensorCat.Dual.CohomCovariant
import Canon.TensorCat.Bimodule

/-!
# The comparison `[m₁, m] ⊙ₗ m' ⟶ m ⊙ᵣ ⟨m₁, m'⟩`

Let `M` be a bimodule category, with a left action of `A` and a right action of `B`, and let
`ih` and `ch` be choices of internal Homs `[m₁, m]` in `A` (`TensorCat.InternalHom`) and of
internal co-Homs `⟨m₁, m⟩` in `B` (`TensorCat.CoHom`). The coevaluation
`m' ⟶ m₁ ⊙ᵣ ⟨m₁, m'⟩`, the middle associator and the evaluation `[m₁, m] ⊙ₗ m₁ ⟶ m` compose
to a morphism

`TensorCat.pairingAssoc ih ch m₁ m m' : [m₁, m] ⊙ₗ m' ⟶ m ⊙ᵣ ⟨m₁, m'⟩`.

It is compatible with the lineators of the internal Hom for the left action
(`TensorCat.pairingAssoc_tau`) and of the internal co-Hom for the right action
(`TensorCat.pairingAssoc_sigma`), and the coevaluation of `⟨m, m'⟩` is the unit of `[m, m]`
followed by it (`TensorCat.unit_pairingAssoc`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

variable {A B : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] {M : Type u} [Category.{v} M] [MonoidalLeftAction A M]
  [MonoidalRightAction B M] [BimoduleCategory A B M]

variable (ih : ∀ m₁ m : M, InternalHom A m₁ m) (ch : ∀ m₁ m : M, CoHom B m₁ m)

/-- The comparison `[m₁, m] ⊙ₗ m' ⟶ m ⊙ᵣ ⟨m₁, m'⟩` of the internal Hom and the internal
co-Hom of a bimodule category: the coevaluation `m' ⟶ m₁ ⊙ᵣ ⟨m₁, m'⟩` acted on by
`[m₁, m]`, the inverse of the middle associator, and the evaluation `[m₁, m] ⊙ₗ m₁ ⟶ m`
acted on by `⟨m₁, m'⟩`. -/
def pairingAssoc (m₁ m m' : M) : (ih m₁ m).obj ⊙ₗ m' ⟶ m ⊙ᵣ (ch m₁ m').obj :=
  (ih m₁ m).obj ⊴ₗ (ch m₁ m').coev ≫
    (BimoduleCategory.middleAssocIso (ih m₁ m).obj m₁ (ch m₁ m').obj).inv ≫
      (ih m₁ m).ev ⊵ᵣ (ch m₁ m').obj

/-- The comparison is compatible with the lineators `⟨m₁, x ⊙ᵣ d⟩ ⟶ ⟨m₁, x⟩ ⊗ d` of the
internal co-Hom for the right action. -/
theorem pairingAssoc_sigma (m₁ m x : M) (d : B) :
    (BimoduleCategory.middleAssocIso (ih m₁ m).obj x d).inv ≫ pairingAssoc ih ch m₁ m x ⊵ᵣ d =
      pairingAssoc ih ch m₁ m (x ⊙ᵣ d) ≫ m ⊴ᵣ CoHom.sigma ch m₁ x d ≫
        (αᵣ m (ch m₁ x).obj d).hom := by
  have e₁ : (ih m₁ m).ev ⊵ᵣ (ch m₁ (x ⊙ᵣ d)).obj ≫ m ⊴ᵣ CoHom.sigma ch m₁ x d =
      ((ih m₁ m).obj ⊙ₗ m₁) ⊴ᵣ CoHom.sigma ch m₁ x d ≫
        (ih m₁ m).ev ⊵ᵣ ((ch m₁ x).obj ⊗ d) :=
    (MonoidalRightAction.action_exchange _ _).symm
  have e₂ := BimoduleCategory.actionHomRight_actionHomRight_middleAssocIso_inv (ih m₁ m).obj m₁ (CoHom.sigma ch m₁ x d)
  have e₃ : (ih m₁ m).ev ⊵ᵣ ((ch m₁ x).obj ⊗ d) ≫ (αᵣ m (ch m₁ x).obj d).hom =
      (αᵣ ((ih m₁ m).obj ⊙ₗ m₁) (ch m₁ x).obj d).hom ≫
        ((ih m₁ m).ev ⊵ᵣ (ch m₁ x).obj) ⊵ᵣ d := by
    rw [MonoidalRightAction.actionHomLeft_tensor]
    simp
  have e₄ : (ih m₁ m).obj ⊴ₗ (αᵣ m₁ (ch m₁ x).obj d).inv ≫
      (BimoduleCategory.middleAssocIso (ih m₁ m).obj m₁ ((ch m₁ x).obj ⊗ d)).inv ≫
        (αᵣ ((ih m₁ m).obj ⊙ₗ m₁) (ch m₁ x).obj d).hom =
      (BimoduleCategory.middleAssocIso (ih m₁ m).obj (m₁ ⊙ᵣ (ch m₁ x).obj) d).inv ≫
        (BimoduleCategory.middleAssocIso (ih m₁ m).obj m₁ (ch m₁ x).obj).inv ⊵ᵣ d := by
    have hp := BimoduleCategory.pentagon_right (ih m₁ m).obj m₁ (ch m₁ x).obj d
    rw [← cancel_epi ((ih m₁ m).obj ⊴ₗ (αᵣ m₁ (ch m₁ x).obj d).hom),
      ← cancel_epi (BimoduleCategory.middleAssocIso (ih m₁ m).obj m₁ ((ch m₁ x).obj ⊗ d)).hom,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.hom_inv_id,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp, Iso.hom_inv_id_assoc,
      reassoc_of% hp, Iso.hom_inv_id_assoc, ← MonoidalRightAction.comp_actionHomLeft,
      Iso.hom_inv_id, MonoidalRightAction.id_actionHomLeft, Category.comp_id]
  have e₅ := BimoduleCategory.actionHomRight_middleAssocIso_inv (ih m₁ m).obj (ch m₁ x).coev d
  unfold pairingAssoc
  simp only [Category.assoc]
  rw [reassoc_of% e₁, ← reassoc_of% e₂, ← MonoidalLeftAction.actionHomRight_comp_assoc,
    CoHom.coev_sigma, MonoidalLeftAction.actionHomRight_comp, Category.assoc, e₃,
    reassoc_of% e₄, reassoc_of% e₅, MonoidalRightAction.comp_actionHomLeft,
    MonoidalRightAction.comp_actionHomLeft]

/-- The comparison is compatible with the lineators `a ⊗ [m₁, m] ⟶ [m₁, a ⊙ₗ m]` of the
internal Hom for the left action. -/
theorem pairingAssoc_tau (a : A) (m₁ m x : M) :
    (αₗ a (ih m₁ m).obj x).hom ≫ a ⊴ₗ pairingAssoc ih ch m₁ m x =
      Ostrik.tau (ih m₁) a m ⊵ₗ x ≫ pairingAssoc ih ch m₁ (a ⊙ₗ m) x ≫
        (BimoduleCategory.middleAssocIso a m (ch m₁ x).obj).hom := by
  have e₁ : Ostrik.tau (ih m₁) a m ⊵ₗ x ≫ (ih m₁ (a ⊙ₗ m)).obj ⊴ₗ (ch m₁ x).coev =
      (a ⊗ (ih m₁ m).obj) ⊴ₗ (ch m₁ x).coev ≫
        Ostrik.tau (ih m₁) a m ⊵ₗ (m₁ ⊙ᵣ (ch m₁ x).obj) :=
    (MonoidalLeftAction.action_exchange _ _).symm
  have e₂ := BimoduleCategory.actionHomLeft_middleAssocIso_inv (Ostrik.tau (ih m₁) a m) m₁ (ch m₁ x).obj
  have e₃ := Ostrik.tau_ev (ih m₁) a m
  have e₄ : (a ⊴ₗ (ih m₁ m).ev) ⊵ᵣ (ch m₁ x).obj ≫
      (BimoduleCategory.middleAssocIso a m (ch m₁ x).obj).hom =
      (BimoduleCategory.middleAssocIso a ((ih m₁ m).obj ⊙ₗ m₁) (ch m₁ x).obj).hom ≫
        a ⊴ₗ ((ih m₁ m).ev ⊵ᵣ (ch m₁ x).obj) := by
    have h := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (ih m₁ m).ev
      (𝟙 (ch m₁ x).obj)
    simpa using h
  have e₅ : (BimoduleCategory.middleAssocIso (a ⊗ (ih m₁ m).obj) m₁ (ch m₁ x).obj).inv ≫
      (αₗ a (ih m₁ m).obj m₁).hom ⊵ᵣ (ch m₁ x).obj ≫
        (BimoduleCategory.middleAssocIso a ((ih m₁ m).obj ⊙ₗ m₁) (ch m₁ x).obj).hom =
      (αₗ a (ih m₁ m).obj (m₁ ⊙ᵣ (ch m₁ x).obj)).hom ≫
        a ⊴ₗ (BimoduleCategory.middleAssocIso (ih m₁ m).obj m₁ (ch m₁ x).obj).inv := by
    have hp := BimoduleCategory.pentagon_left a (ih m₁ m).obj m₁ (ch m₁ x).obj
    rw [Iso.inv_comp_eq, ← reassoc_of% hp, ← MonoidalLeftAction.actionHomRight_comp,
      Iso.hom_inv_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id]
  have e₆ : (a ⊗ (ih m₁ m).obj) ⊴ₗ (ch m₁ x).coev ≫
      (αₗ a (ih m₁ m).obj (m₁ ⊙ᵣ (ch m₁ x).obj)).hom =
      (αₗ a (ih m₁ m).obj x).hom ≫ a ⊴ₗ ((ih m₁ m).obj ⊴ₗ (ch m₁ x).coev) := by
    rw [MonoidalLeftAction.tensor_actionHomRight]
    simp
  unfold pairingAssoc
  simp only [Category.assoc]
  rw [reassoc_of% e₁, reassoc_of% e₂, ← MonoidalRightAction.comp_actionHomLeft_assoc, e₃,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc, e₄, reassoc_of% e₅,
    reassoc_of% e₆, MonoidalLeftAction.actionHomRight_comp,
    MonoidalLeftAction.actionHomRight_comp]

/-- The coevaluation of `⟨m, m'⟩` is the unit `𝟙 ⟶ [m, m]` acting on `m'`, followed by the
comparison `[m, m] ⊙ₗ m' ⟶ m ⊙ᵣ ⟨m, m'⟩`. -/
theorem unit_pairingAssoc (m m' : M) :
    (λₗ m').inv ≫ (ih m m).unit ⊵ₗ m' ≫ pairingAssoc ih ch m m m' = (ch m m').coev := by
  have e₁ : (ih m m).unit ⊵ₗ m' ≫ (ih m m).obj ⊴ₗ (ch m m').coev =
      (𝟙_ A) ⊴ₗ (ch m m').coev ≫ (ih m m).unit ⊵ₗ (m ⊙ᵣ (ch m m').obj) :=
    (MonoidalLeftAction.action_exchange _ _).symm
  have e₂ := BimoduleCategory.actionHomLeft_middleAssocIso_inv (ih m m).unit m (ch m m').obj
  have e₃ := (ih m m).unit_ev
  have e₄ : (λₗ (m ⊙ᵣ (ch m m').obj)).inv ≫
      (BimoduleCategory.middleAssocIso (𝟙_ A) m (ch m m').obj).inv ≫
        (λₗ m).hom ⊵ᵣ (ch m m').obj = 𝟙 _ := by
    rw [← BimoduleCategory.triangle_left, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  have e₅ : (λₗ m').inv ≫ (𝟙_ A) ⊴ₗ (ch m m').coev =
      (ch m m').coev ≫ (λₗ (m ⊙ᵣ (ch m m').obj)).inv :=
    MonoidalLeftAction.actionUnitIso_inv_naturality _
  unfold pairingAssoc
  rw [reassoc_of% e₁, reassoc_of% e₂, ← MonoidalRightAction.comp_actionHomLeft, e₃,
    reassoc_of% e₅, e₄, Category.comp_id]

end TensorCat
