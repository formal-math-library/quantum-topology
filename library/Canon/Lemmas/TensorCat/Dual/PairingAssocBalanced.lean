/-
The comparison between the internal Hom and the internal co-Hom of a bimodule category is
natural and compatible with the balancings.
-/
import Canon.Lemmas.TensorCat.Dual.CohomContravariant
import Canon.Lemmas.TensorCat.Dual.HomPairing
import Canon.Lemmas.TensorCat.Dual.PairingAssoc

/-!
# Naturality and balancing of the comparison of internal Hom and co-Hom

Let `M` be a bimodule category, with a monoidal category `A` acting on the left and a
monoidal category `B` acting on the right, and let `ih` be a choice of internal Homs
`Hom(m₁, m)` in `A` and `ch` a choice of internal co-Homs `⟨m₁, m⟩` in `B`. The comparison
`TensorCat.pairingAssoc ih ch m₁ m m' : Hom(m₁, m) ⊙ₗ m' ⟶ m ⊙ᵣ ⟨m₁, m'⟩` relates the two
bracketings of the pairings `(m, m₁) ↦ Hom(m₁, m)` and `(m₁, m') ↦ ⟨m₁, m'⟩` of `M` with its
opposite category. This file proves, in `M` and for arbitrary exact pairings, that

* it is natural in the three variables (`pairingAssoc_ihomMap`, `pairingAssoc_ihomPre`,
  `pairingAssoc_map`);
* it takes the balancing of the internal Hom to the left lineator of the internal co-Hom
  (`pairingAssoc_ihomBalancing`);
* it takes the right lineator of the internal Hom to the balancing of the internal co-Hom
  (`pairingAssoc_ihomRightLineator`).

In the last two statements the left lineator and the balancing of the internal co-Hom are
any morphisms with the stated effect on coevaluations. The file also contains the triangle
identity for acting on the right by an exact pairing in the form used for the left lineator
(`actionRightCounit_zigzag`).

The last section restates the five compatibilities in the form of the clauses of
`TensorCat.IsLaxAssociator`, with the isomorphisms `TensorCat.CoHom.leftLineator` and
`TensorCat.CoHom.balancing` of the internal co-Hom: `pairingAssoc_naturality`,
`pairingAssoc_ihomBalancing_leftLineator`, `pairingAssoc_ihomRightLineator_balancing` and
`pairingAssoc_tau_inv`, next to `TensorCat.pairingAssoc_sigma`. There the lineators of the
internal Hom, which point from the tensor product to the internal Hom, occur through
arbitrary right inverses.
-/

universe v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace TensorCat

section Zigzag

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]

/-- The zigzag identity of an exact pairing, tensored on the right with an object. -/
theorem exactPairing_zigzag_whiskerRight (β β' : B) [ExactPairing β' β] (Q : B) :
    β ◁ ((λ_ Q).inv ≫ η_ β' β ▷ Q ≫ (α_ β' β Q).hom) ≫ (α_ β β' (β ⊗ Q)).inv ≫
      ε_ β' β ▷ (β ⊗ Q) ≫ (λ_ (β ⊗ Q)).hom = 𝟙 (β ⊗ Q) := by
  have h := ExactPairing.coevaluation_evaluation β' β
  calc
    _ = 𝟙 _ ⊗≫ (β ◁ η_ β' β ≫ (α_ β β' β).inv ≫ ε_ β' β ▷ β) ▷ Q ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 (β ⊗ Q) := by
      rw [h]
      monoidal

variable {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction B M]

open MonoidalRightAction

/-- The triangle identity for acting on the right by an exact pairing, with a further object
acting. -/
theorem actionRightCounit_zigzag (β β' : B) [ExactPairing β' β] (m : M) (Q : B) :
    (m ⊙ᵣ β) ⊴ᵣ ((λ_ Q).inv ≫ η_ β' β ▷ Q ≫ (α_ β' β Q).hom) ≫
        (αᵣ (m ⊙ᵣ β) β' (β ⊗ Q)).hom ≫ actionRightCounit β β' m ⊵ᵣ (β ⊗ Q) =
      (αᵣ m β Q).inv := by
  have h₁ : (αᵣ m β (β' ⊗ (β ⊗ Q))).hom ≫ (αᵣ (m ⊙ᵣ β) β' (β ⊗ Q)).hom ≫
      (αᵣ m β β').inv ⊵ᵣ (β ⊗ Q) ≫ (αᵣ m (β ⊗ β') (β ⊗ Q)).inv =
        m ⊴ᵣ (α_ β β' (β ⊗ Q)).inv := by
    have h := actionHom_associator β β' (β ⊗ Q) m
    rw [← cancel_epi (m ⊴ᵣ (α_ β β' (β ⊗ Q)).hom), reassoc_of% h]
    simp [← comp_actionHomLeft_assoc, ← actionHomRight_comp]
  have h₂ : (m ⊴ᵣ ε_ β' β) ⊵ᵣ (β ⊗ Q) =
      (αᵣ m (β ⊗ β') (β ⊗ Q)).inv ≫ m ⊴ᵣ (ε_ β' β ▷ (β ⊗ Q)) ≫ (αᵣ m (𝟙_ B) (β ⊗ Q)).hom := by
    rw [actionHomRight_whiskerRight]
    simp
  have h₃ : (ρᵣ m).hom ⊵ᵣ (β ⊗ Q) = (αᵣ m (𝟙_ B) (β ⊗ Q)).inv ≫ m ⊴ᵣ (λ_ (β ⊗ Q)).hom := by
    rw [actionHom_leftUnitor]
    simp
  rw [actionRightCounit_eq, action_actionHomRight, comp_actionHomLeft, comp_actionHomLeft,
    h₂, h₃]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h₁, ← actionHomRight_comp, ← actionHomRight_comp, ← actionHomRight_comp,
    exactPairing_zigzag_whiskerRight, actionHomRight_id, Category.comp_id]

end Zigzag

variable {A B M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
  [BimoduleCategory A B M] (ih : ∀ m₁ m : M, InternalHom A m₁ m)
  (ch : ∀ m₁ m : M, CoHom B m₁ m)

open BimoduleCategory Ostrik

/-- The pentagon of the middle associator with the associator of the left action, solved for
the inverse middle associator of a tensor product. -/
@[reassoc]
theorem middleAssocIso_inv_comp_actionAssocIso_hom (a a' : A) (m : M) (b : B) :
    (middleAssocIso (a ⊗ a') m b).inv ≫ (αₗ a a' m).hom ⊵ᵣ b =
      (αₗ a a' (m ⊙ᵣ b)).hom ≫ a ⊴ₗ (middleAssocIso a' m b).inv ≫
        (middleAssocIso a (a' ⊙ₗ m) b).inv := by
  have h := pentagon_left a a' m b
  rw [Iso.inv_comp_eq, ← reassoc_of% h]
  simp

/-- The pentagon of the middle associator with the associator of the right action, solved
for the inverse middle associator of a tensor product. -/
@[reassoc]
theorem middleAssocIso_inv_comp_actionAssocIso_hom_right (a : A) (m : M) (b b' : B) :
    (middleAssocIso a m (b ⊗ b')).inv ≫ (αᵣ (a ⊙ₗ m) b b').hom =
      a ⊴ₗ (αᵣ m b b').hom ≫ (middleAssocIso a (m ⊙ᵣ b) b').inv ≫
        (middleAssocIso a m b).inv ⊵ᵣ b' :=
  (BalancedFunctor.ofLeftAction.rightLinear_aux A B M a).2.2.1 m b b'

/-- The comparison is natural in the second variable of the internal Hom. -/
@[reassoc]
theorem pairingAssoc_ihomMap {m m₂ : M} (f : m ⟶ m₂) (m₁ m' : M) :
    ihomMap (ih m₁) f ⊵ₗ m' ≫ pairingAssoc ih ch m₁ m₂ m' =
      pairingAssoc ih ch m₁ m m' ≫ f ⊵ᵣ (ch m₁ m').obj := by
  unfold pairingAssoc
  rw [← MonoidalLeftAction.action_exchange_assoc, actionHomLeft_middleAssocIso_inv_assoc,
    ← MonoidalRightAction.comp_actionHomLeft, ihomMap_ev,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc]

/-- The comparison is natural in the first variable of the internal Hom and of the internal
co-Hom. -/
@[reassoc]
theorem pairingAssoc_ihomPre (m : M) {m₁ m₁' : M} (h : m₁' ⟶ m₁) (m' : M) :
    ihomPre ih h m ⊵ₗ m' ≫ pairingAssoc ih ch m₁' m m' =
      pairingAssoc ih ch m₁ m m' ≫ m ⊴ᵣ CoHom.map ch h (𝟙 m') := by
  unfold pairingAssoc
  rw [← MonoidalLeftAction.action_exchange_assoc, actionHomLeft_middleAssocIso_inv_assoc,
    ← MonoidalRightAction.comp_actionHomLeft, ihomPre_ev,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc,
    ← MonoidalRightAction.action_exchange,
    ← actionHomRight_actionHomRight_middleAssocIso_inv_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, CoHom.coev_map_id_right,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc,
    actionHomRight_middleAssocIso_inv_assoc]

/-- The comparison is natural in the second variable of the internal co-Hom. -/
theorem pairingAssoc_map (m m₁ : M) {m' m'' : M} (g : m' ⟶ m'') :
    (ih m₁ m).obj ⊴ₗ g ≫ pairingAssoc ih ch m₁ m m'' =
      pairingAssoc ih ch m₁ m m' ≫ m ⊴ᵣ CoHom.map ch (𝟙 m₁) g := by
  unfold pairingAssoc
  rw [← MonoidalLeftAction.actionHomRight_comp_assoc, ← CoHom.coev_map_id_left,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc, Category.assoc, Category.assoc,
    actionHomRight_actionHomRight_middleAssocIso_inv_assoc,
    MonoidalRightAction.action_exchange]


/-- The comparison takes the balancing of the internal Hom to the left lineator of the
internal co-Hom and the associator of the right action. The left lineator is any morphism
`lam : ⟨m₁ ⊙ᵣ β', x⟩ ⟶ β ⊗ ⟨m₁, x⟩` that carries the coevaluation of `⟨m₁ ⊙ᵣ β', x⟩` to the
coevaluation of `⟨m₁, x⟩` followed by the coevaluation of the exact pairing. -/
theorem pairingAssoc_ihomBalancing (β β' : B) [ExactPairing β' β] (m m₁ x : M)
    (lam : (ch (m₁ ⊙ᵣ β') x).obj ⟶ β ⊗ (ch m₁ x).obj)
    (hlam : (ch (m₁ ⊙ᵣ β') x).coev ≫ (m₁ ⊙ᵣ β') ⊴ᵣ lam =
      (ch m₁ x).coev ≫ m₁ ⊴ᵣ ((λ_ (ch m₁ x).obj).inv ≫ η_ β' β ▷ (ch m₁ x).obj ≫
        (α_ β' β (ch m₁ x).obj).hom) ≫ (αᵣ m₁ β' (β ⊗ (ch m₁ x).obj)).hom) :
    ihomBalancing ih β β' m₁ m ⊵ₗ x ≫ pairingAssoc ih ch (m₁ ⊙ᵣ β') m x ≫ m ⊴ᵣ lam =
      pairingAssoc ih ch m₁ (m ⊙ᵣ β) x ≫ (αᵣ m β (ch m₁ x).obj).inv := by
  have key : ((ih m₁ (m ⊙ᵣ β)).obj ⊙ₗ m₁) ⊴ᵣ ((λ_ (ch m₁ x).obj).inv ≫
      η_ β' β ▷ (ch m₁ x).obj ≫ (α_ β' β (ch m₁ x).obj).hom) ≫
        (αᵣ ((ih m₁ (m ⊙ᵣ β)).obj ⊙ₗ m₁) β' (β ⊗ (ch m₁ x).obj)).hom ≫
          ((ih m₁ (m ⊙ᵣ β)).ev ⊵ᵣ β') ⊵ᵣ (β ⊗ (ch m₁ x).obj) ≫
            actionRightCounit β β' m ⊵ᵣ (β ⊗ (ch m₁ x).obj) =
      (ih m₁ (m ⊙ᵣ β)).ev ⊵ᵣ (ch m₁ x).obj ≫ (αᵣ m β (ch m₁ x).obj).inv := by
    have h₁ : (αᵣ ((ih m₁ (m ⊙ᵣ β)).obj ⊙ₗ m₁) β' (β ⊗ (ch m₁ x).obj)).hom ≫
        ((ih m₁ (m ⊙ᵣ β)).ev ⊵ᵣ β') ⊵ᵣ (β ⊗ (ch m₁ x).obj) =
          (ih m₁ (m ⊙ᵣ β)).ev ⊵ᵣ (β' ⊗ (β ⊗ (ch m₁ x).obj)) ≫
            (αᵣ (m ⊙ᵣ β) β' (β ⊗ (ch m₁ x).obj)).hom := by
      rw [MonoidalRightAction.actionHomLeft_tensor (ih m₁ (m ⊙ᵣ β)).ev β'
        (β ⊗ (ch m₁ x).obj), Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% h₁, MonoidalRightAction.action_exchange_assoc,
      actionRightCounit_zigzag]
  unfold pairingAssoc
  simp only [Category.assoc]
  rw [← MonoidalRightAction.action_exchange,
    ← actionHomRight_actionHomRight_middleAssocIso_inv_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, hlam,
    ← MonoidalLeftAction.action_exchange_assoc, actionHomLeft_middleAssocIso_inv_assoc,
    ← MonoidalRightAction.comp_actionHomLeft, ihomBalancing_ev,
    MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [← middleAssocIso_inv_comp_actionAssocIso_hom_right_assoc,
    actionHomRight_actionHomRight_middleAssocIso_inv_assoc, key]

/-- The comparison takes the right lineator of the internal Hom and the associator of the
left action to the balancing of the internal co-Hom. The balancing is any morphism
`bal : ⟨a' ⊙ₗ m₁, x⟩ ⟶ ⟨m₁, a ⊙ₗ x⟩` that carries the coevaluation of `⟨a' ⊙ₗ m₁, x⟩` to the
coevaluation of the exact pairing followed by the coevaluation of `⟨m₁, a ⊙ₗ x⟩`. -/
theorem pairingAssoc_ihomRightLineator (a a' : A) [ExactPairing a' a] (m m₁ x : M)
    (bal : (ch (a' ⊙ₗ m₁) x).obj ⟶ (ch m₁ (a ⊙ₗ x)).obj)
    (hbal : (ch (a' ⊙ₗ m₁) x).coev ≫ (a' ⊙ₗ m₁) ⊴ᵣ bal =
      (λₗ x).inv ≫ η_ a' a ⊵ₗ x ≫ (αₗ a' a x).hom ≫ a' ⊴ₗ (ch m₁ (a ⊙ₗ x)).coev ≫
        (middleAssocIso a' m₁ (ch m₁ (a ⊙ₗ x)).obj).inv) :
    (αₗ (ih m₁ m).obj a x).hom ≫ pairingAssoc ih ch m₁ m (a ⊙ₗ x) =
      ihomRightLineator ih a a' m₁ m ⊵ₗ x ≫ pairingAssoc ih ch (a' ⊙ₗ m₁) m x ≫
        m ⊴ᵣ bal := by
  have key : a ⊴ₗ ((λₗ x).inv ≫ η_ a' a ⊵ₗ x ≫ (αₗ a' a x).hom ≫
      a' ⊴ₗ (ch m₁ (a ⊙ₗ x)).coev ≫ (middleAssocIso a' m₁ (ch m₁ (a ⊙ₗ x)).obj).inv) ≫
        (middleAssocIso a (a' ⊙ₗ m₁) (ch m₁ (a ⊙ₗ x)).obj).inv ≫
          actionLeftCounit a a' m₁ ⊵ᵣ (ch m₁ (a ⊙ₗ x)).obj = (ch m₁ (a ⊙ₗ x)).coev := by
    have h₁ := actionHomRight_coevaluation_evaluation a' a x
    rw [← actionLeftCounit_actionObj]
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      MonoidalLeftAction.actionHomRight_inv_hom_assoc]
    rw [actionLeftCounit_naturality, actionLeftCounit_eq]
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc] at h₁ ⊢
    rw [reassoc_of% h₁]
  unfold pairingAssoc
  simp only [Category.assoc]
  rw [← MonoidalRightAction.action_exchange,
    ← actionHomRight_actionHomRight_middleAssocIso_inv_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, hbal,
    ← MonoidalLeftAction.action_exchange_assoc, actionHomLeft_middleAssocIso_inv_assoc,
    ← MonoidalRightAction.comp_actionHomLeft, ihomRightLineator_ev,
    MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.comp_actionHomLeft,
    middleAssocIso_inv_comp_actionAssocIso_hom_assoc,
    ← actionHomRight_middleAssocIso_inv_assoc,
    MonoidalLeftAction.tensor_actionHomRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalLeftAction.actionHomRight_comp_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc, key]

/-! ### The clauses of a lax associator -/

/-- The comparison is natural in its three variables together. -/
theorem pairingAssoc_naturality {m m₂ m₁ m₁' x x' : M} (f : m ⟶ m₂) (g : m₁' ⟶ m₁)
    (h : x ⟶ x') :
    ((ihomMap (ih m₁) f ≫ ihomPre ih g m₂) ⊵ₗ x ≫ (ih m₁' m₂).obj ⊴ₗ h) ≫
        pairingAssoc ih ch m₁' m₂ x' =
      pairingAssoc ih ch m₁ m x ≫ f ⊵ᵣ (ch m₁ x).obj ≫
        m₂ ⊴ᵣ (CoHom.map ch g (𝟙 x) ≫ CoHom.map ch (𝟙 m₁') h) := by
  rw [Category.assoc, pairingAssoc_map, MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
    pairingAssoc_ihomPre_assoc, pairingAssoc_ihomMap_assoc,
    MonoidalRightAction.actionHomRight_comp]

/-- The comparison takes the balancing of the internal Hom to the left lineator
`⟨m₁ ⊙ᵣ β', x⟩ ≅ β ⊗ ⟨m₁, x⟩` of the internal co-Hom and the associator of the right
action. -/
theorem pairingAssoc_ihomBalancing_leftLineator (β β' : B) [ExactPairing β' β] (m m₁ x : M) :
    ihomBalancing ih β β' m₁ m ⊵ₗ x ≫ pairingAssoc ih ch (m₁ ⊙ᵣ β') m x ≫
        m ⊴ᵣ (CoHom.leftLineator ch m₁ x β β').hom =
      pairingAssoc ih ch m₁ (m ⊙ᵣ β) x ≫ (αᵣ m β (ch m₁ x).obj).inv :=
  pairingAssoc_ihomBalancing ih ch β β' m m₁ x _
    ((CoHom.coev_leftLineator_hom ch m₁ x β β').trans
      (by rw [actionRightCoev_eq]))

/-- The comparison takes an inverse of the right lineator of the internal Hom and the
associator of the left action to the balancing `⟨a' ⊙ₗ m₁, x⟩ ≅ ⟨m₁, a ⊙ₗ x⟩` of the
internal co-Hom. -/
theorem pairingAssoc_ihomRightLineator_balancing (a a' : A) [ExactPairing a' a] (m m₁ x : M)
    (d : (ih (a' ⊙ₗ m₁) m).obj ⟶ (ih m₁ m).obj ⊗ a)
    (hd : d ≫ ihomRightLineator ih a a' m₁ m = 𝟙 _) :
    (d ⊵ₗ x ≫ (αₗ (ih m₁ m).obj a x).hom) ≫ pairingAssoc ih ch m₁ m (a ⊙ₗ x) =
      pairingAssoc ih ch (a' ⊙ₗ m₁) m x ≫ m ⊴ᵣ (CoHom.balancing ch m₁ x a a').hom := by
  rw [Category.assoc, pairingAssoc_ihomRightLineator ih ch a a' m m₁ x _
    ((CoHom.coev_balancing_hom ch m₁ x a a').trans (by rw [actionLeftUnit_eq]; simp)),
    ← MonoidalLeftAction.comp_actionHomLeft_assoc, hd, MonoidalLeftAction.id_actionHomLeft,
    Category.id_comp]

/-- The comparison takes an inverse of the left lineator of the internal Hom and the
associator of the left action to the middle associator. -/
theorem pairingAssoc_tau_inv (a : A) (m₁ m x : M)
    (d : (ih m₁ (a ⊙ₗ m)).obj ⟶ a ⊗ (ih m₁ m).obj) (hd : d ≫ tau (ih m₁) a m = 𝟙 _) :
    (d ⊵ₗ x ≫ (αₗ a (ih m₁ m).obj x).hom) ≫ a ⊴ₗ pairingAssoc ih ch m₁ m x =
      pairingAssoc ih ch m₁ (a ⊙ₗ m) x ≫ (middleAssocIso a m (ch m₁ x).obj).hom := by
  rw [Category.assoc, pairingAssoc_tau, ← MonoidalLeftAction.comp_actionHomLeft_assoc, hd,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp]

end TensorCat
