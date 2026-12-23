/-
The mates of the pentagonator used by the shuffle axioms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# Mates of the pentagonator

The pentagonator between inverse associators written with units and counits, and the two mates
of the shuffle axioms related to it.

* `FarTopology.Fusion.conjApp_hom_eq`: the conjugate, written out.
* `FarTopology.Fusion.leftMate_conjApp`, `FarTopology.Fusion.rightMate_conjApp`: the relations.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B] {S : TensorAssociator B}

/-- The counit of an adjunction tensored with an object on the left. -/
theorem tensorAdjunction_id_left_counit (Z : B) {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)
    (e : 𝟙 b ≅ g ≫ f) (h : adj.counit = e.inv) :
    (S.tensorAdjunction (Bicategory.Adjunction.id Z) adj).counit =
      (S.whiskerTensorLeft Z e).inv := by
  simp [TensorAssociator.tensorAdjunction, TensorAssociator.whiskerTensorLeft, Adjunction.prod,
    Bicategory.Adjunction.id, h, Pseudofunctor.mapAdjunction, TensorAssociator.tensorIdIso,
    tensorator, TensorAssociator.tensorHomIso]

/-- The counit of an adjunction tensored with an object on the right. -/
theorem tensorAdjunction_id_right_counit (Z : B) {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)
    (e : 𝟙 b ≅ g ≫ f) (h : adj.counit = e.inv) :
    (S.tensorAdjunction adj (Bicategory.Adjunction.id Z)).counit =
      (S.whiskerTensorRight e Z).inv := by
  simp [TensorAssociator.tensorAdjunction, TensorAssociator.whiskerTensorRight, Adjunction.prod,
    Bicategory.Adjunction.id, h, Pseudofunctor.mapAdjunction, TensorAssociator.tensorIdIso,
    tensorator, TensorAssociator.tensorHomIso]

variable (π : Pentagonator S) (a b c d : B)

/-- The three inverse associators of the source of the conjugate. -/
abbrev conjSource : S.tensorObj a (S.tensorObj b (S.tensorObj c d)) ⟶
    S.tensorObj (S.tensorObj (S.tensorObj a b) c) d :=
  (S.tensorHom (𝟙 a) (S.assocInvApp b c d) ≫ S.assocInvApp a (S.tensorObj b c) d) ≫
    S.tensorHom (S.assocInvApp a b c) (𝟙 d)

open TensorAssociator in
/-- The conjugate of the pentagonator, written out. -/
theorem conjApp_hom_eq :
    (π.conjApp a b c d).hom = 𝟙 _ ⊗≫
      conjSource a b c d ◁ (S.assocUnitIso (S.tensorObj a b) c d).hom ⊗≫
      ((conjSource a b c d ≫ S.assocApp (S.tensorObj a b) c d) ◁
        (S.assocUnitIso a b (S.tensorObj c d)).hom) ▷ S.assocInvApp (S.tensorObj a b) c d ⊗≫
      (conjSource a b c d ◁ (π.app a b c d).inv) ▷
        (S.assocInvApp a b (S.tensorObj c d) ≫ S.assocInvApp (S.tensorObj a b) c d) ⊗≫
      ((S.tensorHom (𝟙 a) (S.assocInvApp b c d) ≫ S.assocInvApp a (S.tensorObj b c) d) ◁
        (S.whiskerTensorRight (S.assocCounitIso a b c).symm d).inv) ▷
        (S.assocApp a (S.tensorObj b c) d ≫ S.tensorHom (𝟙 a) (S.assocApp b c d) ≫
          S.assocInvApp a b (S.tensorObj c d) ≫ S.assocInvApp (S.tensorObj a b) c d) ⊗≫
      (S.tensorHom (𝟙 a) (S.assocInvApp b c d) ◁
        (S.assocCounitIso a (S.tensorObj b c) d).hom) ▷
        (S.tensorHom (𝟙 a) (S.assocApp b c d) ≫ S.assocInvApp a b (S.tensorObj c d) ≫
          S.assocInvApp (S.tensorObj a b) c d) ⊗≫
      (S.whiskerTensorLeft a (S.assocCounitIso b c d).symm).inv ▷
        (S.assocInvApp a b (S.tensorObj c d) ≫ S.assocInvApp (S.tensorObj a b) c d) ⊗≫ 𝟙 _ := by
  simp only [Pentagonator.conjApp, Iso.symm_hom]
  rw [conjugateIsoEquiv_apply_inv, conjugateEquiv_apply']
  simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
    Bicategory.Adjunction.compCounit]
  rw [tensorAdjunction_id_left_counit a (S.assocAdjunction b c d) (S.assocCounitIso b c d).symm rfl,
    tensorAdjunction_id_right_counit d (S.assocAdjunction a b c) (S.assocCounitIso a b c).symm rfl]
  rw [show (S.assocAdjunction (S.tensorObj a b) c d).unit =
      (S.assocUnitIso (S.tensorObj a b) c d).hom from rfl,
    show (S.assocAdjunction a b (S.tensorObj c d)).unit =
      (S.assocUnitIso a b (S.tensorObj c d)).hom from rfl,
    show (S.assocAdjunction a (S.tensorObj b c) d).counit =
      (S.assocCounitIso a (S.tensorObj b c) d).hom from rfl]
  simp only [conjSource]
  bicategory

/-- A counit cancels the unit that ends a mate. -/
theorem core_mateCounit {o p q r : B} {R : o ⟶ p} {a₁ : p ⟶ q} {i₁ : q ⟶ p} {a₂ : q ⟶ r}
    {E : r ⟶ q} (u₁ : 𝟙 p ⟶ a₁ ≫ i₁) (ε₁ : i₁ ≫ a₁ ⟶ 𝟙 q) (u₂ : 𝟙 q ⟶ a₂ ≫ E)
    {t : o ⟶ r} (X : R ≫ a₁ ≫ a₂ ⟶ t) (h : u₁ ▷ a₁ ⊗≫ a₁ ◁ ε₁ = (λ_ a₁).hom ≫ (ρ_ a₁).inv) :
    (𝟙 R ⊗≫ R ◁ u₁ ⊗≫ ((R ≫ a₁) ◁ u₂) ▷ i₁ ⊗≫ X ▷ (E ≫ i₁) ⊗≫ 𝟙 ((t ≫ E) ≫ i₁)) ▷ a₁ ⊗≫
        (t ≫ E) ◁ ε₁ ⊗≫ 𝟙 (t ≫ E) =
      𝟙 (R ≫ a₁) ⊗≫ (R ≫ a₁) ◁ u₂ ⊗≫ X ▷ E ⊗≫ 𝟙 (t ≫ E) := by
  calc
    _ = 𝟙 _ ⊗≫ R ◁ u₁ ▷ a₁ ⊗≫ (R ≫ a₁) ◁ u₂ ▷ (i₁ ≫ a₁) ⊗≫
          ((X ▷ E) ▷ (i₁ ≫ a₁) ≫ (t ≫ E) ◁ ε₁) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ R ◁ u₁ ▷ a₁ ⊗≫ ((R ≫ a₁) ◁ (u₂ ▷ (i₁ ≫ a₁) ≫ (a₂ ≫ E) ◁ ε₁)) ⊗≫
          X ▷ E ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ R ◁ (u₁ ▷ a₁ ⊗≫ a₁ ◁ ε₁) ⊗≫ (R ≫ a₁) ◁ u₂ ⊗≫ X ▷ E ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [h]; bicategory

/-- The cancellations after the pentagonator in the conjugate. -/
abbrev conjCancel :
    conjSource a b c d ≫ S.assocApp (S.tensorObj a b) c d ≫ S.assocApp a b (S.tensorObj c d) ⟶
      𝟙 (S.tensorObj a (S.tensorObj b (S.tensorObj c d))) :=
  𝟙 _ ⊗≫ conjSource a b c d ◁ (π.app a b c d).inv ⊗≫
    ((S.tensorHom (𝟙 a) (S.assocInvApp b c d) ≫ S.assocInvApp a (S.tensorObj b c) d) ◁
      (S.whiskerTensorRight (S.assocCounitIso a b c).symm d).inv) ▷
      (S.assocApp a (S.tensorObj b c) d ≫ S.tensorHom (𝟙 a) (S.assocApp b c d)) ⊗≫
    (S.tensorHom (𝟙 a) (S.assocInvApp b c d) ◁
      (S.assocCounitIso a (S.tensorObj b c) d).hom) ▷ S.tensorHom (𝟙 a) (S.assocApp b c d) ⊗≫
    (S.whiskerTensorLeft a (S.assocCounitIso b c d).symm).inv

/-- The conjugate in the shape of a mate. -/
theorem conjApp_hom_eq_mate :
    (π.conjApp a b c d).hom = 𝟙 _ ⊗≫ conjSource a b c d ◁
        (S.assocUnitIso (S.tensorObj a b) c d).hom ⊗≫
      ((conjSource a b c d ≫ S.assocApp (S.tensorObj a b) c d) ◁
        (S.assocUnitIso a b (S.tensorObj c d)).hom) ▷ S.assocInvApp (S.tensorObj a b) c d ⊗≫
      conjCancel π a b c d ▷
        (S.assocInvApp a b (S.tensorObj c d) ≫ S.assocInvApp (S.tensorObj a b) c d) ⊗≫ 𝟙 _ := by
  rw [conjApp_hom_eq]
  simp only [conjCancel]
  bicategory

/-- **The conjugate followed by the counit is the left mate with its cancellations.** -/
theorem leftMate_conjApp :
    (π.conjApp a b c d).hom ▷ S.assocApp (S.tensorObj a b) c d ⊗≫
        S.assocInvApp a b (S.tensorObj c d) ◁ (S.assocCounitIso (S.tensorObj a b) c d).hom ⊗≫
        𝟙 (S.assocInvApp a b (S.tensorObj c d)) =
      𝟙 _ ⊗≫ (S.tensorHom (𝟙 a) (S.assocInvApp b c d) ≫
          S.assocInvApp a (S.tensorObj b c) d) ◁ π.leftMate a b c d ⊗≫
        (S.tensorHom (𝟙 a) (S.assocInvApp b c d) ◁
          (S.assocCounitIso a (S.tensorObj b c) d).hom) ▷
          (S.tensorHom (𝟙 a) (S.assocApp b c d) ≫ S.assocInvApp a b (S.tensorObj c d)) ⊗≫
        (S.whiskerTensorLeft a (S.assocCounitIso b c d).symm).inv ▷
          S.assocInvApp a b (S.tensorObj c d) ⊗≫ 𝟙 _ := by
  have h := core_mateCounit (S.assocUnitIso (S.tensorObj a b) c d).hom
    (S.assocCounitIso (S.tensorObj a b) c d).hom (S.assocUnitIso a b (S.tensorObj c d)).hom
    (conjCancel π a b c d) (S.assocAdjunction (S.tensorObj a b) c d).left_triangle
  rw [conjApp_hom_eq_mate]
  refine Eq.trans ?_ ((congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _) h).trans ?_)
  · bicategory
  · simp only [conjCancel, Pentagonator.leftMate, conjSource]
    bicategory

/-- The two ways of writing a mate agree. -/
theorem core_twoMates {o p : B} {R W : o ⟶ p} {V Q : p ⟶ o} (C : V ≅ Q) (U : 𝟙 p ⟶ V ≫ W)
    (N : 𝟙 o ≅ W ≫ V) (e : R ≫ Q ⟶ 𝟙 o) (v : Q ≫ R ⟶ 𝟙 p)
    (h₁ : W ◁ U ⊗≫ N.inv ▷ W = (ρ_ W).hom ≫ (λ_ W).inv)
    (h₂ : v ▷ Q ⊗≫ 𝟙 Q = 𝟙 ((Q ≫ R) ≫ Q) ⊗≫ Q ◁ e ⊗≫ 𝟙 Q) :
    𝟙 R ⊗≫ N.hom ▷ R ⊗≫ W ◁ C.hom ▷ R ⊗≫ W ◁ v ⊗≫ 𝟙 W =
      𝟙 R ⊗≫ R ◁ U ⊗≫ R ◁ C.hom ▷ W ⊗≫ e ▷ W ⊗≫ 𝟙 W := by
  have hW : 𝟙 W = 𝟙 W ⊗≫ (W ◁ U ⊗≫ N.inv ▷ W) ⊗≫ 𝟙 W := by rw [h₁]; bicategory
  calc
    _ = 𝟙 R ⊗≫ N.hom ▷ R ⊗≫ W ◁ C.hom ▷ R ⊗≫ (W ◁ v ⊗≫ W ◁ U) ⊗≫ N.inv ▷ W ⊗≫ 𝟙 W := by
      conv_lhs => rw [hW]
      bicategory
    _ = 𝟙 R ⊗≫ N.hom ▷ R ⊗≫ W ◁ C.hom ▷ R ⊗≫
          W ◁ ((Q ≫ R) ◁ U ≫ v ▷ (V ≫ W)) ⊗≫ N.inv ▷ W ⊗≫ 𝟙 W := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 R ⊗≫ N.hom ▷ R ⊗≫ W ◁ C.hom ▷ R ⊗≫
          W ◁ ((Q ≫ R) ◁ U ≫ v ▷ (V ≫ W)) ⊗≫ W ◁ (C.hom ≫ C.inv) ▷ W ⊗≫ N.inv ▷ W ⊗≫
          𝟙 W := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 R ⊗≫ N.hom ▷ R ⊗≫ W ◁ C.hom ▷ R ⊗≫ W ◁ (Q ≫ R) ◁ U ⊗≫
          W ◁ (v ▷ V ≫ 𝟙 p ◁ C.hom) ▷ W ⊗≫ W ◁ C.inv ▷ W ⊗≫ N.inv ▷ W ⊗≫ 𝟙 W := by
      bicategory
    _ = 𝟙 R ⊗≫ N.hom ▷ R ⊗≫ W ◁ C.hom ▷ R ⊗≫ W ◁ (Q ≫ R) ◁ U ⊗≫
          W ◁ (Q ≫ R) ◁ C.hom ▷ W ⊗≫ W ◁ (v ▷ Q ⊗≫ 𝟙 Q) ▷ W ⊗≫
          W ◁ C.inv ▷ W ⊗≫ N.inv ▷ W ⊗≫ 𝟙 W := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 R ⊗≫ N.hom ▷ R ⊗≫ ((W ◁ C.hom ▷ R) ▷ 𝟙 p ≫ (W ≫ Q ≫ R) ◁ (𝟙 (𝟙 p) ⊗≫ U ⊗≫ C.hom ▷ W)) ⊗≫
          W ◁ Q ◁ e ▷ W ⊗≫ W ◁ C.inv ▷ W ⊗≫ N.inv ▷ W ⊗≫ 𝟙 W := by
      rw [h₂]; bicategory
    _ = 𝟙 R ⊗≫ N.hom ▷ R ⊗≫ (W ≫ V ≫ R) ◁ U ⊗≫ W ◁ V ◁ R ◁ C.hom ▷ W ⊗≫
          W ◁ (C.hom ▷ (R ≫ Q) ≫ Q ◁ e) ▷ W ⊗≫ W ◁ C.inv ▷ W ⊗≫ N.inv ▷ W ⊗≫ 𝟙 W := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 R ⊗≫ (N.hom ▷ R ≫ (W ≫ V) ◁ (𝟙 R ⊗≫ R ◁ U ⊗≫ R ◁ C.hom ▷ W ⊗≫ e ▷ W ⊗≫ 𝟙 W)) ⊗≫
          W ◁ (C.hom ≫ C.inv) ▷ W ⊗≫ N.inv ▷ W ⊗≫ 𝟙 W := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 R ⊗≫ R ◁ U ⊗≫ R ◁ C.hom ▷ W ⊗≫ e ▷ W ⊗≫ (N.hom ≫ N.inv) ▷ W ⊗≫ 𝟙 W := by
      rw [← whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The unit of an adjunction tensored with an object on the left. -/
theorem tensorAdjunction_id_left_unit (Z : B) {x y : B} {f : x ⟶ y} {g : y ⟶ x} (adj : f ⊣ g)
    (e : 𝟙 x ≅ f ≫ g) (h : adj.unit = e.hom) :
    (S.tensorAdjunction (Bicategory.Adjunction.id Z) adj).unit =
      (S.whiskerTensorLeft Z e).hom := by
  simp [TensorAssociator.tensorAdjunction, TensorAssociator.whiskerTensorLeft, Adjunction.prod,
    Bicategory.Adjunction.id, h, Pseudofunctor.mapAdjunction, TensorAssociator.tensorIdIso,
    tensorator, TensorAssociator.tensorHomIso]

/-- The unit of an adjunction tensored with an object on the right. -/
theorem tensorAdjunction_id_right_unit (Z : B) {x y : B} {f : x ⟶ y} {g : y ⟶ x} (adj : f ⊣ g)
    (e : 𝟙 x ≅ f ≫ g) (h : adj.unit = e.hom) :
    (S.tensorAdjunction adj (Bicategory.Adjunction.id Z)).unit =
      (S.whiskerTensorRight e Z).hom := by
  simp [TensorAssociator.tensorAdjunction, TensorAssociator.whiskerTensorRight, Adjunction.prod,
    Bicategory.Adjunction.id, h, Pseudofunctor.mapAdjunction, TensorAssociator.tensorIdIso,
    tensorator, TensorAssociator.tensorHomIso]

/-- An invertible unit cancelled on the left is the counit on the right. -/
theorem core_unit_inv_eq_counit {o p : B} {Q : o ⟶ p} {R : p ⟶ o} (η : 𝟙 o ≅ Q ≫ R)
    (e : R ≫ Q ⟶ 𝟙 p) (h : η.hom ▷ Q ⊗≫ Q ◁ e = (λ_ Q).hom ≫ (ρ_ Q).inv) :
    η.inv ▷ Q ⊗≫ 𝟙 Q = 𝟙 ((Q ≫ R) ≫ Q) ⊗≫ Q ◁ e ⊗≫ 𝟙 Q := by
  calc
    _ = η.inv ▷ Q ⊗≫ (η.hom ▷ Q ⊗≫ Q ◁ e) ⊗≫ 𝟙 Q := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ (η.inv ≫ η.hom) ▷ Q ⊗≫ Q ◁ e ⊗≫ 𝟙 Q := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The conjugate read through the other triangle, over plain cells. -/
theorem core_rightMate {o s q p m : B} {P : o ⟶ s} {r : s ⟶ q} {qq : q ⟶ p} {a₁ : p ⟶ m}
    {a₂ : m ⟶ o} {Q₁ : p ⟶ q} {Q₂ : q ⟶ s} {Q₃ : s ⟶ o} {E : o ⟶ m} {i₁ : m ⟶ p}
    (C : a₁ ≫ a₂ ≅ Q₁ ≫ Q₂ ≫ Q₃) (u₁ : 𝟙 p ⟶ a₁ ≫ i₁) (u₂ : 𝟙 m ⟶ a₂ ≫ E)
    (N₁ : i₁ ≫ a₁ ≅ 𝟙 m) (N₂ : E ≫ a₂ ≅ 𝟙 o) (ηR : 𝟙 p ≅ Q₁ ≫ qq) (εR : qq ≫ Q₁ ⟶ 𝟙 q)
    (ηM : 𝟙 q ≅ Q₂ ≫ r) (εM : r ≫ Q₂ ⟶ 𝟙 s) (ηL : 𝟙 s ≅ Q₃ ≫ P) (εL : P ≫ Q₃ ⟶ 𝟙 o)
    (hV : (E ≫ i₁) ◁ (u₁ ⊗≫ a₁ ◁ u₂ ▷ i₁ ⊗≫ 𝟙 ((a₁ ≫ a₂) ≫ E ≫ i₁)) ⊗≫
      (𝟙 ((E ≫ i₁) ≫ a₁ ≫ a₂) ⊗≫ E ◁ N₁.hom ▷ a₂ ⊗≫ N₂.hom) ▷ (E ≫ i₁) =
        (ρ_ (E ≫ i₁)).hom ≫ (λ_ (E ≫ i₁)).inv)
    (hQ : (ηR.hom ⊗≫ Q₁ ◁ (ηM.hom ⊗≫ Q₂ ◁ ηL.hom ▷ r ⊗≫ 𝟙 ((Q₂ ≫ Q₃) ≫ P ≫ r)) ▷ qq ⊗≫
        𝟙 ((Q₁ ≫ Q₂ ≫ Q₃) ≫ (P ≫ r) ≫ qq)) ▷ (Q₁ ≫ Q₂ ≫ Q₃) ⊗≫
      (Q₁ ≫ Q₂ ≫ Q₃) ◁ (𝟙 (((P ≫ r) ≫ qq) ≫ Q₁ ≫ Q₂ ≫ Q₃) ⊗≫
        (P ≫ r) ◁ εR ▷ (Q₂ ≫ Q₃) ⊗≫ P ◁ εM ▷ Q₃ ⊗≫ εL) =
        (λ_ (Q₁ ≫ Q₂ ≫ Q₃)).hom ≫ (ρ_ (Q₁ ≫ Q₂ ≫ Q₃)).inv)
    (hR : ηR.hom ▷ Q₁ ⊗≫ Q₁ ◁ εR = (λ_ Q₁).hom ≫ (ρ_ Q₁).inv) :
    𝟙 _ ⊗≫ (P ≫ r) ◁ εR ⊗≫ N₂.inv ▷ (P ≫ r) ⊗≫ E ◁ N₁.inv ▷ (a₂ ≫ P ≫ r) ⊗≫
        (E ≫ i₁) ◁ C.hom ▷ (P ≫ r) ⊗≫ (E ≫ i₁ ≫ Q₁ ≫ Q₂) ◁ ηL.inv ▷ r ⊗≫
        (E ≫ i₁ ≫ Q₁) ◁ ηM.inv ⊗≫ 𝟙 ((E ≫ i₁) ≫ Q₁) =
      (𝟙 ((P ≫ r) ≫ qq) ⊗≫ ((P ≫ r) ≫ qq) ◁ u₁ ⊗≫
        ((((P ≫ r) ≫ qq) ≫ a₁) ◁ u₂) ▷ i₁ ⊗≫
        (((P ≫ r) ≫ qq) ◁ C.hom) ▷ (E ≫ i₁) ⊗≫
        (P ≫ r) ◁ εR ▷ (Q₂ ≫ Q₃ ≫ E ≫ i₁) ⊗≫ P ◁ εM ▷ (Q₃ ≫ E ≫ i₁) ⊗≫
        εL ▷ (E ≫ i₁) ⊗≫ 𝟙 (E ≫ i₁)) ▷ Q₁ := by
  let N : 𝟙 o ≅ (E ≫ i₁) ≫ a₁ ≫ a₂ :=
    (Iso.refl ((E ≫ i₁) ≫ a₁ ≫ a₂) ≪⊗≫ whiskerLeftIso E (whiskerRightIso N₁ a₂) ≪⊗≫ N₂).symm
  let η : 𝟙 p ≅ (Q₁ ≫ Q₂ ≫ Q₃) ≫ (P ≫ r) ≫ qq :=
    ηR ≪⊗≫ whiskerLeftIso Q₁ (whiskerRightIso
      (ηM ≪⊗≫ whiskerLeftIso Q₂ (whiskerRightIso ηL r) ≪⊗≫ Iso.refl ((Q₂ ≫ Q₃) ≫ P ≫ r)) qq)
      ≪⊗≫ Iso.refl _
  let e : ((P ≫ r) ≫ qq) ≫ Q₁ ≫ Q₂ ≫ Q₃ ⟶ 𝟙 o :=
    𝟙 _ ⊗≫ (P ≫ r) ◁ εR ▷ (Q₂ ≫ Q₃) ⊗≫ P ◁ εM ▷ Q₃ ⊗≫ εL
  have h := core_twoMates C (u₁ ⊗≫ a₁ ◁ u₂ ▷ i₁ ⊗≫ 𝟙 ((a₁ ≫ a₂) ≫ E ≫ i₁)) N e η.inv
    (by simpa [N, bicategoricalComp, bicategoricalIsoComp] using hV)
    (core_unit_inv_eq_counit η e
        (by simpa [η, e, bicategoricalComp, bicategoricalIsoComp] using hQ))
  have hR' := core_unit_inv_eq_counit ηR εR hR
  calc
    _ = 𝟙 _ ⊗≫ ((P ≫ r) ◁ εR ≫ (𝟙 (P ≫ r) ⊗≫ N₂.inv ▷ (P ≫ r) ⊗≫
          E ◁ N₁.inv ▷ (a₂ ≫ P ≫ r) ⊗≫ (E ≫ i₁) ◁ C.hom ▷ (P ≫ r) ⊗≫
          (E ≫ i₁ ≫ Q₁ ≫ Q₂) ◁ ηL.inv ▷ r ⊗≫ (E ≫ i₁ ≫ Q₁) ◁ ηM.inv ⊗≫
          𝟙 ((E ≫ i₁) ≫ Q₁)) ▷ 𝟙 q) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (P ≫ r) ⊗≫ N₂.inv ▷ (P ≫ r) ⊗≫
          E ◁ N₁.inv ▷ (a₂ ≫ P ≫ r) ⊗≫ (E ≫ i₁) ◁ C.hom ▷ (P ≫ r) ⊗≫
          (E ≫ i₁ ≫ Q₁ ≫ Q₂) ◁ ηL.inv ▷ r ⊗≫ (E ≫ i₁ ≫ Q₁) ◁ ηM.inv ⊗≫
          𝟙 ((E ≫ i₁) ≫ Q₁)) ▷ (qq ≫ Q₁) ⊗≫
          (E ≫ i₁) ◁ (𝟙 ((Q₁ ≫ qq) ≫ Q₁) ⊗≫ Q₁ ◁ εR ⊗≫ 𝟙 Q₁) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = (𝟙 ((P ≫ r) ≫ qq) ⊗≫ N.hom ▷ ((P ≫ r) ≫ qq) ⊗≫
          (E ≫ i₁) ◁ C.hom ▷ ((P ≫ r) ≫ qq) ⊗≫ (E ≫ i₁) ◁ η.inv ⊗≫ 𝟙 (E ≫ i₁)) ▷ Q₁ := by
      rw [← hR']
      simp only [N, η, bicategoricalIsoComp, Iso.trans_inv,
        Iso.refl_inv, Iso.symm_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
      bicategory
    _ = _ := by
      refine Eq.trans ?_ ((congrArg (fun z => z ▷ Q₁) h).trans ?_)
      · clear_value N η
        bicategory
      · dsimp only [e]
        bicategory

/-- **The conjugate followed by an associator is the right mate with its cancellations.** -/
theorem rightMate_conjApp :
    (π.conjApp a b c d).hom ▷ S.tensorHom (S.assocApp a b c) (𝟙 d) =
      𝟙 _ ⊗≫ (S.tensorHom (𝟙 a) (S.assocInvApp b c d) ≫ S.assocInvApp a (S.tensorObj b c) d) ◁
          (S.whiskerTensorRight (S.assocCounitIso a b c).symm d).inv ⊗≫
        (S.assocCounitIso a b (S.tensorObj c d)).inv ▷
          (S.tensorHom (𝟙 a) (S.assocInvApp b c d) ≫ S.assocInvApp a (S.tensorObj b c) d) ⊗≫
        S.assocInvApp a b (S.tensorObj c d) ◁ π.rightMate a b c d ▷
          S.assocInvApp a (S.tensorObj b c) d ⊗≫
        (S.assocInvApp a b (S.tensorObj c d) ≫ S.assocInvApp (S.tensorObj a b) c d ≫
          S.tensorHom (S.assocApp a b c) (𝟙 d)) ◁ (S.assocUnitIso a (S.tensorObj b c) d).inv ⊗≫
        𝟙 _ := by
  let adjR := S.tensorAdjunction (S.assocAdjunction a b c) (Bicategory.Adjunction.id d)
  let adjM := S.assocAdjunction a (S.tensorObj b c) d
  let adjL := S.tensorAdjunction (Bicategory.Adjunction.id a) (S.assocAdjunction b c d)
  have hV := ((S.assocAdjunction (S.tensorObj a b) c d).comp
    (S.assocAdjunction a b (S.tensorObj c d))).right_triangle
  have hQ := (adjR.comp (adjM.comp adjL)).left_triangle
  have hR := adjR.left_triangle
  have huR : adjR.unit = (S.whiskerTensorRight (S.assocUnitIso a b c) d).hom :=
    tensorAdjunction_id_right_unit d _ _ rfl
  have heR : adjR.counit = (S.whiskerTensorRight (S.assocCounitIso a b c).symm d).inv :=
    tensorAdjunction_id_right_counit d _ _ rfl
  have huL : adjL.unit = (S.whiskerTensorLeft a (S.assocUnitIso b c d)).hom :=
    tensorAdjunction_id_left_unit a _ _ rfl
  have heL : adjL.counit = (S.whiskerTensorLeft a (S.assocCounitIso b c d).symm).inv :=
    tensorAdjunction_id_left_counit a _ _ rfl
  have hu₀ : ∀ x y z : B, (S.assocAdjunction x y z).unit = (S.assocUnitIso x y z).hom :=
    fun _ _ _ => rfl
  have he₀ : ∀ x y z : B, (S.assocAdjunction x y z).counit = (S.assocCounitIso x y z).hom :=
    fun _ _ _ => rfl
  simp only [Bicategory.leftZigzag, Bicategory.rightZigzag, Bicategory.Adjunction.comp,
    Bicategory.Adjunction.compUnit, Bicategory.Adjunction.compCounit, huR, heR, huL, heL,
    adjM, hu₀, he₀] at hV hQ hR
  have h := core_rightMate (π.app a b c d).symm (S.assocUnitIso (S.tensorObj a b) c d).hom
    (S.assocUnitIso a b (S.tensorObj c d)).hom (S.assocCounitIso (S.tensorObj a b) c d)
    (S.assocCounitIso a b (S.tensorObj c d)) (S.whiskerTensorRight (S.assocUnitIso a b c) d)
    (S.whiskerTensorRight (S.assocCounitIso a b c).symm d).inv
    (S.assocUnitIso a (S.tensorObj b c) d) (S.assocCounitIso a (S.tensorObj b c) d).hom
    (S.whiskerTensorLeft a (S.assocUnitIso b c d))
    (S.whiskerTensorLeft a (S.assocCounitIso b c d).symm).inv (Eq.trans (by bicategory) hV)
    (Eq.trans (by bicategory) hQ) (Eq.trans (by bicategory) hR)
  rw [conjApp_hom_eq]
  simp only [Pentagonator.rightMate, conjSource, Iso.symm_hom] at h ⊢
  refine Eq.trans ?_ (h.symm.trans ?_)
  · bicategory
  · bicategory

end FarTopology.Fusion

end
