import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.PairData

/-!
# Centred structures on componentwise balanced pairs

For centred bimodules `M : C₁ ⟶ D₁` and `N : C₂ ⟶ D₂`, the centred structure of `M` for the first
braided category and that of `N` for the last compare the componentwise translations of balanced
pairs by central objects of the sources and of the targets, naturally and compatibly with
half-braidings and tensor products. The images of the middle and outer categories centralise each
other, so the comparisons respect the balancing.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

/-- Objects of the images of the two functors of a central structure cross each other trivially:
the two half-braidings are mutually inverse. -/
theorem CentralStructure.β_comp_β {k : Type w} [CommRing k]
    {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [Preadditive A]
    [Linear k A]
    {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
    [Linear k B]
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C] (Z : CentralStructure k A B C) (a : A) (b : B) :
    ((Z.left.obj a).2.β (Z.right.obj b).1).hom ≫ ((Z.right.obj b).2.β (Z.left.obj a).1).hom =
        𝟙 _ ∧
      ((Z.right.obj b).2.β (Z.left.obj a).1).hom ≫ ((Z.left.obj a).2.β (Z.right.obj b).1).hom =
        𝟙 _ := by
  have h : ((Z.left.obj a).2.β (Z.right.obj b).1).hom ≫
      ((Z.right.obj b).2.β (Z.left.obj a).1).hom = 𝟙 _ :=
    congrArg Center.Hom.f (Z.centralize a b)
  refine ⟨h, ?_⟩
  rw [← cancel_epi ((Z.left.obj a).2.β (Z.right.obj b).1).hom, reassoc_of% h, Category.comp_id]

namespace CenteredBimodule

section Crossing

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C D : CentralAlgebra A B} (M : CenteredBimodule C D)

private theorem centeredLeft_cross (a : A.carrier) (b : B.carrier) {x z : M.carrier}
    (f : x ⟶ z ⊙ᵣ (D.central.right.obj b).1) :
    ((C.central.left.obj a).1 ⊴ₗ f ≫
        (BimoduleCategory.middle k (C.central.left.obj a).1 z (D.central.right.obj b).1).inv) ≫
          (M.centeredLeft.iso a z).hom ⊵ᵣ (D.central.right.obj b).1 =
      (M.centeredLeft.iso a x).hom ≫ f ⊵ᵣ (D.central.left.obj a).1 ≫
        (centralRightCross D.central.right z b (D.central.left.obj a).1).hom := by
  rw [← reassoc_of% (M.centeredLeft.naturality_right a f), M.centeredLeft.iso_right_action,
    centralRightCross_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalRightAction.actionHomRight_comp_assoc, (D.central.β_comp_β a b).1,
    MonoidalRightAction.actionHomRight_id]
  simp

private theorem centeredRight_cross (a : A.carrier) (b : B.carrier) {x z : M.carrier}
    (g : (C.central.left.obj a).1 ⊙ₗ x ⟶ z) :
    ((centralLeftCross C.central.left a (C.central.right.obj b).1 x).hom ≫
        (C.central.right.obj b).1 ⊴ₗ g) ≫ (M.centeredRight.iso b z).hom =
      (C.central.left.obj a).1 ⊴ₗ (M.centeredRight.iso b x).hom ≫
        (BimoduleCategory.middle k (C.central.left.obj a).1 x (D.central.right.obj b).1).inv ≫
          g ⊵ᵣ (D.central.right.obj b).1 := by
  rw [Category.assoc, M.centeredRight.naturality_right b g, M.centeredRight.iso_left_action,
    centralLeftCross_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, (C.central.β_comp_β a b).1,
    MonoidalLeftAction.id_actionHomLeft]
  simp

private theorem unit_cross_left (a : A.carrier) {x z : M.carrier}
    (g : (C.central.left.obj a).1 ⊙ₗ x ⟶ z) :
    ((centralLeftCross C.central.left a (𝟙_ C.carrier) x).hom ≫ 𝟙_ C.carrier ⊴ₗ g) ≫
        (λₗ z).hom ≫ (ρᵣ z).inv =
      (C.central.left.obj a).1 ⊴ₗ ((λₗ x).hom ≫ (ρᵣ x).inv) ≫
        (BimoduleCategory.middle k (C.central.left.obj a).1 x (𝟙_ D.carrier)).inv ≫
          g ⊵ᵣ 𝟙_ D.carrier := by
  have h : (BimoduleCategory.middle k (C.central.left.obj a).1 x (𝟙_ D.carrier)).inv =
      (C.central.left.obj a).1 ⊴ₗ (ρᵣ x).hom ≫ (ρᵣ _).inv := by
    rw [← Category.comp_id (BimoduleCategory.middle k _ x _).inv, ← Iso.hom_inv_id (ρᵣ _),
      ← Category.assoc, Iso.inv_comp_eq _ |>.2 (BimoduleCategory.triangle_right (k := k) _ x).symm]
  rw [Category.assoc, ← reassoc_of% (MonoidalLeftAction.actionUnitIso_hom_naturality g),
    reassoc_of% (centralLeftCross_unit C.central.left a x), h]
  simp

private theorem unit_cross_right (b : B.carrier) {x z : M.carrier}
    (f : x ⟶ z ⊙ᵣ (D.central.right.obj b).1) :
    (𝟙_ C.carrier ⊴ₗ f ≫
        (BimoduleCategory.middle k (𝟙_ C.carrier) z (D.central.right.obj b).1).inv) ≫
          ((λₗ z).hom ≫ (ρᵣ z).inv) ⊵ᵣ (D.central.right.obj b).1 =
      ((λₗ x).hom ≫ (ρᵣ x).inv) ≫ f ⊵ᵣ 𝟙_ D.carrier ≫
        (centralRightCross D.central.right z b (𝟙_ D.carrier)).hom := by
  have h : (centralRightCross D.central.right z b (𝟙_ D.carrier)).hom =
      (ρᵣ (z ⊙ᵣ (D.central.right.obj b).1)).hom ≫ (ρᵣ z).inv ⊵ᵣ (D.central.right.obj b).1 := by
    rw [← centralRightCross_unit, Category.assoc, MonoidalRightAction.hom_inv_actionHomLeft,
      Category.comp_id]
  rw [h, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    ← Category.assoc (BimoduleCategory.middle k _ z _).inv,
    Iso.inv_comp_eq _ |>.2 (BimoduleCategory.triangle_left (k := k) z _).symm]
  simp

private theorem unit_tensor (m : M.carrier) :
    ((λₗ m).hom ≫ (ρᵣ m).inv : 𝟙_ C.carrier ⊙ₗ m ⟶ m ⊙ᵣ 𝟙_ D.carrier) =
      ((λ_ (𝟙_ C.carrier)).inv ⊵ₗ m ≫ (αₗ _ _ m).hom) ≫
        𝟙_ C.carrier ⊴ₗ ((λₗ m).hom ≫ (ρᵣ m).inv) ≫
          (BimoduleCategory.middle k (𝟙_ C.carrier) m (𝟙_ D.carrier)).inv ≫
            ((λₗ m).hom ≫ (ρᵣ m).inv) ⊵ᵣ 𝟙_ D.carrier ≫
              (αᵣ m _ _).inv ≫ m ⊴ᵣ (λ_ (𝟙_ D.carrier)).hom := by
  have h := BimoduleCategory.triangle_left (k := k) (C := C.carrier) m (𝟙_ D.carrier)
  rw [MonoidalRightAction.comp_actionHomLeft, ← h]
  have h₀ : (λ_ (𝟙_ C.carrier)).inv ⊵ₗ m ≫ (αₗ _ _ m).hom ≫ (λₗ (𝟙_ C.carrier ⊙ₗ m)).hom =
      𝟙 _ := by
    rw [← MonoidalLeftAction.leftUnitor_actionHom, MonoidalLeftAction.inv_hom_actionHomLeft]
  simp [reassoc_of% h₀]

private theorem unit_left_action (c : C.carrier) (m : M.carrier) :
    (λₗ (c ⊙ₗ m)).hom ≫ (ρᵣ (c ⊙ₗ m)).inv =
      ((αₗ (𝟙_ C.carrier) c m).inv ≫ ((λ_ c).hom ≫ (ρ_ c).inv) ⊵ₗ m ≫
          (αₗ c (𝟙_ C.carrier) m).hom) ≫
        c ⊴ₗ ((λₗ m).hom ≫ (ρᵣ m).inv) ≫
          (BimoduleCategory.middle k c m (𝟙_ D.carrier)).inv := by
  rw [← cancel_mono ((BimoduleCategory.middle k c m (𝟙_ D.carrier)).hom ≫ c ⊴ₗ (ρᵣ m).hom)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have h₀ : (ρ_ c).inv ⊵ₗ m ≫ (αₗ c (𝟙_ C.carrier) m).hom ≫ c ⊴ₗ (λₗ m).hom = 𝟙 _ := by
    rw [← MonoidalLeftAction.rightUnitor_actionHom, MonoidalLeftAction.inv_hom_actionHomLeft]
  simp [BimoduleCategory.triangle_right, h₀]

private theorem unit_right_action (m : M.carrier) (d : D.carrier) :
    (λₗ (m ⊙ᵣ d)).hom ≫ (ρᵣ (m ⊙ᵣ d)).inv =
      (BimoduleCategory.middle k (𝟙_ C.carrier) m d).inv ≫
        ((λₗ m).hom ≫ (ρᵣ m).inv) ⊵ᵣ d ≫
          (αᵣ m (𝟙_ D.carrier) d).inv ≫ m ⊴ᵣ ((λ_ d).hom ≫ (ρ_ d).inv) ≫
            (αᵣ m d (𝟙_ D.carrier)).hom := by
  rw [← cancel_epi (BimoduleCategory.middle k (𝟙_ C.carrier) m d).hom,
    reassoc_of% (BimoduleCategory.triangle_left (k := k) (C := C.carrier) m d)]
  have h : (ρᵣ (m ⊙ᵣ d)).inv = m ⊴ᵣ (ρ_ d).inv ≫ (αᵣ m d (𝟙_ D.carrier)).hom := by
    rw [← cancel_mono (ρᵣ (m ⊙ᵣ d)).hom, Iso.inv_hom_id, Category.assoc,
      ← MonoidalRightAction.actionHom_rightUnitor, ← MonoidalRightAction.actionHomRight_comp,
      Iso.inv_hom_id, MonoidalRightAction.actionHomRight_id]
  simp [h]

end Crossing

open BalancedPair BalancedPair.ComponentwiseData

attribute [local instance] outerRightAction outerLeftAction fstLeftAction sndLeftAction
  fstRightAction sndRightAction MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃}
  (M : CenteredBimodule C₁ D₁) (N : CenteredBimodule C₂ D₂)
  [∀ c : A₂.carrier, (MonoidalRightAction.actionRight M.carrier c).Additive]
  [∀ c : A₂.carrier, (MonoidalRightAction.actionRight M.carrier c).Linear k]
  [∀ c : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier c).Additive]
  [∀ c : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier c).Linear k]

/-- The centred structure of `M` compares translations of pairs by an object of the first braided
category acting on first halves. -/
noncomputable def centeringLeftPair (a : A₁.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    act ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier) y ≅
      act (MonoidalOpposite.mop ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier)) y :=
  pairIso (M.centeredLeft.iso a y.fst) (λₗ y.snd ≪≫ (ρᵣ y.snd).symm)

/-- The centred structure of `N` compares translations of pairs by an object of the last braided
category acting on second halves. -/
noncomputable def centeringRightPair (a : A₃.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    act (𝟙_ C₁.carrier, (C₂.central.right.obj a).1) y ≅
      act (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj a).1)) y :=
  pairIso (λₗ y.fst ≪≫ (ρᵣ y.fst).symm) (N.centeredRight.iso a y.snd)

/-- The comparison for the first braided category is natural in the acting object. -/
theorem centeringLeftPair_naturality_left {a b : A₁.carrier} (φ : a ⟶ b)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    pair (x := act ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier) y)
        (y := act ((C₁.central.left.obj b).1, 𝟙_ C₂.carrier) y)
        ((C₁.central.left.map φ).f ⊵ₗ y.fst) (𝟙 _) ≫
        (centeringLeftPair M N b y).hom =
      (centeringLeftPair M N a y).hom ≫
        pair (x := act (MonoidalOpposite.mop ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier)) y)
          (y := act (MonoidalOpposite.mop ((D₁.central.left.obj b).1, 𝟙_ D₂.carrier)) y)
          (MonoidalRightAction.actionHomRight (C := D₁.carrier) y.fst (D₁.central.left.map φ).f)
          (𝟙 _) := by
  simp only [centeringLeftPair, pairIso_hom, pair_comp_pair]
  congr 1
  · exact M.centeredLeft.naturality_left φ y.fst
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The comparison for the last braided category is natural in the acting object. -/
theorem centeringRightPair_naturality_left {a b : A₃.carrier} (φ : a ⟶ b)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    pair (x := act (𝟙_ C₁.carrier, (C₂.central.right.obj a).1) y)
        (y := act (𝟙_ C₁.carrier, (C₂.central.right.obj b).1) y)
        (𝟙 _) ((C₂.central.right.map φ).f ⊵ₗ y.snd) ≫
        (centeringRightPair M N b y).hom =
      (centeringRightPair M N a y).hom ≫
        pair (x := act (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj a).1)) y)
          (y := act (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj b).1)) y)
          (𝟙 _)
          (MonoidalRightAction.actionHomRight (C := D₂.carrier) y.snd
            (D₂.central.right.map φ).f) := by
  simp only [centeringRightPair, pairIso_hom, pair_comp_pair]
  congr 1
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact N.centeredRight.naturality_left φ y.snd

section Sources

variable [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k]

/-- The comparison for the first braided category respects the half-braidings in the sources. -/
theorem centeringLeftPair_left_action (a : A₁.carrier) (p : C₁.carrier × C₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (centeringLeftPair M N a (act p y)).hom =
      pair (x := act ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier) (act p y))
          (y := act p (act ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier) y))
          ((αₗ _ p.1 y.fst).inv ≫ ((C₁.central.left.obj a).2.β p.1).hom ⊵ₗ y.fst ≫
            (αₗ p.1 _ y.fst).hom)
          ((αₗ (𝟙_ C₂.carrier) p.2 y.snd).inv ≫ ((λ_ p.2).hom ≫ (ρ_ p.2).inv) ⊵ₗ y.snd ≫
            (αₗ p.2 (𝟙_ C₂.carrier) y.snd).hom) ≫
        (sourcePairData M N).map p (centeringLeftPair M N a y).hom ≫
          pair (x := act p
              (act (MonoidalOpposite.mop ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier)) y))
            (y := act (MonoidalOpposite.mop ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier)) (act p y))
            (BimoduleCategory.middle k p.1 y.fst (D₁.central.left.obj a).1).inv
            (BimoduleCategory.middle k p.2 y.snd (𝟙_ D₂.carrier)).inv := by
  simp only [centeringLeftPair, pairIso_hom, map_pair, pair_comp_pair]
  congr 1
  · exact (M.centeredLeft.iso_left_action a p.1 y.fst).trans (by simp only [Category.assoc]; rfl)
  · exact unit_left_action N p.2 y.snd

/-- The comparison for the last braided category respects the half-braidings in the sources. -/
theorem centeringRightPair_left_action (a : A₃.carrier) (p : C₁.carrier × C₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (centeringRightPair M N a (act p y)).hom =
      pair (x := act (𝟙_ C₁.carrier, (C₂.central.right.obj a).1) (act p y))
          (y := act p (act (𝟙_ C₁.carrier, (C₂.central.right.obj a).1) y))
          ((αₗ (𝟙_ C₁.carrier) p.1 y.fst).inv ≫ ((λ_ p.1).hom ≫ (ρ_ p.1).inv) ⊵ₗ y.fst ≫
            (αₗ p.1 (𝟙_ C₁.carrier) y.fst).hom)
          ((αₗ _ p.2 y.snd).inv ≫ ((C₂.central.right.obj a).2.β p.2).hom ⊵ₗ y.snd ≫
            (αₗ p.2 _ y.snd).hom) ≫
        (sourcePairData M N).map p (centeringRightPair M N a y).hom ≫
          pair (x := act p
              (act (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj a).1)) y))
            (y := act (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj a).1)) (act p y))
            (BimoduleCategory.middle k p.1 y.fst (𝟙_ D₁.carrier)).inv
            (BimoduleCategory.middle k p.2 y.snd (D₂.central.right.obj a).1).inv := by
  simp only [centeringRightPair, pairIso_hom, map_pair, pair_comp_pair]
  congr 1
  · exact unit_left_action M p.1 y.fst
  · exact (N.centeredRight.iso_left_action a p.2 y.snd).trans (by simp only [Category.assoc]; rfl)

end Sources

section Targets

variable [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k]

/-- The comparison for the first braided category respects the half-braidings in the targets. -/
theorem centeringLeftPair_right_action (a : A₁.carrier) (q : D₁.carrier × D₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (centeringLeftPair M N a (act (MonoidalOpposite.mop q) y)).hom =
      pair (x := act ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier) (act (MonoidalOpposite.mop q) y))
          (y := act (MonoidalOpposite.mop q) (act ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier) y))
          (BimoduleCategory.middle k (C₁.central.left.obj a).1 y.fst q.1).inv
          (BimoduleCategory.middle k (𝟙_ C₂.carrier) y.snd q.2).inv ≫
        (targetPairData M N).map (MonoidalOpposite.mop q) (centeringLeftPair M N a y).hom ≫
          pair (x := act (MonoidalOpposite.mop q)
              (act (MonoidalOpposite.mop ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier)) y))
            (y := act (MonoidalOpposite.mop ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier))
              (act (MonoidalOpposite.mop q) y))
            ((αᵣ y.fst _ q.1).inv ≫ MonoidalRightAction.actionHomRight (C := D₁.carrier) y.fst
              ((D₁.central.left.obj a).2.β q.1).hom ≫
              (αᵣ y.fst q.1 _).hom)
            ((αᵣ y.snd (𝟙_ D₂.carrier) q.2).inv ≫
              MonoidalRightAction.actionHomRight (C := D₂.carrier) y.snd
              ((λ_ q.2).hom ≫ (ρ_ q.2).inv) ≫
              (αᵣ y.snd q.2 (𝟙_ D₂.carrier)).hom) := by
  simp only [centeringLeftPair, pairIso_hom, map_pair, pair_comp_pair]
  congr 1
  · exact (M.centeredLeft.iso_right_action a y.fst q.1).trans rfl
  · exact unit_right_action N y.snd q.2

/-- The comparison for the last braided category respects the half-braidings in the targets. -/
theorem centeringRightPair_right_action (a : A₃.carrier) (q : D₁.carrier × D₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (centeringRightPair M N a (act (MonoidalOpposite.mop q) y)).hom =
      pair (x := act (𝟙_ C₁.carrier, (C₂.central.right.obj a).1) (act (MonoidalOpposite.mop q) y))
          (y := act (MonoidalOpposite.mop q) (act (𝟙_ C₁.carrier, (C₂.central.right.obj a).1) y))
          (BimoduleCategory.middle k (𝟙_ C₁.carrier) y.fst q.1).inv
          (BimoduleCategory.middle k (C₂.central.right.obj a).1 y.snd q.2).inv ≫
        (targetPairData M N).map (MonoidalOpposite.mop q) (centeringRightPair M N a y).hom ≫
          pair (x := act (MonoidalOpposite.mop q)
              (act (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj a).1)) y))
            (y := act (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj a).1))
              (act (MonoidalOpposite.mop q) y))
            ((αᵣ y.fst (𝟙_ D₁.carrier) q.1).inv ≫
              MonoidalRightAction.actionHomRight (C := D₁.carrier) y.fst
              ((λ_ q.1).hom ≫ (ρ_ q.1).inv) ≫
              (αᵣ y.fst q.1 (𝟙_ D₁.carrier)).hom)
            ((αᵣ y.snd _ q.2).inv ≫ MonoidalRightAction.actionHomRight (C := D₂.carrier) y.snd
              ((D₂.central.right.obj a).2.β q.2).hom ≫
              (αᵣ y.snd q.2 _).hom) := by
  simp only [centeringRightPair, pairIso_hom, map_pair, pair_comp_pair]
  congr 1
  · exact unit_right_action M y.fst q.1
  · exact (N.centeredRight.iso_right_action a y.snd q.2).trans rfl

end Targets

variable [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k]
  {y z : BalancedPair k A₂.carrier M.carrier N.carrier}

/-- The comparison for the first braided category is natural in the pair. -/
theorem centeringLeftPair_natural (a : A₁.carrier) (f : y ⟶ z) :
    (sourcePairData M N).map ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier) f ≫
        (centeringLeftPair M N a z).hom =
      (centeringLeftPair M N a y).hom ≫
        (targetPairData M N).map
          (MonoidalOpposite.mop ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier)) f := by
  induction f using BalancedPair.induction with
  | zero => simp
  | add f f' h h' => simp [Preadditive.comp_add, Preadditive.add_comp, h, h']
  | mk c f g r =>
    simp only [map_smul, Linear.comp_smul, Linear.smul_comp, map_homMk, centeringLeftPair,
      pairIso_hom]
    congr 1
    rw [homMk_comp_pair, pair_comp_homMk]
    congr 1
    · exact centeredLeft_cross M a c f
    · exact unit_cross_left N c g

/-- The comparison for the last braided category is natural in the pair. -/
theorem centeringRightPair_natural (a : A₃.carrier) (f : y ⟶ z) :
    (sourcePairData M N).map (𝟙_ C₁.carrier, (C₂.central.right.obj a).1) f ≫
        (centeringRightPair M N a z).hom =
      (centeringRightPair M N a y).hom ≫
        (targetPairData M N).map
          (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj a).1)) f := by
  induction f using BalancedPair.induction with
  | zero => simp
  | add f f' h h' => simp [Preadditive.comp_add, Preadditive.add_comp, h, h']
  | mk c f g r =>
    simp only [map_smul, Linear.comp_smul, Linear.smul_comp, map_homMk, centeringRightPair,
      pairIso_hom]
    congr 1
    rw [homMk_comp_pair, pair_comp_homMk]
    congr 1
    · exact unit_cross_right M c f
    · exact centeredRight_cross N c a g

/-- The comparison for the first braided category at a tensor product. -/
theorem centeringLeftPair_tensor (a b : A₁.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (centeringLeftPair M N (a ⊗ b) y).hom =
      pair (x := act ((C₁.central.left.obj (a ⊗ b)).1, 𝟙_ C₂.carrier) y)
          (y := act ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier)
            (act ((C₁.central.left.obj b).1, 𝟙_ C₂.carrier) y))
          ((δ C₁.central.left a b).f ⊵ₗ y.fst ≫ (αₗ _ _ y.fst).hom)
          ((λ_ (𝟙_ C₂.carrier)).inv ⊵ₗ y.snd ≫ (αₗ _ _ y.snd).hom) ≫
        (sourcePairData M N).map ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier)
          (centeringLeftPair M N b y).hom ≫
          pair (x := act ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier)
              (act (MonoidalOpposite.mop ((D₁.central.left.obj b).1, 𝟙_ D₂.carrier)) y))
            (y := act (MonoidalOpposite.mop ((D₁.central.left.obj b).1, 𝟙_ D₂.carrier))
              (act ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier) y))
            (BimoduleCategory.middle k (C₁.central.left.obj a).1 y.fst
              (D₁.central.left.obj b).1).inv
            (BimoduleCategory.middle k (𝟙_ C₂.carrier) y.snd (𝟙_ D₂.carrier)).inv ≫
          (targetPairData M N).map
              (MonoidalOpposite.mop ((D₁.central.left.obj b).1, 𝟙_ D₂.carrier))
              (centeringLeftPair M N a y).hom ≫
            pair (x := act (MonoidalOpposite.mop ((D₁.central.left.obj b).1, 𝟙_ D₂.carrier))
                (act (MonoidalOpposite.mop ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier)) y))
              (y := act (MonoidalOpposite.mop ((D₁.central.left.obj (a ⊗ b)).1, 𝟙_ D₂.carrier)) y)
              ((αᵣ y.fst (D₁.central.left.obj a).1 (D₁.central.left.obj b).1).inv ≫
                MonoidalRightAction.actionHomRight (C := D₁.carrier) y.fst
                  (μ D₁.central.left a b).f)
              ((αᵣ y.snd (𝟙_ D₂.carrier) (𝟙_ D₂.carrier)).inv ≫
                MonoidalRightAction.actionHomRight (C := D₂.carrier) y.snd
                  (λ_ (𝟙_ D₂.carrier)).hom) := by
  simp only [centeringLeftPair, pairIso_hom, map_pair, pair_comp_pair]
  congr 1
  · refine (M.centeredLeft.iso_tensor a b y.fst).trans ?_
    exact (Category.assoc _ _ _).symm
  · exact unit_tensor N y.snd

/-- The comparison for the last braided category at a tensor product. -/
theorem centeringRightPair_tensor (a b : A₃.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (centeringRightPair M N (a ⊗ b) y).hom =
      pair (x := act (𝟙_ C₁.carrier, (C₂.central.right.obj (a ⊗ b)).1) y)
          (y := act (𝟙_ C₁.carrier, (C₂.central.right.obj a).1)
            (act (𝟙_ C₁.carrier, (C₂.central.right.obj b).1) y))
          ((λ_ (𝟙_ C₁.carrier)).inv ⊵ₗ y.fst ≫ (αₗ _ _ y.fst).hom)
          ((δ C₂.central.right a b).f ⊵ₗ y.snd ≫ (αₗ _ _ y.snd).hom) ≫
        (sourcePairData M N).map (𝟙_ C₁.carrier, (C₂.central.right.obj a).1)
          (centeringRightPair M N b y).hom ≫
          pair (x := act (𝟙_ C₁.carrier, (C₂.central.right.obj a).1)
              (act (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj b).1)) y))
            (y := act (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj b).1))
              (act (𝟙_ C₁.carrier, (C₂.central.right.obj a).1) y))
            (BimoduleCategory.middle k (𝟙_ C₁.carrier) y.fst (𝟙_ D₁.carrier)).inv
            (BimoduleCategory.middle k (C₂.central.right.obj a).1 y.snd
              (D₂.central.right.obj b).1).inv ≫
          (targetPairData M N).map
              (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj b).1))
              (centeringRightPair M N a y).hom ≫
            pair (x := act (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj b).1))
                (act (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj a).1)) y))
              (y := act (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj (a ⊗ b)).1)) y)
              ((αᵣ y.fst (𝟙_ D₁.carrier) (𝟙_ D₁.carrier)).inv ≫
                MonoidalRightAction.actionHomRight (C := D₁.carrier) y.fst
                  (λ_ (𝟙_ D₁.carrier)).hom)
              ((αᵣ y.snd (D₂.central.right.obj a).1 (D₂.central.right.obj b).1).inv ≫
                MonoidalRightAction.actionHomRight (C := D₂.carrier) y.snd
                  (μ D₂.central.right a b).f) := by
  simp only [centeringRightPair, pairIso_hom, map_pair, pair_comp_pair]
  congr 1
  · exact unit_tensor M y.fst
  · refine (N.centeredRight.iso_tensor a b y.snd).trans ?_
    exact (Category.assoc _ _ _).symm

end CenteredBimodule

end Canon
