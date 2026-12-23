import Canon.Other.Proofs.Lemmas.Category.Action.BimoduleDescent
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.Restriction
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CompositeDescent
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.PairCommutation
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.Translations

/-!
# The composites of the sources and of the targets commute

An action of a composite of the sources and one of a composite of the targets on a balanced
Deligne–Kelly product, both translating pairs componentwise, form a bimodule category whose middle
isomorphism on the values at pairs is that of the two centred bimodules.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction
  fstLeftAction sndLeftAction fstRightAction sndRightAction
  MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y}
  {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂}
  [∀ b : A₂.carrier, (MonoidalRightAction.actionRight M.carrier b).Additive]
  [∀ b : A₂.carrier, (MonoidalRightAction.actionRight M.carrier b).Linear k]
  [∀ b : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier b).Additive]
  [∀ b : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier b).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ,
    (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k]

namespace CenteredBimodule

open BalancedPair (extend)
open BalancedPair.ComponentwiseData (act)

variable {y z : BalancedPair k A₂.carrier M.carrier N.carrier}

omit [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k] in
theorem pairCommHom_naturality_left {p p' : C₁.carrier × C₂.carrier} (φ : p ⟶ p')
    (q : D₁.carrier × D₂.carrier) (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (targetPairData M N).map (mop q)
        (BalancedPair.pair (φ.1 ⊵ₗ y.fst) (φ.2 ⊵ₗ y.snd) : act p y ⟶ act p' y) ≫
        pairCommHom M N p' (mop q) y =
      pairCommHom M N p (mop q) y ≫
        (BalancedPair.pair (φ.1 ⊵ₗ (act (mop q) y).fst) (φ.2 ⊵ₗ (act (mop q) y).snd) :
          act p (act (mop q) y) ⟶ act p' (act (mop q) y)) := by
  rw [BalancedPair.ComponentwiseData.map_pair]
  refine (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _).trans
    (Eq.trans ?_ (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩)
      _ _ _ _).symm)
  congr 1
  · exact BimoduleCategory.middle_naturality_left φ.1 y.fst q.1
  · exact BimoduleCategory.middle_naturality_left φ.2 y.snd q.2

omit [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k] in
theorem pairCommHom_naturality_right (p : C₁.carrier × C₂.carrier)
    {q q' : D₁.carrier × D₂.carrier} (φ : q ⟶ q')
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (BalancedPair.pair (φ.mop ⊵ₗ (act p y).fst) (φ.mop ⊵ₗ (act p y).snd) :
        act (mop q) (act p y) ⟶ act (mop q') (act p y)) ≫ pairCommHom M N p (mop q') y =
      pairCommHom M N p (mop q) y ≫ (sourcePairData M N).map p
        (BalancedPair.pair (φ.mop ⊵ₗ y.fst) (φ.mop ⊵ₗ y.snd) :
          act (mop q) y ⟶ act (mop q') y) := by
  rw [BalancedPair.ComponentwiseData.map_pair]
  refine (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _).trans
    (Eq.trans ?_ (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩)
      _ _ _ _).symm)
  congr 1
  · exact BimoduleCategory.middle_naturality_right p.1 y.fst φ.1
  · exact BimoduleCategory.middle_naturality_right p.2 y.snd φ.2

theorem pairCommHom_tensor_left (p p' : C₁.carrier × C₂.carrier) (q : D₁.carrier × D₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    pairCommHom M N (p ⊗ p') (mop q) y ≫
        (BalancedPair.pair (αₗ p p' (act (mop q) y).fst).hom (αₗ p p' (act (mop q) y).snd).hom :
          act (p ⊗ p') (act (mop q) y) ⟶ act p (act p' (act (mop q) y))) =
      (targetPairData M N).map (mop q)
          (BalancedPair.pair (αₗ p p' y.fst).hom (αₗ p p' y.snd).hom :
            act (p ⊗ p') y ⟶ act p (act p' y)) ≫
        pairCommHom M N p (mop q) (act p' y) ≫
          (sourcePairData M N).map p (pairCommHom M N p' (mop q) y) := by
  erw [BalancedPair.ComponentwiseData.map_pair, BalancedPair.ComponentwiseData.map_pair]
  refine (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _).trans
    (Eq.trans ?_ ((congrArg (_ ≫ ·) (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩)
      (z := ⟨_, _⟩) _ _ _ _)).trans (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩)
        (z := ⟨_, _⟩) _ _ _ _)).symm)
  congr 1
  · exact BimoduleCategory.pentagon_left p.1 p'.1 y.fst q.1
  · exact BimoduleCategory.pentagon_left p.2 p'.2 y.snd q.2

theorem pairCommHom_tensor_right (p : C₁.carrier × C₂.carrier) (q q' : D₁.carrier × D₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    pairCommHom M N p (mop (q ⊗ q')) y ≫ (sourcePairData M N).map p
        (BalancedPair.pair (αₗ (mop q') (mop q) y.fst).hom (αₗ (mop q') (mop q) y.snd).hom :
          act (mop (q ⊗ q')) y ⟶ act (mop q') (act (mop q) y)) =
      (BalancedPair.pair (αₗ (mop q') (mop q) (act p y).fst).hom
          (αₗ (mop q') (mop q) (act p y).snd).hom :
          act (mop (q ⊗ q')) (act p y) ⟶ act (mop q') (act (mop q) (act p y))) ≫
        (targetPairData M N).map (mop q') (pairCommHom M N p (mop q) y) ≫
          pairCommHom M N p (mop q') (act (mop q) y) := by
  erw [BalancedPair.ComponentwiseData.map_pair, BalancedPair.ComponentwiseData.map_pair]
  refine (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _).trans
    (Eq.trans ?_ ((congrArg (_ ≫ ·) (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩)
      (z := ⟨_, _⟩) _ _ _ _)).trans (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩)
        (z := ⟨_, _⟩) _ _ _ _)).symm)
  congr 1
  · exact BimoduleCategory.pentagon_right p.1 y.fst q.1 q'.1
  · exact BimoduleCategory.pentagon_right p.2 y.snd q.2 q'.2

omit [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k] in
theorem pairCommHom_unit_left (q : D₁.carrier × D₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    pairCommHom M N (𝟙_ (C₁.carrier × C₂.carrier)) (mop q) y ≫
        (BalancedPair.pair (λₗ (act (mop q) y).fst).hom (λₗ (act (mop q) y).snd).hom :
          act (𝟙_ (C₁.carrier × C₂.carrier)) (act (mop q) y) ⟶ act (mop q) y) =
      (targetPairData M N).map (mop q) (BalancedPair.pair (λₗ y.fst).hom (λₗ y.snd).hom :
        act (𝟙_ (C₁.carrier × C₂.carrier)) y ⟶ y) := by
  rw [BalancedPair.ComponentwiseData.map_pair]
  refine (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _).trans ?_
  congr 1
  · exact BimoduleCategory.triangle_left y.fst q.1
  · exact BimoduleCategory.triangle_left y.snd q.2

omit [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k] in
theorem pairCommHom_unit_right (p : C₁.carrier × C₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    pairCommHom M N p (mop (𝟙_ (D₁.carrier × D₂.carrier))) y ≫ (sourcePairData M N).map p
        (BalancedPair.pair (λₗ y.fst).hom (λₗ y.snd).hom :
          act (𝟙_ (D₁.carrier × D₂.carrier)ᴹᵒᵖ) y ⟶ y) =
      (BalancedPair.pair (λₗ (act p y).fst).hom (λₗ (act p y).snd).hom :
        act (𝟙_ (D₁.carrier × D₂.carrier)ᴹᵒᵖ) (act p y) ⟶ act p y) := by
  erw [BalancedPair.ComponentwiseData.map_pair]
  refine (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _).trans ?_
  congr 1
  · exact BimoduleCategory.triangle_right p.1 y.fst
  · exact BimoduleCategory.triangle_right p.2 y.snd

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction X.carrier P] [MonoidalRightAction Y.carrier P]
  {B : BalancedFunctor k A₂.carrier M.carrier N.carrier P}
  (s : SourceTranslations γ M N B) (t : TargetTranslations γ' M N B)

/-- The commutation of the two actions on the value at a pair. -/
noncomputable def valueMiddle (p : C₁.carrier × C₂.carrier) (q : D₁.carrier × D₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (γ.proj.obj p ⊙ₗ (extend B).obj y) ⊙ᵣ γ'.proj.obj q ≅
      γ.proj.obj p ⊙ₗ ((extend B).obj y ⊙ᵣ γ'.proj.obj q) :=
  (MonoidalRightAction.actionRight P (γ'.proj.obj q)).mapIso (s.iso p y) ≪≫
    t.iso q (act p y) ≪≫ (extend B).mapIso (pairComm M N p (mop q) y) ≪≫
      (s.iso p (act (mop q) y)).symm ≪≫
    (MonoidalLeftAction.actionLeft P (γ.proj.obj p)).mapIso (t.iso q y).symm

theorem valueMiddle_comp (p : C₁.carrier × C₂.carrier) (q : D₁.carrier × D₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (valueMiddle s t p q y).hom ≫ γ.proj.obj p ⊴ₗ (t.iso q y).hom ≫
        (s.iso p (act (mop q) y)).hom =
      (s.iso p y).hom ⊵ᵣ γ'.proj.obj q ≫ (t.iso q (act p y)).hom ≫
        (extend B).map (pairCommHom M N p (mop q) y) := by
  change ((s.iso p y).hom ⊵ᵣ γ'.proj.obj q ≫ (t.iso q (act p y)).hom ≫
    (extend B).map (pairCommHom M N p (mop q) y) ≫ (s.iso p (act (mop q) y)).inv ≫
      γ.proj.obj p ⊴ₗ (t.iso q y).inv) ≫ _ ≫ _ = _
  simp only [Category.assoc]
  rw [← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.inv_hom_id,
    MonoidalLeftAction.actionHomRight_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

theorem valueMiddle_naturality (p : C₁.carrier × C₂.carrier) (q : D₁.carrier × D₂.carrier)
    (f : y ⟶ z) :
    (γ.proj.obj p ⊴ₗ (extend B).map f) ⊵ᵣ γ'.proj.obj q ≫ (valueMiddle s t p q z).hom =
      (valueMiddle s t p q y).hom ≫ γ.proj.obj p ⊴ₗ ((extend B).map f ⊵ᵣ γ'.proj.obj q) := by
  rw [← cancel_mono (γ.proj.obj p ⊴ₗ (t.iso q z).hom ≫ (s.iso p (act (mop q) z)).hom),
    Category.assoc, Category.assoc, valueMiddle_comp,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, s.iso_naturality,
    MonoidalRightAction.comp_actionHomLeft_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc,
    t.iso_naturality, MonoidalLeftAction.actionHomRight_comp_assoc, s.iso_naturality,
    reassoc_of% valueMiddle_comp, reassoc_of% t.iso_naturality]
  rw [← Functor.map_comp, ← Functor.map_comp, pairComm_natural]

omit [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k]
  [MonoidalRightAction Y.carrier P] in
/-- Translation by a middle isomorphism tensored with a pair. -/
theorem SourceTranslations.iso_whiskeredMiddle (x : C₁.carrier × C₂.carrier) (a : A₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    whiskeredMiddle (l := fun b ↦ ((C₁.central.right.obj b).1, 𝟙_ C₂.carrier))
        (r := fun b ↦ (𝟙_ C₁.carrier, (C₂.central.left.obj b).1)) γ.proj
        (fun b ↦ γ.middle.hom.app b) x a ⊵ₗ (extend B).obj y ≫
      (s.iso (x ⊗ ((𝟙_ C₁.carrier, (C₂.central.left.obj a).1) :
        C₁.carrier × C₂.carrier)) y).hom =
    (s.iso (x ⊗ (((C₁.central.right.obj a).1, 𝟙_ C₂.carrier) :
        C₁.carrier × C₂.carrier)) y).hom ≫
      (extend B).map ((BalancedPair.ComponentwiseData.pairIso (αₗ x _ y.fst) (αₗ x _ y.snd)).hom ≫
        (sourcePairData M N).map x (sourceMiddle M N a y) ≫
          (BalancedPair.ComponentwiseData.pairIso (αₗ x _ y.fst) (αₗ x _ y.snd)).inv) := by
  let l : C₁.carrier × C₂.carrier := ((C₁.central.right.obj a).1, 𝟙_ C₂.carrier)
  let r : C₁.carrier × C₂.carrier := (𝟙_ C₁.carrier, (C₂.central.left.obj a).1)
  let m : γ.proj.obj l ⟶ γ.proj.obj r := γ.middle.hom.app a
  let αl : act (x ⊗ l) y ≅ act x (act l y) :=
    BalancedPair.ComponentwiseData.pairIso (αₗ x l y.fst) (αₗ x l y.snd)
  let αr : act (x ⊗ r) y ≅ act x (act r y) :=
    BalancedPair.ComponentwiseData.pairIso (αₗ x r y.fst) (αₗ x r y.snd)
  have hl : δ γ.proj x l ⊵ₗ (extend B).obj y ≫ (αₗ _ _ _).hom ≫ γ.proj.obj x ⊴ₗ (s.iso l y).hom ≫
      (s.iso x (act l y)).hom = (s.iso (x ⊗ l) y).hom ≫ (extend B).map αl.hom := s.iso_tensor x l y
  have hr : δ γ.proj x r ⊵ₗ (extend B).obj y ≫ (αₗ _ _ _).hom ≫ γ.proj.obj x ⊴ₗ (s.iso r y).hom ≫
      (s.iso x (act r y)).hom = (s.iso (x ⊗ r) y).hom ≫ (extend B).map αr.hom := s.iso_tensor x r y
  have hm : m ⊵ₗ (extend B).obj y ≫ (s.iso r y).hom =
      (s.iso l y).hom ≫ (extend B).map (sourceMiddle M N a y) :=
    s.iso_middle a y
  have hr' : μ γ.proj x r ⊵ₗ (extend B).obj y ≫ (s.iso (x ⊗ r) y).hom =
      (αₗ _ _ _).hom ≫ γ.proj.obj x ⊴ₗ (s.iso r y).hom ≫ (s.iso x (act r y)).hom ≫
        (extend B).map αr.inv := by
    rw [← cancel_mono ((extend B).map αr.hom)]
    simp only [Category.assoc, Iso.map_inv_hom_id, Category.comp_id]
    rw [← hr, ← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.μ_δ,
      MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
  have hα : (γ.proj.obj x ◁ m) ⊵ₗ (extend B).obj y ≫ (αₗ _ _ _).hom =
      (αₗ _ _ _).hom ≫ γ.proj.obj x ⊴ₗ (m ⊵ₗ (extend B).obj y) := by
    simp
  change (δ γ.proj x l ≫ γ.proj.obj x ◁ m ≫ μ γ.proj x r) ⊵ₗ (extend B).obj y ≫
      (s.iso (x ⊗ r) y).hom =
    (s.iso (x ⊗ l) y).hom ≫
      (extend B).map (αl.hom ≫ (sourcePairData M N).map x (sourceMiddle M N a y) ≫ αr.inv)
  rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [hr', reassoc_of% hα, ← MonoidalLeftAction.actionHomRight_comp_assoc, hm,
    MonoidalLeftAction.actionHomRight_comp_assoc, reassoc_of% (s.iso_naturality x),
    reassoc_of% hl]
  simp only [Functor.map_comp]

omit [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k]
  [MonoidalLeftAction X.carrier P] in
/-- Translation from the right by a middle isomorphism tensored with a pair. -/
theorem TargetTranslations.iso_whiskeredMiddle (x : D₁.carrier × D₂.carrier) (a : A₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (extend B).obj y ⊴ᵣ whiskeredMiddle (l := fun b ↦ ((D₁.central.right.obj b).1, 𝟙_ D₂.carrier))
        (r := fun b ↦ (𝟙_ D₁.carrier, (D₂.central.left.obj b).1)) γ'.proj
        (fun b ↦ γ'.middle.hom.app b) x a ≫
      (t.iso (x ⊗ ((𝟙_ D₁.carrier, (D₂.central.left.obj a).1) :
        D₁.carrier × D₂.carrier)) y).hom =
    (t.iso (x ⊗ (((D₁.central.right.obj a).1, 𝟙_ D₂.carrier) :
        D₁.carrier × D₂.carrier)) y).hom ≫
      (extend B).map ((BalancedPair.ComponentwiseData.pairIso (αₗ _ (mop x) y.fst)
          (αₗ _ (mop x) y.snd)).hom ≫ targetMiddle M N a (act (mop x) y) ≫
        (BalancedPair.ComponentwiseData.pairIso (αₗ _ (mop x) y.fst)
          (αₗ _ (mop x) y.snd)).inv) := by
  let l : D₁.carrier × D₂.carrier := ((D₁.central.right.obj a).1, 𝟙_ D₂.carrier)
  let r : D₁.carrier × D₂.carrier := (𝟙_ D₁.carrier, (D₂.central.left.obj a).1)
  let m : γ'.proj.obj l ⟶ γ'.proj.obj r := γ'.middle.hom.app a
  let αl : act (mop (x ⊗ l)) y ≅ act (mop l) (act (mop x) y) :=
    BalancedPair.ComponentwiseData.pairIso (αₗ (mop l) (mop x) y.fst) (αₗ (mop l) (mop x) y.snd)
  let αr : act (mop (x ⊗ r)) y ≅ act (mop r) (act (mop x) y) :=
    BalancedPair.ComponentwiseData.pairIso (αₗ (mop r) (mop x) y.fst) (αₗ (mop r) (mop x) y.snd)
  have hl : (extend B).obj y ⊴ᵣ δ γ'.proj x l ≫ (αᵣ _ _ _).hom ≫
      (t.iso x y).hom ⊵ᵣ γ'.proj.obj l ≫ (t.iso l (act (mop x) y)).hom =
      (t.iso (x ⊗ l) y).hom ≫ (extend B).map αl.hom := t.iso_tensor x l y
  have hr : (extend B).obj y ⊴ᵣ δ γ'.proj x r ≫ (αᵣ _ _ _).hom ≫
      (t.iso x y).hom ⊵ᵣ γ'.proj.obj r ≫ (t.iso r (act (mop x) y)).hom =
      (t.iso (x ⊗ r) y).hom ≫ (extend B).map αr.hom := t.iso_tensor x r y
  have hm : (extend B).obj (act (mop x) y) ⊴ᵣ m ≫ (t.iso r (act (mop x) y)).hom =
      (t.iso l (act (mop x) y)).hom ≫ (extend B).map (targetMiddle M N a (act (mop x) y)) :=
    t.iso_middle a _
  have hr' : (extend B).obj y ⊴ᵣ μ γ'.proj x r ≫ (t.iso (x ⊗ r) y).hom =
      (αᵣ _ _ _).hom ≫ (t.iso x y).hom ⊵ᵣ γ'.proj.obj r ≫ (t.iso r (act (mop x) y)).hom ≫
        (extend B).map αr.inv := by
    rw [← cancel_mono ((extend B).map αr.hom)]
    simp only [Category.assoc, Iso.map_inv_hom_id, Category.comp_id]
    rw [← hr, ← MonoidalRightAction.actionHomRight_comp_assoc, Functor.Monoidal.μ_δ,
      MonoidalRightAction.actionHomRight_id, Category.id_comp]
  have hα : (extend B).obj y ⊴ᵣ (γ'.proj.obj x ◁ m) ≫ (αᵣ _ _ _).hom =
      (αᵣ _ _ _).hom ≫ ((extend B).obj y ⊙ᵣ γ'.proj.obj x) ⊴ᵣ m := by
    simp
  change (extend B).obj y ⊴ᵣ (δ γ'.proj x l ≫ γ'.proj.obj x ◁ m ≫ μ γ'.proj x r) ≫
      (t.iso (x ⊗ r) y).hom =
    (t.iso (x ⊗ l) y).hom ≫
      (extend B).map (αl.hom ≫ targetMiddle M N a (act (mop x) y) ≫ αr.inv)
  rw [MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.actionHomRight_comp]
  simp only [Category.assoc]
  have hx : ((extend B).obj y ⊙ᵣ γ'.proj.obj x) ⊴ᵣ m ≫ (t.iso x y).hom ⊵ᵣ γ'.proj.obj r =
      (t.iso x y).hom ⊵ᵣ γ'.proj.obj l ≫ (extend B).obj (act (mop x) y) ⊴ᵣ m :=
    MonoidalRightAction.action_exchange _ _
  rw [hr', reassoc_of% hα, reassoc_of% hx, reassoc_of% hm, reassoc_of% hl]
  simp only [Functor.map_comp]

theorem pairCommHom_sourceWhiskered (x : C₁.carrier × C₂.carrier) (a : A₂.carrier)
    (q : D₁.carrier × D₂.carrier) (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (targetPairData M N).map (mop q)
        ((BalancedPair.ComponentwiseData.pairIso (αₗ x _ y.fst) (αₗ x _ y.snd)).hom ≫
        (sourcePairData M N).map x (sourceMiddle M N a y) ≫
          (BalancedPair.ComponentwiseData.pairIso (αₗ x _ y.fst) (αₗ x _ y.snd)).inv) ≫
        pairCommHom M N
          (x ⊗ ((𝟙_ C₁.carrier, (C₂.central.left.obj a).1) : C₁.carrier × C₂.carrier)) (mop q) y =
      pairCommHom M N
          (x ⊗ (((C₁.central.right.obj a).1, 𝟙_ C₂.carrier) : C₁.carrier × C₂.carrier))
          (mop q) y ≫
        (BalancedPair.ComponentwiseData.pairIso (αₗ x _ (act (mop q) y).fst)
          (αₗ x _ (act (mop q) y).snd)).hom ≫
          (sourcePairData M N).map x (sourceMiddle M N a (act (mop q) y)) ≫
        (BalancedPair.ComponentwiseData.pairIso (αₗ x _ (act (mop q) y).fst)
          (αₗ x _ (act (mop q) y).snd)).inv := by
  let T := (targetPairData M N).map (x := y) (y := y)
  let l : C₁.carrier × C₂.carrier := ((C₁.central.right.obj a).1, 𝟙_ C₂.carrier)
  let r : C₁.carrier × C₂.carrier := (𝟙_ C₁.carrier, (C₂.central.left.obj a).1)
  let α : ∀ (z : BalancedPair k A₂.carrier M.carrier N.carrier) (p : C₁.carrier × C₂.carrier),
      act (x ⊗ p) z ≅ act x (act p z) :=
    fun z p ↦ BalancedPair.ComponentwiseData.pairIso (αₗ x p z.fst) (αₗ x p z.snd)
  have hl : pairCommHom M N (x ⊗ l) (mop q) y ≫ (α (act (mop q) y) l).hom =
      (targetPairData M N).map (mop q) (α y l).hom ≫ pairCommHom M N x (mop q) (act l y) ≫
        (sourcePairData M N).map x (pairCommHom M N l (mop q) y) :=
    pairCommHom_tensor_left x l q y
  have hr : pairCommHom M N (x ⊗ r) (mop q) y ≫ (α (act (mop q) y) r).hom =
      (targetPairData M N).map (mop q) (α y r).hom ≫ pairCommHom M N x (mop q) (act r y) ≫
        (sourcePairData M N).map x (pairCommHom M N r (mop q) y) :=
    pairCommHom_tensor_left x r q y
  change (targetPairData M N).map (mop q) ((α y l).hom ≫
      (sourcePairData M N).map x (sourceMiddle M N a y) ≫ (α y r).inv) ≫
        pairCommHom M N (x ⊗ r) (mop q) y =
    pairCommHom M N (x ⊗ l) (mop q) y ≫ (α (act (mop q) y) l).hom ≫
      (sourcePairData M N).map x (sourceMiddle M N a (act (mop q) y)) ≫
        (α (act (mop q) y) r).inv
  rw [← cancel_mono (α (act (mop q) y) r).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    BalancedPair.ComponentwiseData.map_comp]
  have hinv : (targetPairData M N).map (mop q) (α y r).inv ≫
      (targetPairData M N).map (mop q) (α y r).hom = 𝟙 _ := by
    rw [← BalancedPair.ComponentwiseData.map_comp, Iso.inv_hom_id]
    exact ((targetPairData M N).action k).actionHomRight_id (mop q) _
  rw [hr, reassoc_of% hinv, reassoc_of% pairComm_natural,
    ← BalancedPair.ComponentwiseData.map_comp, sourceMiddle_comm,
    BalancedPair.ComponentwiseData.map_comp, ← reassoc_of% hl]

theorem pairCommHom_targetWhiskered (p : C₁.carrier × C₂.carrier) (a : A₂.carrier)
    (x : D₁.carrier × D₂.carrier) (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    ((BalancedPair.ComponentwiseData.pairIso (αₗ _ (mop x) (act p y).fst)
          (αₗ _ (mop x) (act p y).snd)).hom ≫ targetMiddle M N a (act (mop x) (act p y)) ≫
        (BalancedPair.ComponentwiseData.pairIso (αₗ _ (mop x) (act p y).fst)
          (αₗ _ (mop x) (act p y).snd)).inv) ≫
        pairCommHom M N p
          (mop (x ⊗ ((𝟙_ D₁.carrier, (D₂.central.left.obj a).1) : D₁.carrier × D₂.carrier))) y =
      pairCommHom M N p
          (mop (x ⊗ (((D₁.central.right.obj a).1, 𝟙_ D₂.carrier) : D₁.carrier × D₂.carrier))) y ≫
        (sourcePairData M N).map p
          ((BalancedPair.ComponentwiseData.pairIso (αₗ _ (mop x) y.fst)
            (αₗ _ (mop x) y.snd)).hom ≫ targetMiddle M N a (act (mop x) y) ≫
          (BalancedPair.ComponentwiseData.pairIso (αₗ _ (mop x) y.fst)
            (αₗ _ (mop x) y.snd)).inv) := by
  let l : D₁.carrier × D₂.carrier := ((D₁.central.right.obj a).1, 𝟙_ D₂.carrier)
  let r : D₁.carrier × D₂.carrier := (𝟙_ D₁.carrier, (D₂.central.left.obj a).1)
  let α : ∀ (z : BalancedPair k A₂.carrier M.carrier N.carrier) (q : D₁.carrier × D₂.carrier),
      act (mop (x ⊗ q)) z ≅ act (mop q) (act (mop x) z) := fun z q ↦
    BalancedPair.ComponentwiseData.pairIso (αₗ (mop q) (mop x) z.fst) (αₗ (mop q) (mop x) z.snd)
  have hl : pairCommHom M N p (mop (x ⊗ l)) y ≫ (sourcePairData M N).map p (α y l).hom =
      (α (act p y) l).hom ≫ (targetPairData M N).map (mop l) (pairCommHom M N p (mop x) y) ≫
        pairCommHom M N p (mop l) (act (mop x) y) :=
    pairCommHom_tensor_right p x l y
  have hr : pairCommHom M N p (mop (x ⊗ r)) y ≫ (sourcePairData M N).map p (α y r).hom =
      (α (act p y) r).hom ≫ (targetPairData M N).map (mop r) (pairCommHom M N p (mop x) y) ≫
        pairCommHom M N p (mop r) (act (mop x) y) :=
    pairCommHom_tensor_right p x r y
  change ((α (act p y) l).hom ≫ targetMiddle M N a (act (mop x) (act p y)) ≫
      (α (act p y) r).inv) ≫ pairCommHom M N p (mop (x ⊗ r)) y =
    pairCommHom M N p (mop (x ⊗ l)) y ≫ (sourcePairData M N).map p
      ((α y l).hom ≫ targetMiddle M N a (act (mop x) y) ≫ (α y r).inv)
  have hinv : (sourcePairData M N).map p (α y r).inv ≫
      (sourcePairData M N).map p (α y r).hom = 𝟙 _ := by
    rw [← BalancedPair.ComponentwiseData.map_comp, Iso.inv_hom_id]
    exact ((sourcePairData M N).action k).actionHomRight_id p _
  have : IsIso ((sourcePairData M N).map p (α y r).hom) :=
    ⟨(sourcePairData M N).map p (α y r).inv, by
      rw [← BalancedPair.ComponentwiseData.map_comp, Iso.hom_inv_id]
      exact ((sourcePairData M N).action k).actionHomRight_id p _, hinv⟩
  rw [← cancel_mono ((sourcePairData M N).map p (α y r).hom)]
  simp only [Category.assoc, BalancedPair.ComponentwiseData.map_comp]
  rw [hinv, Category.comp_id, hr, Iso.inv_hom_id_assoc, reassoc_of% hl, targetMiddle_comm]
  have hn := targetMiddle_natural M N a (pairCommHom M N p (mop x) y)
  rw [← reassoc_of% hn]

/-- Morphisms between values of the projection of the sources that translate pairs compatibly
commute with the middle isomorphism of values. -/
theorem valueMiddle_naturality_left {p p' : C₁.carrier × C₂.carrier}
    (f : γ.proj.obj p ⟶ γ.proj.obj p')
    (W : ∀ y : BalancedPair k A₂.carrier M.carrier N.carrier, act p y ⟶ act p' y)
    (h₁ : ∀ y, f ⊵ₗ (extend B).obj y ≫ (s.iso p' y).hom = (s.iso p y).hom ≫ (extend B).map (W y))
    (h₂ : ∀ q y, (targetPairData M N).map (mop q) (W y) ≫ pairCommHom M N p' (mop q) y =
      pairCommHom M N p (mop q) y ≫ W (act (mop q) y))
    (q : D₁.carrier × D₂.carrier) (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (f ⊵ₗ (extend B).obj y) ⊵ᵣ γ'.proj.obj q ≫ (valueMiddle s t p' q y).hom =
      (valueMiddle s t p q y).hom ≫ f ⊵ₗ ((extend B).obj y ⊙ᵣ γ'.proj.obj q) := by
  rw [← cancel_mono (γ.proj.obj p' ⊴ₗ (t.iso q y).hom ≫ (s.iso p' (act (mop q) y)).hom),
    Category.assoc, Category.assoc, valueMiddle_comp,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, h₁,
    MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% t.iso_naturality,
    ← Functor.map_comp, h₂, ← MonoidalLeftAction.action_exchange_assoc, h₁,
    reassoc_of% valueMiddle_comp, ← Functor.map_comp]

/-- Morphisms between values of the projection of the targets that translate pairs compatibly
commute with the middle isomorphism of values. -/
theorem valueMiddle_naturality_right {q q' : D₁.carrier × D₂.carrier}
    (f : γ'.proj.obj q ⟶ γ'.proj.obj q')
    (W : ∀ y : BalancedPair k A₂.carrier M.carrier N.carrier, act (mop q) y ⟶ act (mop q') y)
    (h₁ : ∀ y, (extend B).obj y ⊴ᵣ f ≫ (t.iso q' y).hom = (t.iso q y).hom ≫ (extend B).map (W y))
    (h₂ : ∀ p y, W (act p y) ≫ pairCommHom M N p (mop q') y =
      pairCommHom M N p (mop q) y ≫ (sourcePairData M N).map p (W y))
    (p : C₁.carrier × C₂.carrier) (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (γ.proj.obj p ⊙ₗ (extend B).obj y) ⊴ᵣ f ≫ (valueMiddle s t p q' y).hom =
      (valueMiddle s t p q y).hom ≫ γ.proj.obj p ⊴ₗ ((extend B).obj y ⊴ᵣ f) := by
  have hx : (γ.proj.obj p ⊙ₗ (extend B).obj y) ⊴ᵣ f ≫ (s.iso p y).hom ⊵ᵣ γ'.proj.obj q' =
      (s.iso p y).hom ⊵ᵣ γ'.proj.obj q ≫ (extend B).obj (act p y) ⊴ᵣ f :=
    MonoidalRightAction.action_exchange _ _
  rw [← cancel_mono (γ.proj.obj p ⊴ₗ (t.iso q' y).hom ≫ (s.iso p (act (mop q') y)).hom),
    Category.assoc, Category.assoc, valueMiddle_comp, reassoc_of% hx, reassoc_of% h₁,
    ← Functor.map_comp, h₂, ← MonoidalLeftAction.actionHomRight_comp_assoc, h₁,
    MonoidalLeftAction.actionHomRight_comp_assoc, s.iso_naturality,
    reassoc_of% valueMiddle_comp, ← Functor.map_comp]

include s t in
/-- Componentwise translations of balanced pairs by a composite of the sources and one of the
targets form a bimodule category whose middle isomorphism on values is componentwise. -/
theorem exists_bimoduleCategory_of_translations (hB : B.IsBalancedDeligneKellyProduct) :
    ∃ _ : BimoduleCategory k X.carrier Y.carrier P, ∀ p q y,
      (BimoduleCategory.middle k (γ.proj.obj p) ((extend B).obj y) (γ'.proj.obj q)).hom ≫
          γ.proj.obj p ⊴ₗ (t.iso q y).hom ≫ (s.iso p (act (mop q) y)).hom =
        (s.iso p y).hom ⊵ᵣ γ'.proj.obj q ≫ (t.iso q (act p y)).hom ≫
          (extend B).map (pairCommHom M N p (mop q) y) := by
  have := hB.isLocallyPresentable
  have R := hB.restrictsUniquely
  have hl := s.cocontinuous
  have hr := t.cocontinuous
  have hF : ∀ p q, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft P (γ.proj.obj p) ⋙
      MonoidalRightAction.actionRight P (γ'.proj.obj q)) := fun p q ↦ (hl _).comp (hr _)
  have hG : ∀ p q, IsCocontinuousLinear k (MonoidalRightAction.actionRight P (γ'.proj.obj q) ⋙
      MonoidalLeftAction.actionLeft P (γ.proj.obj p)) := fun p q ↦ (hr _).comp (hl _)
  let L := fun p q ↦ R.liftIso (hF p q) (hG p q) (valueMiddle s t p q)
    fun _ _ f ↦ valueMiddle_naturality s t p q f
  obtain ⟨μ, hnat, hμ⟩ : ∃ μ : ∀ p (z : P) q,
      (γ.proj.obj p ⊙ₗ z) ⊙ᵣ γ'.proj.obj q ≅ γ.proj.obj p ⊙ₗ (z ⊙ᵣ γ'.proj.obj q),
      (∀ p q {z z' : P} (u : z ⟶ z'), (γ.proj.obj p ⊴ₗ u) ⊵ᵣ γ'.proj.obj q ≫ (μ p z' q).hom =
        (μ p z q).hom ≫ γ.proj.obj p ⊴ₗ (u ⊵ᵣ γ'.proj.obj q)) ∧
      ∀ p q y, (μ p ((extend B).obj y) q).hom = (valueMiddle s t p q y).hom :=
    ⟨fun p z q ↦ (L p q).app z, fun p q _ _ u ↦ (L p q).hom.naturality u,
      fun p q y ↦ R.lift_app _ _ _ _ y⟩
  have ext : ∀ {F G : P ⥤ P}, IsCocontinuousLinear k F → IsCocontinuousLinear k G →
      ∀ f g : ∀ z, F.obj z ⟶ G.obj z,
      (∀ {z z'} (u : z ⟶ z'), F.map u ≫ f z' = f z ≫ G.map u) →
      (∀ {z z'} (u : z ⟶ z'), F.map u ≫ g z' = g z ≫ G.map u) →
      (∀ y, f ((extend B).obj y) = g ((extend B).obj y)) → ∀ z, f z = g z :=
    fun hF hG f g hf hg h z ↦ congr_app (R.ext hF hG
      (η := { app := f, naturality := fun _ _ u ↦ hf u })
      (θ := { app := g, naturality := fun _ _ u ↦ hg u }) h) z
  let c : CommuteOnValues (Z := P) γ.proj γ'.proj γ.valueFamily γ'.valueFamily :=
    { μ := μ
      naturality := fun p _ _ u q ↦ hnat p q u
      naturality_left := fun p p' f hf z q ↦ by
        refine ext (hF p q) (hG p' q) (fun z ↦ ((f ⊵ₗ z) ⊵ᵣ γ'.proj.obj q ≫ (μ p' z q).hom :))
          (fun z ↦ ((μ p z q).hom ≫ f ⊵ₗ (z ⊙ᵣ γ'.proj.obj q) :))
          (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) (fun v ↦ ?_) z
        · change (γ.proj.obj p ⊴ₗ u) ⊵ᵣ γ'.proj.obj q ≫ _ ≫ _ =
            (_ ≫ _) ≫ γ.proj.obj p' ⊴ₗ (u ⊵ᵣ γ'.proj.obj q)
          rw [← MonoidalRightAction.comp_actionHomLeft_assoc, MonoidalLeftAction.action_exchange,
            MonoidalRightAction.comp_actionHomLeft_assoc, hnat, Category.assoc]
        · change (γ.proj.obj p ⊴ₗ u) ⊵ᵣ γ'.proj.obj q ≫ _ ≫ _ =
            (_ ≫ _) ≫ γ.proj.obj p' ⊴ₗ (u ⊵ᵣ γ'.proj.obj q)
          rw [reassoc_of% hnat, MonoidalLeftAction.action_exchange, Category.assoc]
        · rw [hμ, hμ]
          obtain ⟨g, rfl⟩ | hf := hf
          · exact valueMiddle_naturality_left s t _ _ (fun y ↦ s.iso_naturality_left g y)
              (fun q y ↦ pairCommHom_naturality_left g q y) q v
          · obtain ⟨x, a⟩ := hf
            exact valueMiddle_naturality_left s t _ _ (fun y ↦ s.iso_whiskeredMiddle x a y)
              (fun q y ↦ pairCommHom_sourceWhiskered x a q y) q v
      naturality_right := fun p z q q' f hf ↦ by
        refine ext (hF p q) (hG p q') (fun z ↦ ((γ.proj.obj p ⊙ₗ z) ⊴ᵣ f ≫ (μ p z q').hom :))
          (fun z ↦ ((μ p z q).hom ≫ γ.proj.obj p ⊴ₗ (z ⊴ᵣ f) :))
          (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) (fun v ↦ ?_) z
        · change (γ.proj.obj p ⊴ₗ u) ⊵ᵣ γ'.proj.obj q ≫ _ ≫ _ =
            (_ ≫ _) ≫ γ.proj.obj p ⊴ₗ (u ⊵ᵣ γ'.proj.obj q')
          rw [← MonoidalRightAction.action_exchange_assoc, hnat, Category.assoc]
        · change (γ.proj.obj p ⊴ₗ u) ⊵ᵣ γ'.proj.obj q ≫ _ ≫ _ =
            (_ ≫ _) ≫ γ.proj.obj p ⊴ₗ (u ⊵ᵣ γ'.proj.obj q')
          rw [reassoc_of% hnat, ← MonoidalLeftAction.actionHomRight_comp,
            ← MonoidalRightAction.action_exchange, MonoidalLeftAction.actionHomRight_comp,
            Category.assoc]
        · rw [hμ, hμ]
          obtain ⟨g, rfl⟩ | hf := hf
          · exact valueMiddle_naturality_right s t _ _ (fun y ↦ t.iso_naturality_right g y)
              (fun p y ↦ pairCommHom_naturality_right p g y) p v
          · obtain ⟨x, a⟩ := hf
            exact valueMiddle_naturality_right s t _ _ (fun y ↦ t.iso_whiskeredMiddle x a y)
              (fun p y ↦ pairCommHom_targetWhiskered p a x y) p v
      pentagon_left := fun p p' z q ↦ by
        refine ext (hF (p ⊗ p') q) ((hG p' q).comp (hl (γ.proj.obj p)))
          (fun z ↦
            ((μ (p ⊗ p') z q).hom ≫ δ γ.proj p p' ⊵ₗ (z ⊙ᵣ γ'.proj.obj q) ≫ (αₗ _ _ _).hom :))
          (fun z ↦ ((δ γ.proj p p' ⊵ₗ z ≫ (αₗ _ _ _).hom) ⊵ᵣ γ'.proj.obj q ≫
            (μ p (γ.proj.obj p' ⊙ₗ z) q).hom ≫ γ.proj.obj p ⊴ₗ (μ p' z q).hom :))
          (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) (fun y ↦ ?_) z
        · change (γ.proj.obj (p ⊗ p') ⊴ₗ u) ⊵ᵣ γ'.proj.obj q ≫ _ ≫ _ ≫ _ =
            (_ ≫ _ ≫ _) ≫ γ.proj.obj p ⊴ₗ (γ.proj.obj p' ⊴ₗ (u ⊵ᵣ γ'.proj.obj q))
          rw [reassoc_of% hnat, MonoidalLeftAction.action_exchange_assoc,
            MonoidalLeftAction.tensor_actionHomRight]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        · change (γ.proj.obj (p ⊗ p') ⊴ₗ u) ⊵ᵣ γ'.proj.obj q ≫ _ ≫ _ ≫ _ =
            (_ ≫ _ ≫ _) ≫ γ.proj.obj p ⊴ₗ (γ.proj.obj p' ⊴ₗ (u ⊵ᵣ γ'.proj.obj q))
          rw [← MonoidalRightAction.comp_actionHomLeft_assoc,
            MonoidalLeftAction.action_exchange_assoc, MonoidalLeftAction.tensor_actionHomRight]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
            MonoidalRightAction.comp_actionHomLeft]
          rw [reassoc_of% hnat, ← MonoidalLeftAction.actionHomRight_comp, hnat,
            MonoidalLeftAction.actionHomRight_comp]
        · refine (cancel_mono (γ.proj.obj p ⊴ₗ (γ.proj.obj p' ⊴ₗ (t.iso q y).hom) ≫
            γ.proj.obj p ⊴ₗ (s.iso p' (act (mop q) y)).hom ≫ (s.iso p _).hom)).1 ?_
          have ha : (αₗ (γ.proj.obj p) (γ.proj.obj p') ((extend B).obj y ⊙ᵣ γ'.proj.obj q)).hom ≫
              γ.proj.obj p ⊴ₗ (γ.proj.obj p' ⊴ₗ (t.iso q y).hom) =
              (γ.proj.obj p ⊗ γ.proj.obj p') ⊴ₗ (t.iso q y).hom ≫ (αₗ _ _ _).hom := by
            simp
          simp only [Category.assoc]
          rw [reassoc_of% ha, ← MonoidalLeftAction.action_exchange_assoc, s.iso_tensor, hμ,
            hμ, reassoc_of% valueMiddle_comp, ← MonoidalLeftAction.actionHomRight_comp_assoc,
            ← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc, valueMiddle_comp,
            MonoidalLeftAction.actionHomRight_comp_assoc, ← reassoc_of% hnat, hμ,
            MonoidalLeftAction.actionHomRight_comp_assoc, s.iso_naturality,
            reassoc_of% valueMiddle_comp, ← MonoidalRightAction.comp_actionHomLeft_assoc,
            ← MonoidalRightAction.comp_actionHomLeft_assoc]
          simp only [Category.assoc]
          rw [s.iso_tensor, MonoidalRightAction.comp_actionHomLeft_assoc,
            reassoc_of% t.iso_naturality, ← Functor.map_comp, ← Functor.map_comp,
            ← Functor.map_comp, pairCommHom_tensor_left]
      pentagon_right := fun p z q q' ↦ by
        refine ext (hF p (q ⊗ q'))
          (((hr (γ'.proj.obj q)).comp (hr (γ'.proj.obj q'))).comp (hl (γ.proj.obj p)))
          (fun z ↦ ((μ p z (q ⊗ q')).hom ≫
            γ.proj.obj p ⊴ₗ (z ⊴ᵣ δ γ'.proj q q' ≫ (αᵣ _ _ _).hom) :))
          (fun z ↦ ((γ.proj.obj p ⊙ₗ z) ⊴ᵣ δ γ'.proj q q' ≫ (αᵣ _ _ _).hom ≫
            (μ p z q).hom ⊵ᵣ γ'.proj.obj q' ≫ (μ p (z ⊙ᵣ γ'.proj.obj q) q').hom :))
          (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) (fun y ↦ ?_) z
        · change (γ.proj.obj p ⊴ₗ u) ⊵ᵣ γ'.proj.obj (q ⊗ q') ≫ _ ≫ _ =
            (_ ≫ _) ≫ γ.proj.obj p ⊴ₗ ((u ⊵ᵣ γ'.proj.obj q) ⊵ᵣ γ'.proj.obj q')
          rw [reassoc_of% hnat, ← MonoidalLeftAction.actionHomRight_comp,
            ← MonoidalRightAction.action_exchange_assoc, MonoidalRightAction.actionHomLeft_tensor]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
            MonoidalLeftAction.actionHomRight_comp]
        · change (γ.proj.obj p ⊴ₗ u) ⊵ᵣ γ'.proj.obj (q ⊗ q') ≫ _ ≫ _ ≫ _ =
            (_ ≫ _ ≫ _) ≫ γ.proj.obj p ⊴ₗ ((u ⊵ᵣ γ'.proj.obj q) ⊵ᵣ γ'.proj.obj q')
          rw [← MonoidalRightAction.action_exchange_assoc,
            MonoidalRightAction.actionHomLeft_tensor]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [← MonoidalRightAction.comp_actionHomLeft_assoc, hnat,
            MonoidalRightAction.comp_actionHomLeft_assoc, hnat]
        · refine (cancel_mono (γ.proj.obj p ⊴ₗ (t.iso q y).hom ⊵ᵣ γ'.proj.obj q' ≫
            γ.proj.obj p ⊴ₗ (t.iso q' (act (mop q) y)).hom ≫ (s.iso p _).hom)).1 ?_
          simp only [Category.assoc]
          rw [← MonoidalLeftAction.actionHomRight_comp_assoc,
            ← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc, Category.assoc,
            t.iso_tensor, MonoidalLeftAction.actionHomRight_comp_assoc, s.iso_naturality,
            hμ, reassoc_of% valueMiddle_comp, ← reassoc_of% hnat, hμ, hμ, valueMiddle_comp,
            ← MonoidalRightAction.comp_actionHomLeft_assoc,
            ← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc, valueMiddle_comp]
          simp only [MonoidalRightAction.comp_actionHomLeft_assoc]
          have hα : (αᵣ (γ.proj.obj p ⊙ₗ (extend B).obj y) (γ'.proj.obj q) (γ'.proj.obj q')).hom ≫
              ((s.iso p y).hom ⊵ᵣ γ'.proj.obj q) ⊵ᵣ γ'.proj.obj q' =
              (s.iso p y).hom ⊵ᵣ (γ'.proj.obj q ⊗ γ'.proj.obj q') ≫ (αᵣ _ _ _).hom := by
            simp
          rw [reassoc_of% hα, MonoidalRightAction.action_exchange_assoc,
            reassoc_of% t.iso_naturality, reassoc_of% t.iso_tensor]
          simp only [← Functor.map_comp]
          rw [pairCommHom_tensor_right]
      triangle_left := fun z q ↦ by
        refine ext (hF (𝟙_ _) q) (hr (γ'.proj.obj q))
          (fun z ↦ ((μ (𝟙_ _) z q).hom ≫ η γ.proj ⊵ₗ (z ⊙ᵣ γ'.proj.obj q) ≫ (λₗ _).hom :))
          (fun z ↦ ((η γ.proj ⊵ₗ z ≫ (λₗ _).hom) ⊵ᵣ γ'.proj.obj q :))
          (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) (fun y ↦ ?_) z
        · change (γ.proj.obj (𝟙_ _) ⊴ₗ u) ⊵ᵣ γ'.proj.obj q ≫ _ ≫ _ = (_ ≫ _) ≫ u ⊵ᵣ γ'.proj.obj q
          rw [reassoc_of% hnat, MonoidalLeftAction.action_exchange_assoc]
          simp
        · change (γ.proj.obj (𝟙_ _) ⊴ₗ u) ⊵ᵣ γ'.proj.obj q ≫ _ = _ ≫ u ⊵ᵣ γ'.proj.obj q
          rw [← MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.action_exchange_assoc]
          simp
        · refine (cancel_mono (t.iso q y).hom).1 ?_
          simp only [Category.assoc]
          rw [MonoidalLeftAction.actionUnitIso_hom_naturality,
            ← MonoidalLeftAction.action_exchange_assoc, s.iso_unit, hμ,
            reassoc_of% valueMiddle_comp, s.iso_unit,
            MonoidalRightAction.comp_actionHomLeft_assoc, t.iso_naturality, ← Functor.map_comp,
            pairCommHom_unit_left]
      triangle_right := fun p z ↦ by
        refine ext (hF p (𝟙_ _)) (hl (γ.proj.obj p))
          (fun z ↦ ((μ p z (𝟙_ _)).hom ≫ γ.proj.obj p ⊴ₗ (z ⊴ᵣ η γ'.proj ≫ (ρᵣ _).hom) :))
          (fun z ↦ ((γ.proj.obj p ⊙ₗ z) ⊴ᵣ η γ'.proj ≫ (ρᵣ _).hom :))
          (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) (fun y ↦ ?_) z
        · change (γ.proj.obj p ⊴ₗ u) ⊵ᵣ γ'.proj.obj (𝟙_ _) ≫ _ ≫ _ = (_ ≫ _) ≫ γ.proj.obj p ⊴ₗ u
          rw [reassoc_of% hnat, ← MonoidalLeftAction.actionHomRight_comp,
            ← MonoidalRightAction.action_exchange_assoc]
          simp
        · change (γ.proj.obj p ⊴ₗ u) ⊵ᵣ γ'.proj.obj (𝟙_ _) ≫ _ ≫ _ = (_ ≫ _) ≫ γ.proj.obj p ⊴ₗ u
          rw [← MonoidalRightAction.action_exchange_assoc]
          simp
        · refine (cancel_mono (s.iso p y).hom).1 ?_
          simp only [Category.assoc]
          rw [t.iso_unit, MonoidalLeftAction.actionHomRight_comp_assoc, s.iso_naturality, hμ,
            reassoc_of% valueMiddle_comp, ← Functor.map_comp, pairCommHom_unit_right,
            ← t.iso_unit, ← MonoidalRightAction.action_exchange_assoc]
          simp }
  obtain ⟨H, hH⟩ := Canon.exists_bimoduleCategory γ.descendsAlong γ'.descendsAlong
    s.cocontinuous' t.cocontinuous' hl hr c (k := k) (fun x ↦ (hl x).isRightExactLinear)
    (fun z ↦ ((s.cocontinuous' z).isRightExactLinear :)) (fun x ↦ (hr x).isRightExactLinear)
    (fun z ↦ ((t.cocontinuous' z).isRightExactLinear :))
  refine ⟨H, fun p q y ↦ ?_⟩
  rw [hH]
  change (μ p _ q).hom ≫ _ = _
  rw [hμ]
  exact valueMiddle_comp s t p q y

end CenteredBimodule

end Canon
