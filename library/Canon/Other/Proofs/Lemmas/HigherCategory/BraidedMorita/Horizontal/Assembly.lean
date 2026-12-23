import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.ComponentwiseAction
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.PairCentering
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.Translations

/-!
# Horizontal composites from componentwise translations

A centred bimodule on a balanced Deligne–Kelly product of two centred bimodules over the middle
braided category, whose actions translate pairs componentwise, commute by the middle isomorphisms
and are centred by the outer centred structures, is their horizontal composite.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section

variable {k : Type w} [CommRing k] {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {P : Type u₄} [Category.{v₄} P] [Preadditive P] [Linear k P] (B : BalancedFunctor k A M N P)

private theorem balance_conj_left {a : A} {x m₁ m : M} (l : m₁ ≅ m) (c : x ⟶ m ⊙ᵣ a)
    {n₁ n : N} (r : n₁ ≅ n) :
    ((B.toFunctor.map (c ≫ l.inv ⊵ᵣ a)).app n₁ ≫ (B.balance m₁ a n₁).hom ≫
        (B.toFunctor.obj m₁).map (a ⊴ₗ r.hom)) ≫ (B.toFunctor.map l.hom).app (a ⊙ₗ n) =
      (B.toFunctor.map c).app n₁ ≫ (B.toFunctor.obj _).map r.hom ≫ (B.balance m a n).hom := by
  rw [Functor.map_comp, NatTrans.comp_app]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [NatTrans.naturality, ← reassoc_of% (B.balance_naturality_left l.hom a _),
    ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    MonoidalRightAction.inv_hom_actionHomLeft, CategoryTheory.Functor.map_id]
  exact (Category.id_comp _).trans (B.balance_naturality_right m a r.hom).symm

private theorem balance_conj_right {a : A} {m₁ m : M} (l : m₁ ≅ m) {n₁ n n' : N} (r : n₁ ≅ n)
    (c : a ⊙ₗ n ⟶ n') :
    ((B.toFunctor.map (l.inv ⊵ᵣ a)).app n₁ ≫ (B.balance m₁ a n₁).hom ≫
        (B.toFunctor.obj m₁).map (a ⊴ₗ r.hom ≫ c)) ≫ (B.toFunctor.map l.hom).app n' =
      (B.toFunctor.obj _).map r.hom ≫ (B.balance m a n).hom ≫ (B.toFunctor.obj m).map c := by
  simp only [Category.assoc]
  rw [NatTrans.naturality, ← reassoc_of% (B.balance_naturality_left l.hom a _),
    ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    MonoidalRightAction.inv_hom_actionHomLeft, CategoryTheory.Functor.map_id, Functor.map_comp]
  refine (Category.id_comp _).trans ?_
  rw [reassoc_of% (B.balance_naturality_right m a r.hom)]

end

namespace CenteredBimodule

attribute [local instance] outerRightAction outerLeftAction fstLeftAction sndLeftAction
  fstRightAction sndRightAction MonoidalLeftAction.monoidalOppositeLeftAction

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
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k]
  {Z : CenteredBimodule X Y} {B : BalancedFunctor k A₂.carrier M.carrier N.carrier Z.carrier}
  (s : SourceTranslations γ M N B) (t : TargetTranslations γ' M N B)

omit [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k] in
theorem sourceTranslations_pair {p p' : C₁.carrier × C₂.carrier} (f : p ⟶ p') {m m' : M.carrier}
    (g : m ⟶ m') {n n' : N.carrier} (h : n ⟶ n') :
    (γ.proj.map f ⊵ₗ (B.toFunctor.obj m).obj n ≫
        γ.proj.obj p' ⊴ₗ ((B.toFunctor.map g).app n ≫ (B.toFunctor.obj m').map h)) ≫
        (s.iso p' ⟨m', n'⟩).hom =
      (s.iso p ⟨m, n⟩).hom ≫ (B.toFunctor.map (f.1 ⊵ₗ m ≫ p'.1 ⊴ₗ g)).app _ ≫
        (B.toFunctor.obj _).map (f.2 ⊵ₗ n ≫ p'.2 ⊴ₗ h) := by
  let y : BalancedPair k A₂.carrier M.carrier N.carrier := ⟨m, n⟩
  let z : BalancedPair k A₂.carrier M.carrier N.carrier := ⟨m', n'⟩
  have h₂ := s.iso_naturality p' (BalancedPair.pair g h : y ⟶ z)
  rw [(sourcePairData M N).map_pair] at h₂
  refine ((congrArg (fun t ↦ (_ ≫ γ.proj.obj p' ⊴ₗ t) ≫ _)
    (BalancedPair.extendMap_pair B (x := y) (y := z) g h).symm).trans ?_).trans
      (congrArg (_ ≫ ·) (BalancedPair.extendMap_pair B
        (x := BalancedPair.ComponentwiseData.act p y) (y := BalancedPair.ComponentwiseData.act p' z)
        (f.1 ⊵ₗ m ≫ p'.1 ⊴ₗ g) (f.2 ⊵ₗ n ≫ p'.2 ⊴ₗ h)))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (s.iso_naturality_left f y)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  refine ((BalancedPair.extend B).map_comp _ _).symm.trans ?_
  exact congrArg _ (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _)

omit [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k] in
theorem targetTranslations_pair {q q' : D₁.carrier × D₂.carrier} (f : q ⟶ q') {m m' : M.carrier}
    (g : m ⟶ m') {n n' : N.carrier} (h : n ⟶ n') :
    ((B.toFunctor.obj m).obj n ⊴ᵣ γ'.proj.map f ≫
        ((B.toFunctor.map g).app n ≫ (B.toFunctor.obj m').map h) ⊵ᵣ γ'.proj.obj q') ≫
        (t.iso q' ⟨m', n'⟩).hom =
      (t.iso q ⟨m, n⟩).hom ≫
        (B.toFunctor.map (MonoidalRightAction.actionHomRight (C := D₁.carrier) m f.1 ≫
          g ⊵ᵣ q'.1)).app _ ≫
        (B.toFunctor.obj _).map (MonoidalRightAction.actionHomRight (C := D₂.carrier) n f.2 ≫
          h ⊵ᵣ q'.2) := by
  let y : BalancedPair k A₂.carrier M.carrier N.carrier := ⟨m, n⟩
  let z : BalancedPair k A₂.carrier M.carrier N.carrier := ⟨m', n'⟩
  have h₂ := t.iso_naturality q' (BalancedPair.pair g h : y ⟶ z)
  rw [(targetPairData M N).map_pair] at h₂
  refine ((congrArg (fun t ↦ (_ ≫ t ⊵ᵣ γ'.proj.obj q') ≫ _)
    (BalancedPair.extendMap_pair B (x := y) (y := z) g h).symm).trans ?_).trans
      (congrArg (_ ≫ ·) (BalancedPair.extendMap_pair B
        (x := BalancedPair.ComponentwiseData.act (mop q) y)
        (y := BalancedPair.ComponentwiseData.act (mop q') z)
        (MonoidalRightAction.actionHomRight (C := D₁.carrier) m f.1 ≫ g ⊵ᵣ q'.1)
        (MonoidalRightAction.actionHomRight (C := D₂.carrier) n f.2 ≫ h ⊵ᵣ q'.2)))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (t.iso_naturality_right f y)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  refine ((BalancedPair.extend B).map_comp _ _).symm.trans ?_
  exact congrArg _ (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _)

/-- Componentwise translations which commute by the middle isomorphisms make a balanced functor
componentwise. -/
noncomputable def componentwiseBalancedFunctor
    (hmid : ∀ p q y,
      (BimoduleCategory.middle k (γ.proj.obj p) ((BalancedPair.extend B).obj y)
          (γ'.proj.obj q)).hom ≫
        γ.proj.obj p ⊴ₗ (t.iso q y).hom ≫ (s.iso p _).hom =
      (s.iso p y).hom ⊵ᵣ γ'.proj.obj q ≫ (t.iso q _).hom ≫
        (BalancedPair.extend B).map (pairCommHom M N p (mop q) y)) :
    ComponentwiseBalancedFunctor γ γ' M N Z where
  toBalancedFunctor := B
  leftIso p m n := s.iso p ⟨m, n⟩
  rightIso m n q := t.iso q ⟨m, n⟩
  leftIso_naturality {p p'} f {m m'} g {n n'} h := by
    simp only [MonoidalLeftAction.actionHom_def]
    exact sourceTranslations_pair s f g h
  rightIso_naturality {m m'} g {n n'} h {q q'} f := by
    simp only [MonoidalRightAction.actionHom_def']
    exact targetTranslations_pair t f g h
  leftIso_assoc p p' m n :=
    (congrArg (_ ≫ ·) (BalancedPair.extendMap_pair B _ _).symm).trans
      (s.iso_tensor p p' ⟨m, n⟩).symm
  rightIso_assoc m n q q' :=
    (congrArg (_ ≫ ·) (BalancedPair.extendMap_pair B _ _).symm).trans
      (t.iso_tensor q q' ⟨m, n⟩).symm
  leftIso_unit m n :=
    (congrArg (_ ≫ ·) (BalancedPair.extendMap_pair B _ _).symm).trans (s.iso_unit ⟨m, n⟩).symm
  rightIso_unit m n :=
    (congrArg (_ ≫ ·) (BalancedPair.extendMap_pair B _ _).symm).trans (t.iso_unit ⟨m, n⟩).symm
  leftIso_balance p m a n := by
    let E := BalancedPair.extend B
    let z : BalancedPair k A₂.carrier M.carrier N.carrier :=
      ⟨m, (C₂.central.left.obj a).1 ⊙ₗ n⟩
    have hb := s.iso_naturality p (BalancedPair.balanceHom k m a n)
    have e₁ : E.map (BalancedPair.balanceHom k m a n) = (B.balance m a n).hom :=
      BalancedFunctor.IsBalancedDeligneKellyProduct.extendMap_balanceHom m a n
    have e₂ : E.map ((sourcePairData M N).map p (BalancedPair.balanceHom k m a n)) =
        (B.toFunctor.map ((sourcePairData M N).fstIso p m a).hom).app _ ≫
          (B.balance (p.1 ⊙ₗ m) a (p.2 ⊙ₗ n)).hom ≫
            (B.toFunctor.obj _).map ((sourcePairData M N).sndIso a p n).hom := by
      refine (congrArg (BalancedPair.extendMap B _ _)
        ((sourcePairData M N).map_homMk p a _ _)).trans
        ((BalancedPair.extendMap_homMk B a _ _).trans ?_)
      simp only [MonoidalLeftAction.actionHomRight_id]
      erw [Category.id_comp, Category.comp_id]
      rfl
    rw [e₁, e₂] at hb
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (_ ≫ ·)
      ((Functor.mapIso _ ((sourcePairData M N).sndIso a p n)).hom_inv_id)).trans
      (Category.comp_id _)
  rightIso_balance m a n q := by
    let E := BalancedPair.extend B
    have hb := t.iso_naturality q (BalancedPair.balanceHom k m a n)
    have e₁ : E.map (BalancedPair.balanceHom k m a n) = (B.balance m a n).hom :=
      BalancedFunctor.IsBalancedDeligneKellyProduct.extendMap_balanceHom m a n
    have e₂ : E.map ((targetPairData M N).map (mop q) (BalancedPair.balanceHom k m a n)) =
        (B.toFunctor.map ((targetPairData M N).fstIso (mop q) m a).hom).app _ ≫
          (B.balance (m ⊙ᵣ q.1) a (n ⊙ᵣ q.2)).hom ≫
            (B.toFunctor.obj _).map ((targetPairData M N).sndIso a (mop q) n).hom := by
      refine (congrArg (BalancedPair.extendMap B _ _)
        ((targetPairData M N).map_homMk (mop q) a _ _)).trans
        ((BalancedPair.extendMap_homMk B a _ _).trans ?_)
      simp only [MonoidalLeftAction.actionHomRight_id]
      erw [Category.id_comp, Category.comp_id]
      rfl
    rw [e₁, e₂] at hb
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (_ ≫ ·)
      ((Functor.mapIso _ ((targetPairData M N).sndIso a (mop q) n)).hom_inv_id)).trans
      (Category.comp_id _)
  actions_commute p m n q :=
    (congrArg (fun t ↦ _ ≫ _ ≫ t) (BalancedPair.extendMap_pair B _ _).symm).trans
      (hmid p q ⟨m, n⟩).symm
  leftIso_middle a m n := by
    have h := s.iso_middle a ⟨m, n⟩
    have e : (BalancedPair.extend B).map (sourceMiddle M N a ⟨m, n⟩) ≫
          (B.toFunctor.map (λₗ m).hom).app _ =
        (B.toFunctor.map (M.centeredRight.iso a m).hom).app _ ≫
          (B.toFunctor.obj _).map (λₗ n).hom ≫ (B.balance m a n).hom := by
      refine (congrArg (· ≫ _) (BalancedPair.extendMap_homMk B a _ _)).trans ?_
      exact balance_conj_left B (λₗ m) (M.centeredRight.iso a m).hom (λₗ n)
    exact ((congrArg (_ ≫ ·) e).symm.trans (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))
  rightIso_middle a m n := by
    have h := t.iso_middle a ⟨m, n⟩
    have e : (BalancedPair.extend B).map (targetMiddle M N a ⟨m, n⟩) ≫
          (B.toFunctor.map (ρᵣ m).hom).app _ =
        (B.toFunctor.obj _).map (ρᵣ n).hom ≫ (B.balance m a n).hom ≫
          (B.toFunctor.obj m).map (N.centeredLeft.iso a n).hom := by
      refine (congrArg (· ≫ _) (BalancedPair.extendMap_homMk B a _ _)).trans ?_
      exact balance_conj_right B (ρᵣ m) (ρᵣ n) (N.centeredLeft.iso a n).hom
    exact ((congrArg (_ ≫ ·) e).symm.trans (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))

/-- Componentwise translations which commute by the middle isomorphisms and are centred by the
outer centred structures exhibit a horizontal composite. -/
noncomputable def horizontalCompositionOfTranslations (hB : B.IsBalancedDeligneKellyProduct)
    (hmid : ∀ p q y,
      (BimoduleCategory.middle k (γ.proj.obj p) ((BalancedPair.extend B).obj y)
          (γ'.proj.obj q)).hom ≫
        γ.proj.obj p ⊴ₗ (t.iso q y).hom ≫ (s.iso p _).hom =
      (s.iso p y).hom ⊵ᵣ γ'.proj.obj q ≫ (t.iso q _).hom ≫
        (BalancedPair.extend B).map (pairCommHom M N p (mop q) y))
    (hleft : ∀ a y, (Z.centeredLeft.iso a ((BalancedPair.extend B).obj y)).hom ≫
        _ ⊴ᵣ γ'.leftIso.hom.app a ≫ (t.iso ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier) y).hom =
      γ.leftIso.hom.app a ⊵ₗ _ ≫ (s.iso ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier) y).hom ≫
        (BalancedPair.extend B).map (centeringLeftPair M N a y).hom)
    (hright : ∀ e y, (Z.centeredRight.iso e ((BalancedPair.extend B).obj y)).hom ≫
        _ ⊴ᵣ γ'.rightIso.hom.app e ≫ (t.iso (𝟙_ D₁.carrier, (D₂.central.right.obj e).1) y).hom =
      γ.rightIso.hom.app e ⊵ₗ _ ≫ (s.iso (𝟙_ C₁.carrier, (C₂.central.right.obj e).1) y).hom ≫
        (BalancedPair.extend B).map (centeringRightPair M N e y).hom) :
    HorizontalComposition γ γ' M N Z where
  toComponentwiseBalancedFunctor := componentwiseBalancedFunctor s t hmid
  universal := hB
  centeredLeft a m n := by
    have e : (BalancedPair.extend B).map (centeringLeftPair M N a ⟨m, n⟩).hom ≫
          (B.toFunctor.obj _).map (ρᵣ n).hom =
        (B.toFunctor.map (M.centeredLeft.iso a m).hom).app _ ≫
          (B.toFunctor.obj _).map (λₗ n).hom := by
      refine (congrArg (· ≫ _) (BalancedPair.extendMap_pair B _ _)).trans ?_
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      refine (Functor.map_comp _ _ _).symm.trans (congrArg _ ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
        (Category.comp_id _))
    have h := congrArg (· ≫ (B.toFunctor.obj _).map (ρᵣ n).hom) (hleft a ⟨m, n⟩)
    exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm.trans ((Category.assoc _ _ _).symm.trans
      h)).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
        (congrArg (fun t ↦ _ ≫ _ ≫ t) e)))
  centeredRight a m n := by
    have e : (BalancedPair.extend B).map (centeringRightPair M N a ⟨m, n⟩).hom ≫
          (B.toFunctor.map (ρᵣ m).hom).app _ =
        (B.toFunctor.obj _).map (N.centeredRight.iso a n).hom ≫
          (B.toFunctor.map (λₗ m).hom).app _ := by
      refine (congrArg (· ≫ _) (BalancedPair.extendMap_pair B _ _)).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      rw [NatTrans.naturality, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
      refine (congrArg (fun t ↦ (B.toFunctor.map t).app _ ≫ _) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)))).trans ?_
      exact (NatTrans.naturality _ _).symm
    have h := congrArg (· ≫ (B.toFunctor.map (ρᵣ m).hom).app _) (hright a ⟨m, n⟩)
    exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm.trans ((Category.assoc _ _ _).symm.trans
      h)).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
        (congrArg (fun t ↦ _ ≫ _ ≫ t) e)))

end CenteredBimodule

end Canon
