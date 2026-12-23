/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.CartesianSquares
import Canon.Lemmas.Supplements.PresentableMorita.MovedChains
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.ChainStarts
import Canon.Lemmas.Supplements.PresentableMorita.StrictChains

/-!
# Lifts to chains of families with strict fibres

Let `F` be a family of diagrams in the base of a coCartesian fibration `w`, and let the values of a
strict diagram `G` of infinity-categories move along the shapes of the family, naturally, in the
total space of `w`.  If at the starts of the shapes the values are the fibres, then the lifts of the
family to chains in the fibres are the chains of the values.

* `Supplements.movedLifts`: the chains of the values give lifts.
* `Supplements.areWeaklyEquivalent_chainLifts`: these are all lifts.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
  InfinityCat

noncomputable section

namespace Supplements

/-- Families of maps over the base, restricted and extended. -/
theorem curry_comp_spacesOver {B Z Z' : SSet.{u}} {X Y : (Over B)ᵒᵖ × Over B} (f : X ⟶ Y)
    (g : Z ⟶ Z') {h : X.1.unop.left ⊗ Z ⟶ X.2.left} (hh : h ≫ X.2.hom = fst _ _ ≫ X.1.unop.hom)
    {h' : Y.1.unop.left ⊗ Z' ⟶ Y.2.left} (hh' : h' ≫ Y.2.hom = fst _ _ ≫ Y.1.unop.hom)
    (e : Y.1.unop.left ◁ g ≫ h' = f.1.unop.left ▷ Z ≫ h ≫ f.2.left) :
    g ≫ mapOver.curry _ _ h' hh' = mapOver.curry _ _ h hh ≫ spacesOver.map f := by
  let s : mapOver X.1.unop.hom X.2.hom ⟶ mapOver Y.1.unop.hom Y.2.hom := spacesOver.map f
  have h₀ : Y.1.unop.left ◁ s ≫ mapOver.ev Y.1.unop.hom Y.2.hom =
      f.1.unop.left ▷ _ ≫ mapOver.ev X.1.unop.hom X.2.hom ≫ f.2.left := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
    rfl
  change _ = mapOver.curry _ _ h hh ≫ s
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev, e,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, h₀, whisker_exchange_assoc,
    ← Category.assoc (_ ◁ mapOver.curry _ _ h hh), mapOver.whiskerLeft_curry_ev]

variable {A : Type (u + 1)} [Category.{u} A] {V W : SSet.{u + 1}}
  {F : nerve A ⊗ NDelta.{u + 1} 2 ⟶ V} {w : W ⟶ V}
  {G : (nerve A).Elements × (Fin 2 → SimplexCategory)ᵒᵖ ⥤ CatObj.{u + 1}}
  (σ : ∀ a, ((familyShapes (nerve A) 2).obj a).unop.left ⊗ (G.obj a).carrier ⟶ W)
  (hσ : ∀ a, σ a ≫ w = fst _ _ ≫ ((familyShapes (nerve A) 2).obj a).unop.hom ≫ F)
  (hc : ∀ a s x, InfinityCat.IsInvertibleEdge (SSet.Edge.mk' x) →
    IsCoCartesianEdge w ((σ a).app _ (s, x)))
  (hn : ∀ {a b} (f : a ⟶ b),
    _ ◁ (show (G.obj a).carrier ⟶ (G.obj b).carrier from G.map f) ≫ σ b =
      ((familyShapes (nerve A) 2).map f).unop.left ▷ _ ≫ σ a)

/-- The chains of the values, moved along the shapes. -/
def movedLifts : lastSplit _ ⋙ Functor.uncurry.obj (G ⋙ chainsFunctor) ⟶
    Functor.prod' ((𝟭 _).prod (initFunctor 2).op ⋙ familyShapes (nerve A) 2 ⋙ (Over.map F).op)
      (CategoryTheory.Prod.snd _ _ ⋙ (Pi.eval (fun _ : Fin 3 => SimplexCategory) 2).op ⋙
        fibreChainsOver w) ⋙ spacesOver where
  app a := mapOver.curry _ _ (movedChains (σ _) (hσ _) (hc _) (a.2.unop 2))
    (movedChains_proj _ _ _ _)
  naturality _ _ f := curry_comp_spacesOver _ _ _ _
    (movedChains_natural _ _ _ (hσ _) (hc _)
      (Over.w ((Over.map F).map ((familyShapes (nerve A) 2).map _).unop))
      (hn (((𝟭 _).prod (initFunctor 2).op).map f)) (f.2.unop 2))

variable [SSet.Quasicategory V] (hw : IsCoCartesianFibration w)

/-- At the start of a shape the moved chains are chains in the fibre. -/
theorem movedLifts_chainAtStart (a : (nerve A).Elements × (Fin 3 → SimplexCategory)ᵒᵖ)
    (J : (G.obj (a.1, (initFunctor 2).op.obj a.2)).carrier ⟶
      (fibre w (startValue F a.1 a.2) : SSet.{u + 1}))
    (hJ : J ≫ (fibre w _).ι = lift (SSet.const (shapeStart _)) (𝟙 _) ≫ σ _) :
    (movedLifts σ hσ hc hn).app a ≫ chainAtStart F a.1 a.2 hw = coreMap ((ihom _).map J) := by
  let b := (a.1, (initFunctor 2).op.obj a.2)
  let l : SimplexCategory := a.2.unop 2
  let m := mapOver.curry _ _ (movedChains (σ b) (hσ b) (hc b) l) (movedChains_proj _ _ _ _)
  let s : Δ[0] ⟶ ((familyShapes (nerve A) 2).obj b).unop.left := SSet.const (shapeStart b)
  have h₁ : (m ≫ chainAtStart F a.1 a.2 hw) ≫ coreToChains l hw (startValue F a.1 a.2) =
      lift (SSet.const (shapeStart b)) (𝟙 _) ≫ movedChains (σ b) (hσ b) (hc b) l := by
    refine Eq.trans ?_ (mapOver.curry_pointIso _ (movedChains_proj _ _ _ _)
      (const_shapeStart_comp F a.1 a.2))
    refine (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (chainLiftsStart F w a.1 a.2 ≫ ·)
        (isPullback_coreToChains l hw _).isoPullback_inv_fst))).trans ?_)
    exact (Category.assoc _ _ _).symm
  refine (cancel_mono (coreToChains l hw (startValue F a.1 a.2))).1 (h₁.trans ?_)
  refine (cancel_mono (fibreChains w l).ι).1 ((Category.assoc _ _ _).trans
    ((congrArg (lift (SSet.const (shapeStart b)) (𝟙 _) ≫ ·) (movedChains_ι _ _ _ _)).trans ?_))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (lift (SSet.const (shapeStart b)) (𝟙 _) ≫ ·)
      (lift_fst _ _)).trans ?_)
    have h₂ : (core _).ι ≫ (ihom (SSet.stdSimplex.obj l)).map J ≫
        (ihom _).map (fibre w (startValue F a.1 a.2)).ι =
          lift (SSet.const (shapeStart b)) (𝟙 _) ≫ _ ◁ (core _).ι ≫ movedDiagrams _ (σ b) := by
      rw [← Functor.map_comp, hJ, ← const_movedDiagrams, lift_whiskerLeft_assoc, comp_lift_assoc,
        Category.id_comp, Category.comp_id, SSet.comp_const]
    exact h₂.symm
  · refine (Category.assoc _ _ _).trans ((congrArg (lift (SSet.const (shapeStart b)) (𝟙 _) ≫ ·)
      (lift_snd _ _)).trans ?_)
    rw [lift_fst_assoc]
    exact SSet.const_comp _ _

include σ hσ hc hn hw in
/-- **The lifts to chains of a family whose fibres are the values of a strict diagram** are the
chains of the values. -/
theorem areWeaklyEquivalent_chainLifts
    (hi : ∀ a, ∃ J : (G.obj a).carrier ⟶ (fibre w (F.app _ (((familyShapes (nerve A) 2).obj
        a).unop.hom.app _ (shapeStart a))) : SSet.{u + 1}),
      InfinityCat.IsEquivalence J ∧
        J ≫ (fibre w _).ι = lift (SSet.const (shapeStart a)) (𝟙 _) ≫ σ a) :
    CobordismProgram.AreWeaklyEquivalent (lastSplit _ ⋙ Functor.uncurry.obj (G ⋙ chainsFunctor))
      (Functor.uncurry.obj (chainLifts F w)) := by
  rw [chainLifts, Functor.uncurry_obj_curry_obj]
  refine .rel _ _ ⟨movedLifts σ hσ hc hn, fun a => ?_⟩
  obtain ⟨J, hJ, e⟩ := hi (a.1, (initFunctor 2).op.obj a.2)
  exact (isWeakEquivalence_chainAtStart F a.1 a.2 hw).of_comp_right
    ((movedLifts_chainAtStart σ hσ hc hn hw a J e) ▸ isWeakEquivalence_coreMap_ihom_map hJ _)

end Supplements

end
