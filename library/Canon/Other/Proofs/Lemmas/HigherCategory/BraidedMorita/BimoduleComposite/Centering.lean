import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.OuterActions
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.PairCentering

/-!
# The centred structure of a balanced Deligne–Kelly product

Centred structures of two composable bimodule categories combine, through the balancing, to a
centred structure of their balanced Deligne–Kelly product with its outer actions.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.15.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v v₀ u u₀ u₁ u₂ u₃ u₄ u₅

namespace BalancedFunctor.IsBalancedDeligneKellyProduct

attribute [local instance] BalancedPair.leftAction BalancedPair.rightAction
  MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k]
  {Z : Type u₀} [Category.{v₀} Z] [MonoidalCategory Z]
  {A : Type u₄} [Category.{v} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {E : Type u₅} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction C M] [BimoduleCategory k A C M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction E N] [BimoduleCategory k C E N]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {B : BalancedFunctor k C M N P} (h : B.IsBalancedDeligneKellyProduct)
  (hMl' : ∀ m : M, IsCocontinuousLinear k (MonoidalLeftAction.actionRight A m))
  (hNr' : ∀ n : N, IsCocontinuousLinear k (MonoidalRightAction.actionLeft E n))
  (L : ActionExtension (BalancedPair.extend B) (cocontinuousLinearFunctors k P P) A)
  (R : ActionExtension (BalancedPair.extend B) (cocontinuousLinearFunctors k P P) Eᴹᵒᵖ)
  {F : Z ⥤ DrinfeldCenter A} [F.Monoidal] {G : Z ⥤ DrinfeldCenter C} [G.Monoidal]
  {H : Z ⥤ DrinfeldCenter E} [H.Monoidal]
  (η : CenteredStructure k F G M) (η' : CenteredStructure k G H N)

/-- The comparison of the two outer actions at a pair, through the balancing. -/
noncomputable def centeringApp (a : Z) (y : BalancedPair k C M N) :
    (BalancedPair.extend B).obj (BalancedPair.actFst (F.obj a).1 y) ≅
      (BalancedPair.extend B).obj (BalancedPair.actSnd y (H.obj a).1) :=
  (B.toFunctor.mapIso (η.iso a y.fst)).app y.snd ≪≫ B.balance y.fst (G.obj a).1 y.snd ≪≫
    (B.toFunctor.obj y.fst).mapIso (η'.iso a y.snd)

theorem centeringApp_hom (a : Z) (y : BalancedPair k C M N) :
    (centeringApp (B := B) η η' a y).hom =
      (BalancedPair.extend B).map (BalancedPair.centeringHom η η' a y) :=
  (BalancedPair.extendMap_homMk B (x := BalancedPair.actFst (F.obj a).1 y)
    (y := BalancedPair.actSnd y (H.obj a).1) (G.obj a).1 _ _).symm

/-- The comparison of the two outer actions on the product. -/
noncomputable def centeringIso (a : Z) :
    L.functor (F.obj a).1 ≅ R.functor (.mop (H.obj a).1) :=
  h.restrictsUniquely.liftIso (L.mem _) (R.mem _)
    (fun y ↦ L.iso (F.obj a).1 y ≪≫ centeringApp η η' a y ≪≫
      (R.iso (.mop (H.obj a).1) y).symm) fun y z p ↦ by
      simp only [Iso.trans_hom, Iso.symm_hom, centeringApp_hom]
      rw [L.iso_naturality_assoc]
      erw [← (BalancedPair.extend B).map_comp_assoc]
      rw [show (F.obj a).1 ⊴ₗ p ≫ BalancedPair.centeringHom η η' a z =
          BalancedPair.centeringHom η η' a y ≫ BalancedPair.actSndMap (H.obj a).1 p from
        BalancedPair.centeringHom_natural η η' a p, Functor.map_comp]
      simp only [Category.assoc]
      rw [R.inv_naturality]
      rfl

theorem centeringIso_hom_app (a : Z) (y : BalancedPair k C M N) :
    (h.centeringIso L R η η' a).hom.app ((BalancedPair.extend B).obj y) =
      (L.iso (F.obj a).1 y).hom ≫ (BalancedPair.extend B).map
        (BalancedPair.centeringHom η η' a y) ≫ (R.iso (.mop (H.obj a).1) y).inv := by
  rw [centeringIso, RestrictsUniquely.liftIso_hom_app, ← centeringApp_hom]
  rfl

theorem centeringIso_naturality_left {a a' : Z} (f : a ⟶ a') :
    L.actMap h.restrictsUniquely (F.map f).f ≫ (centeringIso h L R η η' a').hom =
      (centeringIso h L R η η' a).hom ≫ R.actMap h.restrictsUniquely (H.map f).f.mop :=
  h.restrictsUniquely.ext (L.mem _) (R.mem _) fun y ↦ by
    simp only [NatTrans.comp_app, centeringIso_hom_app, ActionExtension.actMap_app]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    refine congrArg (_ ≫ ·) ?_
    refine ((Functor.map_comp_assoc _ _ _ _).symm.trans ?_).trans (Functor.map_comp_assoc _ _ _ _)
    exact congrArg (fun t ↦ (BalancedPair.extend B).map t ≫ _)
      (BalancedPair.centeringHom_naturality_left η η' f y)

theorem commIso_outerComm_inv_app (c : A) (e : Eᴹᵒᵖ) (y : BalancedPair k C M N) :
    (L.commIso h.restrictsUniquely R outerComm outerComm_naturality c e).inv.app
        ((BalancedPair.extend B).obj y) =
      (L.functor c).map (R.iso e y).hom ≫ (L.iso c (e ⊙ₗ y)).hom ≫
        (R.iso e (c ⊙ₗ y)).inv ≫ (R.functor e).map (L.iso c y).inv := by
  rw [ActionExtension.commIso, RestrictsUniquely.liftIso_inv_app]
  simp [outerComm]

theorem centeringIso_left_action (a : Z) (c : A) :
    Functor.whiskerLeft (L.functor c) (centeringIso h L R η η' a).hom =
      (L.actAssoc h.restrictsUniquely (F.obj a).1 c).inv ≫
        L.actMap h.restrictsUniquely ((F.obj a).2.β c).hom ≫
          (L.actAssoc h.restrictsUniquely c (F.obj a).1).hom ≫
            Functor.whiskerRight (centeringIso h L R η η' a).hom (L.functor c) ≫
              (L.commIso h.restrictsUniquely R outerComm outerComm_naturality c
                (.mop (H.obj a).1)).inv :=
  h.restrictsUniquely.ext (h.restrictsUniquely.comp_mem (L.mem c) (L.mem _))
    (h.restrictsUniquely.comp_mem (L.mem c) (R.mem _)) fun y ↦ by
    have hκ : (BalancedPair.extend B).map (BalancedPair.centeringHom η η' a (c ⊙ₗ y)) =
        (BalancedPair.extend B).map (αₗ (F.obj a).1 c y).inv ≫
          (BalancedPair.extend B).map (((F.obj a).2.β c).hom ⊵ₗ y) ≫
            (BalancedPair.extend B).map (αₗ c (F.obj a).1 y).hom ≫
              (BalancedPair.extend B).map (c ⊴ₗ BalancedPair.centeringHom η η' a y) := by
      simp only [← Functor.map_comp, ← Category.assoc]
      refine congrArg (BalancedPair.extend B).map
        ((BalancedPair.centeringHom_left_action η η' a c y).trans (congrArg (· ≫ _) ?_))
      refine Eq.trans ?_ (congrArg (· ≫ _) (BalancedPair.pair_comp_pair _ _ _ _)).symm
      refine Eq.trans ?_ (BalancedPair.pair_comp_pair _ _ _ _).symm
      simp
    have hn := (centeringIso h L R η η' a).hom.naturality (L.iso c y).hom
    rw [centeringIso_hom_app] at hn
    rw [Functor.whiskerLeft_app, ← cancel_mono ((R.functor (.mop (H.obj a).1)).map (L.iso c y).hom)]
    refine hn.symm.trans ?_
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, centeringIso_hom_app,
      ActionExtension.actMap_app, ActionExtension.actAssoc_hom_app,
      ActionExtension.actAssoc_inv_app, hκ]
    erw [commIso_outerComm_inv_app h]
    simp only [Category.assoc, Functor.map_comp, Iso.inv_hom_id_assoc]
    erw [Iso.map_inv_hom_id_assoc, L.inv_naturality_assoc, Iso.map_inv_hom_id_assoc,
      Iso.inv_hom_id_assoc, Iso.map_inv_hom_id, Category.comp_id]

theorem centeringIso_right_action (a : Z) (d : E) :
    Functor.whiskerLeft (R.functor (.mop d)) (centeringIso h L R η η' a).hom =
      (L.commIso h.restrictsUniquely R outerComm outerComm_naturality (F.obj a).1 (.mop d)).inv ≫
        Functor.whiskerRight (centeringIso h L R η η' a).hom (R.functor (.mop d)) ≫
          (R.actAssoc h.restrictsUniquely (.mop d) (.mop (H.obj a).1)).inv ≫
            R.actMap h.restrictsUniquely ((H.obj a).2.β d).hom.mop ≫
              (R.actAssoc h.restrictsUniquely (.mop (H.obj a).1) (.mop d)).hom :=
  h.restrictsUniquely.ext (h.restrictsUniquely.comp_mem (R.mem _) (L.mem _))
    (h.restrictsUniquely.comp_mem (R.mem _) (R.mem _)) fun y ↦ by
    have hκ : (BalancedPair.extend B).map (BalancedPair.centeringHom η η' a
          (MonoidalOpposite.mop d ⊙ₗ y)) =
        (BalancedPair.extend B).map (MonoidalOpposite.mop d ⊴ₗ
            BalancedPair.centeringHom η η' a y) ≫
          (BalancedPair.extend B).map
              (αₗ (MonoidalOpposite.mop d) (MonoidalOpposite.mop (H.obj a).1) y).inv ≫
            (BalancedPair.extend B).map (((H.obj a).2.β d).hom.mop ⊵ₗ y) ≫
              (BalancedPair.extend B).map
                (αₗ (MonoidalOpposite.mop (H.obj a).1) (MonoidalOpposite.mop d) y).hom := by
      simp only [← Functor.map_comp]
      refine congrArg (BalancedPair.extend B).map
        ((BalancedPair.centeringHom_right_action η η' a y d).trans (congrArg (_ ≫ ·) ?_))
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (BalancedPair.pair_comp_pair _ _ _ _)).symm
      refine Eq.trans ?_ (BalancedPair.pair_comp_pair _ _ _ _).symm
      exact congrArg₂ BalancedPair.pair
        ((Category.id_comp _).trans (Category.id_comp (𝟙 y.fst))).symm rfl
    have hn := (centeringIso h L R η η' a).hom.naturality (R.iso (.mop d) y).hom
    rw [centeringIso_hom_app] at hn
    rw [Functor.whiskerLeft_app,
      ← cancel_mono ((R.functor (.mop (H.obj a).1)).map (R.iso (.mop d) y).hom)]
    refine hn.symm.trans ?_
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, centeringIso_hom_app,
      ActionExtension.actMap_app, ActionExtension.actAssoc_hom_app,
      ActionExtension.actAssoc_inv_app]
    erw [commIso_outerComm_inv_app h, hκ]
    simp only [Category.assoc, Functor.map_comp, Iso.inv_hom_id_assoc]
    erw [Iso.map_inv_hom_id_assoc, R.inv_naturality_assoc, Iso.map_inv_hom_id_assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, Iso.map_inv_hom_id, Category.comp_id]

theorem centeringIso_tensor_of_hom {a b ab : Z} (δA : (F.obj ab).1 ⟶ (F.obj a).1 ⊗ (F.obj b).1)
    (μE : (H.obj a).1 ⊗ (H.obj b).1 ⟶ (H.obj ab).1)
    (e : ∀ y : BalancedPair k C M N, BalancedPair.centeringHom η η' ab y =
      (δA ⊵ₗ y ≫ (αₗ (F.obj a).1 (F.obj b).1 y).hom) ≫
        (F.obj a).1 ⊴ₗ BalancedPair.centeringHom η η' b y ≫
          MonoidalOpposite.mop (H.obj b).1 ⊴ₗ BalancedPair.centeringHom η η' a y ≫
            (αₗ (MonoidalOpposite.mop (H.obj b).1) (MonoidalOpposite.mop (H.obj a).1) y).inv ≫
              μE.mop ⊵ₗ y) :
    (centeringIso h L R η η' ab).hom =
      L.actMap h.restrictsUniquely δA ≫
        (L.actAssoc h.restrictsUniquely (F.obj a).1 (F.obj b).1).hom ≫
          Functor.whiskerRight (centeringIso h L R η η' b).hom (L.functor (F.obj a).1) ≫
            (L.commIso h.restrictsUniquely R outerComm outerComm_naturality (F.obj a).1
              (.mop (H.obj b).1)).inv ≫
              Functor.whiskerRight (centeringIso h L R η η' a).hom
                  (R.functor (.mop (H.obj b).1)) ≫
                (R.actAssoc h.restrictsUniquely (.mop (H.obj b).1) (.mop (H.obj a).1)).inv ≫
                  R.actMap h.restrictsUniquely μE.mop :=
  h.restrictsUniquely.ext (L.mem _) (R.mem _) fun y ↦ by
    have hκ := (congrArg (BalancedPair.extend B).map (e y))
    simp only [Functor.map_comp, Category.assoc] at hκ
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, centeringIso_hom_app,
      ActionExtension.actMap_app, ActionExtension.actAssoc_hom_app,
      ActionExtension.actAssoc_inv_app]
    erw [commIso_outerComm_inv_app h]
    rw [hκ]
    simp only [Category.assoc, Functor.map_comp, Iso.inv_hom_id_assoc]
    erw [Iso.map_inv_hom_id_assoc, L.inv_naturality_assoc, Iso.map_inv_hom_id_assoc,
      Iso.inv_hom_id_assoc, Iso.map_inv_hom_id_assoc, R.inv_naturality_assoc,
      Iso.map_inv_hom_id_assoc, Iso.inv_hom_id_assoc]

theorem centeringIso_tensor (a b : Z) :
    (centeringIso h L R η η' (a ⊗ b)).hom =
      L.actMap h.restrictsUniquely (a' := (F.obj a).1 ⊗ (F.obj b).1)
          (Functor.OplaxMonoidal.δ F a b).f ≫
        (L.actAssoc h.restrictsUniquely (F.obj a).1 (F.obj b).1).hom ≫
          Functor.whiskerRight (centeringIso h L R η η' b).hom (L.functor (F.obj a).1) ≫
            (L.commIso h.restrictsUniquely R outerComm outerComm_naturality (F.obj a).1
              (.mop (H.obj b).1)).inv ≫
              Functor.whiskerRight (centeringIso h L R η η' a).hom
                  (R.functor (.mop (H.obj b).1)) ≫
                (R.actAssoc h.restrictsUniquely (.mop (H.obj b).1) (.mop (H.obj a).1)).inv ≫
                  R.actMap h.restrictsUniquely
                    (a := (MonoidalOpposite.mop (H.obj b).1) ⊗ MonoidalOpposite.mop (H.obj a).1)
                    (Functor.LaxMonoidal.μ H a b).f.mop :=
  centeringIso_tensor_of_hom h L R η η' _ _ fun y ↦ by
    refine (BalancedPair.centeringHom_tensor η η' a b y).trans ?_
    refine congr (congrArg (· ≫ ·) ?_) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
    · refine Eq.trans ?_ (BalancedPair.pair_comp_pair _ _ _ _).symm
      exact congrArg₂ BalancedPair.pair rfl (Category.id_comp (𝟙 y.snd)).symm
    · refine Eq.trans ?_ (BalancedPair.pair_comp_pair _ _ _ _).symm
      exact congrArg₂ BalancedPair.pair (Category.id_comp (𝟙 y.fst)).symm rfl

/-- The centred structure of the product. -/
noncomputable def outerCenteredStructure :
    letI := L.toAction h.restrictsUniquely
    letI := h.outerRightAction R
    letI := h.outerBimodule hMl' hNr' L R
    CenteredStructure k F H P :=
  letI := L.toAction h.restrictsUniquely
  letI := h.outerRightAction R
  letI := h.outerBimodule hMl' hNr' L R
  { iso := fun a p ↦ (centeringIso h L R η η' a).app p
    naturality_left := fun f p ↦ congr_app (centeringIso_naturality_left h L R η η' f) p
    naturality_right := fun a _ _ g ↦ (centeringIso h L R η η' a).hom.naturality g
    iso_left_action := fun a c p ↦ congr_app (centeringIso_left_action h L R η η' a c) p
    iso_right_action := fun a p d ↦ congr_app (centeringIso_right_action h L R η η' a d) p
    iso_tensor := fun a b p ↦ congr_app (centeringIso_tensor h L R η η' a b) p }

/-- The balanced functor of the product carries the two centred structures to the induced one. -/
theorem carriesCentering :
    letI := L.toAction h.restrictsUniquely
    letI := h.outerRightAction R
    letI := h.outerBimodule hMl' hNr' L R
    (h.outerBalanced hMl' hNr' L R).CarriesCentering η η'
      (outerCenteredStructure h hMl' hNr' L R η η') := by
  intro a m n
  change (centeringIso h L R η η' a).hom.app
      ((BalancedPair.extend B).obj (⟨m, n⟩ : BalancedPair k C M N)) ≫ _ = _
  rw [centeringIso_hom_app, ← centeringApp_hom]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))

end BalancedFunctor.IsBalancedDeligneKellyProduct

end Canon
