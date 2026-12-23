import Canon.Other.Proofs.HigherCategory.BraidedMorita.Centered
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPair.Actions

/-!
# Centred structures and balanced pairs

Two centred structures on composable bimodule categories, for a common category acting centrally
on the three tensor categories, compare the two outer actions on balanced pairs, naturally and
compatibly with half-braidings and tensor products.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon.BalancedPair

universe w v v₀ u₀ u₁ u₂ u₃ u₄ u₅

variable {k : Type w} [CommRing k]
  {Z : Type u₀} [Category.{v₀} Z] [MonoidalCategory Z]
  {A : Type u₄} [Category.{v} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {E : Type u₅} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction C M] [BimoduleCategory k A C M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction E N] [BimoduleCategory k C E N]
  {F : Z ⥤ DrinfeldCenter A} [F.Monoidal] {G : Z ⥤ DrinfeldCenter C} [G.Monoidal]
  {H : Z ⥤ DrinfeldCenter E} [H.Monoidal]
  (η : CenteredStructure k F G M) (η' : CenteredStructure k G H N)

/-- The comparison of the two outer actions on a pair: the class of the two centred structures. -/
noncomputable def centeringHom (a : Z) (y : BalancedPair k C M N) :
    actFst (F.obj a).1 y ⟶ actSnd y (H.obj a).1 :=
  homMk (x := actFst (F.obj a).1 y) (y := actSnd y (H.obj a).1) (G.obj a).1
    (η.iso a y.fst).hom (η'.iso a y.snd).hom

variable [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]

/-- The comparison commutes with morphisms of pairs. -/
theorem centeringHom_natural (a : Z) {y z : BalancedPair k C M N} (p : y ⟶ z) :
    actFstMap (F.obj a).1 p ≫ centeringHom η η' a z =
      centeringHom η η' a y ≫ actSndMap (H.obj a).1 p := by
  induction p using induction with
  | zero => simp
  | add p p' h h' => simp [Preadditive.comp_add, Preadditive.add_comp, h, h']
  | mk c f g r =>
    simp only [map_smul, Linear.comp_smul, Linear.smul_comp, actFstMap_homMk, actSndMap_homMk,
      centeringHom]
    congr 1
    rw [homMk_comp_homMk (x := actFst (F.obj a).1 y) (y := actFst (F.obj a).1 z)
        (z := actSnd z (H.obj a).1),
      homMk_comp_homMk (x := actFst (F.obj a).1 y) (y := actSnd y (H.obj a).1)
        (z := actSnd z (H.obj a).1)]
    let β := (G.obj a).2.β c
    have hf : (η.iso a y.fst).hom ≫ f ⊵ᵣ (G.obj a).1 ≫ (αᵣ z.fst c (G.obj a).1).inv =
        (((F.obj a).1 ⊴ₗ f ≫ (BimoduleCategory.middle k (F.obj a).1 z.fst c).inv) ≫
          (η.iso a z.fst).hom ⊵ᵣ c ≫ (αᵣ z.fst (G.obj a).1 c).inv) ≫ z.fst ⊴ᵣ β.hom := by
      rw [← reassoc_of% (η.naturality_right a f), η.iso_right_action]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have hg : β.hom ⊵ₗ y.snd ≫ (αₗ c (G.obj a).1 y.snd).hom ≫ c ⊴ₗ (η'.iso a y.snd).hom ≫
          (BimoduleCategory.middle k c y.snd (H.obj a).1).inv ≫ g ⊵ᵣ (H.obj a).1 =
        (αₗ (G.obj a).1 c y.snd).hom ≫ (G.obj a).1 ⊴ₗ g ≫ (η'.iso a z.snd).hom := by
      rw [η'.naturality_right a g, η'.iso_left_action]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rfl
    rw [hf, homMk_natural, hg]

/-- The comparison is natural in the object of the acting category. -/
theorem centeringHom_naturality_left {a a' : Z} (f : a ⟶ a') (y : BalancedPair k C M N) :
    pair (x := actFst (F.obj a).1 y) (y := actFst (F.obj a').1 y) ((F.map f).f ⊵ₗ y.fst)
        (𝟙 y.snd) ≫ centeringHom η η' a' y =
      centeringHom η η' a y ≫ pair (x := actSnd y (H.obj a).1) (y := actSnd y (H.obj a').1)
        (𝟙 y.fst) (y.snd ⊴ᵣ (H.map f).f) := by
  rw [centeringHom, centeringHom, pair_comp_homMk (x := actFst (F.obj a).1 y)
      (y := actFst (F.obj a').1 y) (z := actSnd y (H.obj a').1),
    homMk_comp_pair (x := actFst (F.obj a).1 y) (y := actSnd y (H.obj a).1)
      (z := actSnd y (H.obj a').1)]
  rw [η.naturality_left, MonoidalRightAction.id_actionHomLeft, Category.comp_id,
    MonoidalLeftAction.actionHomRight_id, Category.id_comp, homMk_natural, η'.naturality_left]

/-- The comparison is compatible with the half-braiding in `A`. -/
theorem centeringHom_left_action (a : Z) (c : A) (y : BalancedPair k C M N) :
    centeringHom η η' a (actFst c y) =
      pair (x := actFst (F.obj a).1 (actFst c y)) (y := actFst c (actFst (F.obj a).1 y))
          ((αₗ (F.obj a).1 c y.fst).inv ≫ ((F.obj a).2.β c).hom ⊵ₗ y.fst ≫
            (αₗ c (F.obj a).1 y.fst).hom) (𝟙 y.snd) ≫
        actFstMap c (centeringHom η η' a y) := by
  rw [centeringHom, centeringHom, actFstMap_homMk,
    pair_comp_homMk (x := actFst (F.obj a).1 (actFst c y))
      (y := actFst c (actFst (F.obj a).1 y)) (z := actFst c (actSnd y (H.obj a).1))]
  simp only [η.iso_left_action, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
    Category.assoc]

/-- The comparison is compatible with the half-braiding in `E`. -/
theorem centeringHom_right_action (a : Z) (y : BalancedPair k C M N) (d : E) :
    centeringHom η η' a (actSnd y d) =
      actSndMap d (centeringHom η η' a y) ≫
        pair (x := actSnd (actSnd y (H.obj a).1) d) (y := actSnd (actSnd y d) (H.obj a).1)
          (𝟙 y.fst) ((αᵣ y.snd (H.obj a).1 d).inv ≫ y.snd ⊴ᵣ ((H.obj a).2.β d).hom ≫
            (αᵣ y.snd d (H.obj a).1).hom) := by
  rw [centeringHom, centeringHom, actSndMap_homMk,
    homMk_comp_pair (x := actSnd (actFst (F.obj a).1 y) d)
      (y := actSnd (actSnd y (H.obj a).1) d) (z := actSnd (actSnd y d) (H.obj a).1)]
  simp only [η'.iso_right_action, MonoidalRightAction.id_actionHomLeft, Category.comp_id,
    Category.assoc]

/-- The comparison at a tensor product. -/
theorem centeringHom_tensor (a b : Z) (y : BalancedPair k C M N) :
    centeringHom η η' (a ⊗ b) y =
      pair (x := actFst (F.obj (a ⊗ b)).1 y) (y := actFst (F.obj a).1 (actFst (F.obj b).1 y))
          ((Functor.OplaxMonoidal.δ F a b).f ⊵ₗ y.fst ≫
            (αₗ (F.obj a).1 (F.obj b).1 y.fst).hom) (𝟙 y.snd) ≫
        actFstMap (F.obj a).1 (centeringHom η η' b y) ≫
          actSndMap (H.obj b).1 (centeringHom η η' a y) ≫
            pair (x := actSnd (actSnd y (H.obj a).1) (H.obj b).1) (y := actSnd y (H.obj (a ⊗ b)).1)
              (𝟙 y.fst) ((αᵣ y.snd (H.obj a).1 (H.obj b).1).inv ≫
                y.snd ⊴ᵣ (Functor.LaxMonoidal.μ H a b).f) := by
  simp only [centeringHom, actFstMap_homMk, actSndMap_homMk]
  rw [homMk_comp_pair (x := actSnd (actFst (F.obj a).1 y) (H.obj b).1)
      (y := actSnd (actSnd y (H.obj a).1) (H.obj b).1) (z := actSnd y (H.obj (a ⊗ b)).1),
    homMk_comp_homMk (x := actFst (F.obj a).1 (actFst (F.obj b).1 y))
      (y := actSnd (actFst (F.obj a).1 y) (H.obj b).1) (z := actSnd y (H.obj (a ⊗ b)).1),
    pair_comp_homMk (x := actFst (F.obj (a ⊗ b)).1 y)
      (y := actFst (F.obj a).1 (actFst (F.obj b).1 y)) (z := actSnd y (H.obj (a ⊗ b)).1)]
  simp only [MonoidalRightAction.id_actionHomLeft, MonoidalLeftAction.actionHomRight_id,
    Category.comp_id, Category.id_comp]
  have hμδ : (Functor.LaxMonoidal.μ G a b).f ≫ (Functor.OplaxMonoidal.δ G a b).f = 𝟙 _ :=
    congrArg Center.Hom.f (Functor.Monoidal.μ_δ G a b)
  have hf : (η.iso (a ⊗ b) y.fst).hom =
      (((Functor.OplaxMonoidal.δ F a b).f ⊵ₗ y.fst ≫
          (αₗ (F.obj a).1 (F.obj b).1 y.fst).hom) ≫
        ((F.obj a).1 ⊴ₗ (η.iso b y.fst).hom ≫
          (BimoduleCategory.middle k (F.obj a).1 y.fst (G.obj b).1).inv) ≫
          (η.iso a y.fst).hom ⊵ᵣ (G.obj b).1 ≫
            (αᵣ y.fst (G.obj a).1 (G.obj b).1).inv) ≫
        y.fst ⊴ᵣ (Functor.LaxMonoidal.μ G a b).f := by
    simp only [η.iso_tensor, Category.assoc]
    exact (Category.assoc _ _ _).symm
  rw [hf]
  refine (homMk_natural (x := actFst (F.obj (a ⊗ b)).1 y) (y := actSnd y (H.obj (a ⊗ b)).1)
    (Functor.LaxMonoidal.μ G a b).f _ _).trans (congrArg (homMk _ _) ?_)
  rw [η'.iso_tensor]
  erw [← MonoidalLeftAction.comp_actionHomLeft_assoc]
  rw [hμδ]
  erw [MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
  simp only [Category.assoc]
  rfl

end Canon.BalancedPair
