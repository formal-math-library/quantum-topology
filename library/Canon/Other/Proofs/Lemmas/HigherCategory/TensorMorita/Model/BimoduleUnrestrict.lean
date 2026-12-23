import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleRestriction
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Bimodule functors undoing a restriction along equivalences

If restricting first along `E` and then along `D` is restricting along a monoidal functor
isomorphic to the identity, a functor of bimodule categories out of one restricted along `E` is one
from the original category to the target restricted along `D`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open MonoidalRightActionStruct (actionHomRight actionHomLeft actionObj actionAssocIso)
open Functor.LaxLeftLinear Functor.LaxRightLinear
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon.BimoduleFunctor

universe w v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {A' : Type u₂} [Category.{v₂} A'] [MonoidalCategory A'] [Preadditive A'] [Linear k A']
  {B : Type u₃} [Category.{v₃} B] [MonoidalCategory B] [Preadditive B] [Linear k B]
  {B' : Type u₄} [Category.{v₄} B'] [MonoidalCategory B'] [Preadditive B'] [Linear k B']
  {M : Type u₅} [Category.{v₅} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory k A B M]
  {M' : Type u₆} [Category.{v₆} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction A' M'] [MonoidalRightAction B' M'] [BimoduleCategory k A' B' M']
  (DA : A ⥤ A') [DA.Monoidal] (EA : A' ⥤ A) [EA.Monoidal]
  (εA : DA ⋙ EA ≅ 𝟭 A) [NatTrans.IsMonoidal εA.hom]
  (DB : B ⥤ B') [DB.Monoidal] (EB : B' ⥤ B) [EB.Monoidal]
  (εB : DB ⋙ EB ≅ 𝟭 B) [NatTrans.IsMonoidal εB.hom]
  (hDA : IsRightExactLinear k DA) (hEA : IsRightExactLinear k EA)
  (hDB : IsRightExactLinear k DB) (hEB : IsRightExactLinear k EB)

/-- A functor out of a bimodule category restricted along `E` is one out of the original category
into the target restricted along `D`, when the composite of `D` and `E` is the identity. -/
def unrestrict
    (F : letI := restrictLeftAction EA M
      letI := restrictRightAction EB M
      letI := BimoduleCategory.restrict (M := M) EA EB hEA hEB
      BimoduleFunctor k A' B' M M') :
    letI := restrictLeftAction DA M'
    letI := restrictRightAction DB M'
    letI := BimoduleCategory.restrict (M := M') DA DB hDA hDB
    BimoduleFunctor k A B M M' :=
  letI := restrictLeftAction EA M
  letI := restrictRightAction EB M
  letI := BimoduleCategory.restrict (M := M) EA EB hEA hEB
  letI := restrictLeftAction DA M'
  letI := restrictRightAction DB M'
  letI := BimoduleCategory.restrict (M := M') DA DB hDA hDB
  { toFunctor := F.toFunctor
    rightExactLinear := F.rightExactLinear
    leftLinear := leftLinearOfIso
      (fun a m ↦ Functor.LeftLinear.μₗIso F.toFunctor (DA.obj a) m ≪≫
        F.toFunctor.mapIso ((MonoidalLeftAction.actionRight A m).mapIso (εA.app a)))
      (fun {a a'} f m ↦ by
        change DA.map f ⊵ₗ F.toFunctor.obj m ≫ μₗ F.toFunctor (DA.obj a') m ≫
            F.toFunctor.map (εA.hom.app a' ⊵ₗ m) =
          (μₗ F.toFunctor (DA.obj a) m ≫ F.toFunctor.map (εA.hom.app a ⊵ₗ m)) ≫
            F.toFunctor.map (f ⊵ₗ m)
        rw [μₗ_naturality_left_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
        refine congrArg (fun g ↦ μₗ F.toFunctor (DA.obj a) m ≫ F.toFunctor.map g) ?_
        change EA.map (DA.map f) ⊵ₗ m ≫ εA.hom.app a' ⊵ₗ m = εA.hom.app a ⊵ₗ m ≫ f ⊵ₗ m
        rw [← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft]
        exact congrArg (fun g ↦ g ⊵ₗ m) (εA.hom.naturality f))
      (fun a {m m'} f ↦ by
        change DA.obj a ⊴ₗ F.toFunctor.map f ≫ μₗ F.toFunctor (DA.obj a) m' ≫
            F.toFunctor.map (εA.hom.app a ⊵ₗ m') =
          (μₗ F.toFunctor (DA.obj a) m ≫ F.toFunctor.map (εA.hom.app a ⊵ₗ m)) ≫
            F.toFunctor.map (a ⊴ₗ f)
        rw [μₗ_naturality_right_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (fun g ↦ μₗ F.toFunctor (DA.obj a) m ≫ F.toFunctor.map g)
          (MonoidalLeftAction.action_exchange (εA.hom.app a) f))
      (fun a b m ↦ by
        change (μₗ F.toFunctor (DA.obj (a ⊗ b)) m ≫
              F.toFunctor.map (εA.hom.app (a ⊗ b) ⊵ₗ m)) ≫ F.toFunctor.map (αₗ a b m).hom =
          (δ DA a b ⊵ₗ F.toFunctor.obj m ≫ (αₗ (DA.obj a) (DA.obj b) (F.toFunctor.obj m)).hom) ≫
            DA.obj a ⊴ₗ (μₗ F.toFunctor (DA.obj b) m ≫
              F.toFunctor.map (εA.hom.app b ⊵ₗ m)) ≫
            μₗ F.toFunctor (DA.obj a) (b ⊙ₗ m) ≫ F.toFunctor.map (εA.hom.app a ⊵ₗ (b ⊙ₗ m))
        simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
        erw [μₗ_naturality_right_assoc, ← reassoc_of% (μₗ_associativity F.toFunctor
          (DA.obj a) (DA.obj b) m), μₗ_naturality_left_assoc]
        simp only [← Functor.map_comp]
        refine congrArg (fun g ↦ μₗ F.toFunctor (DA.obj (a ⊗ b)) m ≫ F.toFunctor.map g) ?_
        change εA.hom.app (a ⊗ b) ⊵ₗ m ≫ (αₗ a b m).hom =
          EA.map (δ DA a b) ⊵ₗ m ≫
            (δ EA (DA.obj a) (DA.obj b) ⊵ₗ m ≫ (αₗ (EA.obj (DA.obj a)) (EA.obj (DA.obj b)) m).hom) ≫
              EA.obj (DA.obj a) ⊴ₗ (εA.hom.app b ⊵ₗ m) ≫ εA.hom.app a ⊵ₗ (b ⊙ₗ m)
        have h : εA.hom.app (a ⊗ b) =
            δ (DA ⋙ EA) a b ≫ (εA.hom.app a ⊗ₘ εA.hom.app b) := by
          have := NatTrans.IsMonoidal.tensor (τ := εA.hom) a b
          simp only [Functor.LaxMonoidal.id_μ] at this
          rw [← cancel_epi (μ (DA ⋙ EA) a b), Functor.Monoidal.μ_δ_assoc]
          exact this.trans (Category.comp_id _)
        rw [h]
        simp [MonoidalCategory.tensorHom_def', MonoidalLeftAction.comp_actionHomLeft])
      (fun m ↦ by
        change η DA ⊵ₗ F.toFunctor.obj m ≫ (λₗ (F.toFunctor.obj m)).hom =
          (μₗ F.toFunctor (DA.obj (𝟙_ A)) m ≫ F.toFunctor.map (εA.hom.app (𝟙_ A) ⊵ₗ m)) ≫
            F.toFunctor.map (λₗ m).hom
        rw [μₗ_unitality, μₗ_naturality_left_assoc, Category.assoc]
        simp only [← Functor.map_comp]
        refine congrArg (fun g ↦ μₗ F.toFunctor (DA.obj (𝟙_ A)) m ≫ F.toFunctor.map g) ?_
        change EA.map (η DA) ⊵ₗ m ≫ η EA ⊵ₗ m ≫ (λₗ m).hom =
          εA.hom.app (𝟙_ A) ⊵ₗ m ≫ (λₗ m).hom
        have h : εA.hom.app (𝟙_ A) = η (DA ⋙ EA) := by
          have := NatTrans.IsMonoidal.unit (τ := εA.hom)
          simp only [Functor.LaxMonoidal.id_ε] at this
          rw [← cancel_epi (ε (DA ⋙ EA)), Functor.Monoidal.ε_η]
          exact this
        rw [h]
        simp [MonoidalLeftAction.comp_actionHomLeft])
    rightLinear := rightLinearOfIso
      (fun m b ↦ Functor.RightLinear.μᵣIso F.toFunctor m (DB.obj b) ≪≫
        F.toFunctor.mapIso ((MonoidalRightAction.actionLeft B m).mapIso (εB.app b)))
      (fun m {b b'} f ↦ by
        change F.toFunctor.obj m ⊴ᵣ DB.map f ≫ μᵣ F.toFunctor m (DB.obj b') ≫
            F.toFunctor.map (actionHomRight (C := B) m (εB.hom.app b')) =
          (μᵣ F.toFunctor m (DB.obj b) ≫ F.toFunctor.map (actionHomRight (C :=
            B) m (εB.hom.app b))) ≫
            F.toFunctor.map (actionHomRight (C := B) m f)
        rw [μᵣ_naturality_right_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
        refine congrArg (fun g ↦ μᵣ F.toFunctor m (DB.obj b) ≫ F.toFunctor.map g) ?_
        change m ⊴ᵣ EB.map (DB.map f) ≫ actionHomRight (C := B) m (εB.hom.app b') =
          actionHomRight (C := B) m (εB.hom.app b) ≫ m ⊴ᵣ f
        rw [← MonoidalRightAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp]
        exact congrArg (fun g ↦ m ⊴ᵣ g) (εB.hom.naturality f))
      (fun {m m'} f b ↦ by
        change F.toFunctor.map f ⊵ᵣ DB.obj b ≫ μᵣ F.toFunctor m' (DB.obj b) ≫
            F.toFunctor.map (actionHomRight (C := B) m' (εB.hom.app b)) =
          (μᵣ F.toFunctor m (DB.obj b) ≫ F.toFunctor.map (actionHomRight (C :=
            B) m (εB.hom.app b))) ≫
            F.toFunctor.map (actionHomLeft (C := B) f b)
        rw [μᵣ_naturality_left_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (fun g ↦ μᵣ F.toFunctor m (DB.obj b) ≫ F.toFunctor.map g)
          (MonoidalRightAction.action_exchange f (εB.hom.app b)).symm)
      (fun m a b ↦ by
        change (μᵣ F.toFunctor m (DB.obj (a ⊗ b)) ≫
              F.toFunctor.map (actionHomRight (C := B) m (εB.hom.app (a ⊗ b)))) ≫
                F.toFunctor.map (actionAssocIso (C := B) m a b).hom =
          (F.toFunctor.obj m ⊴ᵣ δ DB a b ≫
              (αᵣ (F.toFunctor.obj m) (DB.obj a) (DB.obj b)).hom) ≫
            (μᵣ F.toFunctor m (DB.obj a) ≫ F.toFunctor.map (actionHomRight (C :=
              B) m (εB.hom.app a))) ⊵ᵣ DB.obj b ≫
            μᵣ F.toFunctor (actionObj (C := B) m a) (DB.obj b) ≫
              F.toFunctor.map (actionHomRight (C := B) (actionObj (C := B) m a) (εB.hom.app b))
        simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
        erw [μᵣ_naturality_left_assoc, ← reassoc_of% (μᵣ_associativity F.toFunctor
          m (DB.obj a) (DB.obj b)), μᵣ_naturality_right_assoc]
        simp only [← Functor.map_comp]
        refine congrArg (fun g ↦ μᵣ F.toFunctor m (DB.obj (a ⊗ b)) ≫ F.toFunctor.map g) ?_
        change actionHomRight (C := B) m (εB.hom.app (a ⊗ b)) ≫ (actionAssocIso (C :=
          B) m a b).hom =
          m ⊴ᵣ EB.map (δ DB a b) ≫
            (m ⊴ᵣ δ EB (DB.obj a) (DB.obj b) ≫ (αᵣ m (EB.obj (DB.obj a)) (EB.obj (DB.obj b))).hom) ≫
              (actionHomRight (C := B) m (εB.hom.app a)) ⊵ᵣ EB.obj (DB.obj b) ≫
                actionHomRight (C := B) (actionObj (C := B) m a) (εB.hom.app b)
        have h : εB.hom.app (a ⊗ b) =
            δ (DB ⋙ EB) a b ≫ (εB.hom.app a ⊗ₘ εB.hom.app b) := by
          have := NatTrans.IsMonoidal.tensor (τ := εB.hom) a b
          simp only [Functor.LaxMonoidal.id_μ] at this
          rw [← cancel_epi (μ (DB ⋙ EB) a b), Functor.Monoidal.μ_δ_assoc]
          exact this.trans (Category.comp_id _)
        rw [h]
        simp [MonoidalCategory.tensorHom_def, MonoidalRightAction.actionHomRight_comp])
      (fun m ↦ by
        change F.toFunctor.obj m ⊴ᵣ η DB ≫ (ρᵣ (F.toFunctor.obj m)).hom =
          (μᵣ F.toFunctor m (DB.obj (𝟙_ B)) ≫ F.toFunctor.map (actionHomRight (C :=
            B) m (εB.hom.app (𝟙_ B)))) ≫
            F.toFunctor.map (ρᵣ m).hom
        rw [μᵣ_unitality, μᵣ_naturality_right_assoc, Category.assoc]
        simp only [← Functor.map_comp]
        refine congrArg (fun g ↦ μᵣ F.toFunctor m (DB.obj (𝟙_ B)) ≫ F.toFunctor.map g) ?_
        change m ⊴ᵣ EB.map (η DB) ≫ m ⊴ᵣ η EB ≫ (ρᵣ m).hom =
          actionHomRight (C := B) m (εB.hom.app (𝟙_ B)) ≫ (ρᵣ m).hom
        have h : εB.hom.app (𝟙_ B) = η (DB ⋙ EB) := by
          have := NatTrans.IsMonoidal.unit (τ := εB.hom)
          simp only [Functor.LaxMonoidal.id_ε] at this
          rw [← cancel_epi (ε (DB ⋙ EB)), Functor.Monoidal.ε_η]
          exact this
        rw [h]
        simp [MonoidalRightAction.actionHomRight_comp])
    μ_middle := fun a m b ↦ by
      change (μₗ F.toFunctor (DA.obj a) m ≫ F.toFunctor.map (εA.hom.app a ⊵ₗ m)) ⊵ᵣ DB.obj b ≫
          (μᵣ F.toFunctor (a ⊙ₗ m) (DB.obj b) ≫ F.toFunctor.map (actionHomRight (C :=
            B) (a ⊙ₗ m) (εB.hom.app b))) ≫
            F.toFunctor.map (BimoduleCategory.middle k a m b).hom =
        (BimoduleCategory.middle k (DA.obj a) (F.toFunctor.obj m) (DB.obj b)).hom ≫
          DA.obj a ⊴ₗ (μᵣ F.toFunctor m (DB.obj b) ≫ F.toFunctor.map (actionHomRight (C :=
            B) m (εB.hom.app b))) ≫
            μₗ F.toFunctor (DA.obj a) (actionObj (C := B) m b) ≫
              F.toFunctor.map (εA.hom.app a ⊵ₗ (actionObj (C := B) m b))
      simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
        Category.assoc]
      erw [μᵣ_naturality_left_assoc, μₗ_naturality_right_assoc,
        ← reassoc_of% (F.μ_middle (DA.obj a) m (DB.obj b))]
      simp only [← Functor.map_comp]
      refine congrArg (fun g ↦ μₗ F.toFunctor (DA.obj a) m ⊵ᵣ DB.obj b ≫
        μᵣ F.toFunctor _ (DB.obj b) ≫ F.toFunctor.map g) ?_
      change (εA.hom.app a ⊵ₗ m) ⊵ᵣ EB.obj (DB.obj b) ≫ actionHomRight (C :=
        B) (a ⊙ₗ m) (εB.hom.app b) ≫
          (BimoduleCategory.middle k a m b).hom =
        (BimoduleCategory.middle k (EA.obj (DA.obj a)) m (EB.obj (DB.obj b))).hom ≫
          EA.obj (DA.obj a) ⊴ₗ (actionHomRight (C := B) m (εB.hom.app b)) ≫
            εA.hom.app a ⊵ₗ (actionObj (C := B) m b)
      erw [BimoduleCategory.middle_naturality_right,
        reassoc_of% BimoduleCategory.middle_naturality_left (k := k) (εA.hom.app a) m
          (EB.obj (DB.obj b))]
      simp [MonoidalLeftAction.action_exchange] }

end Canon.BimoduleFunctor

end
