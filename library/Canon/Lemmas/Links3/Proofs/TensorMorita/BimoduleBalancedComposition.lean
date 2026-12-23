/-
Composites of balanced functors of bimodule categories with bimodule functors.
-/
import Canon.Lemmas.Links3.Proofs.TensorMorita.BimoduleBalancedFunctor
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPullback
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.PostcompBimoduleBalanced
import Canon.Published3.TensorCat.BimoduleBalancedComposition

/-!
# Composites of balanced functors of bimodule categories

The bijection between the balanced functors of bimodule categories in the proofs on the Morita
theory of tensor categories and the official ones keeps the composites with bimodule functors, on
the target and in the two variables.
-/

universe w v u

namespace Published3.Links.BimoduleBalancedComposition

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M M' : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BM : Canon.BimoduleCategory k C D M]
  [Category.{v} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [BM' : Canon.BimoduleCategory k C D M']
  {N N' : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction E N] [BN : Canon.BimoduleCategory k D E N]
  [Category.{v} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction D N'] [MonoidalRightAction E N'] [BN' : Canon.BimoduleCategory k D E N']
  {P Q : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction E P] [BP : Canon.BimoduleCategory k C E P]
  [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction C Q] [MonoidalRightAction E Q] [BQ : Canon.BimoduleCategory k C E Q]

/-- The bimodule functors of the proofs are the official ones, with the same functors and
isomorphisms for the actions. -/
noncomputable def functorEquiv : Canon.BimoduleFunctor k C D M M' ≃
    letI := (bimoduleCategoryEquiv BM).1
    letI := (bimoduleCategoryEquiv BM').1
    TensorCat.BimoduleFunctor k C D M M' :=
  letI := (bimoduleCategoryEquiv BM).1
  letI := (bimoduleCategoryEquiv BM').1
  { toFun F :=
      { toFunctor := F.toFunctor
        leftLinear := F.leftLinear
        rightLinear := F.rightLinear
        isRightExactLinear := TensorCat.isRightExactLinear_iff_other.2 F.rightExactLinear
        middle := fun c m d => by
          have h : μₗ F.toFunctor c m ⊵ᵣ d ≫ μᵣ F.toFunctor (c ⊙ₗ m) d ≫
              F.toFunctor.map (TensorCat.BimoduleCategory.middleAssocIso c m d).hom =
            (TensorCat.BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) d).hom ≫
              c ⊴ₗ μᵣ F.toFunctor m d ≫ μₗ F.toFunctor c (m ⊙ᵣ d) := F.μ_middle c m d
          calc _ = (δᵣ F.toFunctor (c ⊙ₗ m) d ≫ δₗ F.toFunctor c m ⊵ᵣ d) ≫
                (μₗ F.toFunctor c m ⊵ᵣ d ≫ μᵣ F.toFunctor (c ⊙ₗ m) d ≫
                  F.toFunctor.map (TensorCat.BimoduleCategory.middleAssocIso c m d).hom) ≫
                δₗ F.toFunctor c (m ⊙ᵣ d) ≫ c ⊴ₗ δᵣ F.toFunctor m d := by
                simp only [Category.assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
                  Functor.LeftLinear.δₗ_comp_μₗ, MonoidalRightAction.id_actionHomLeft,
                  Category.id_comp, Functor.RightLinear.δᵣ_comp_μᵣ_assoc]
            _ = _ := by
                rw [h]
                simp only [Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ_assoc,
                  ← MonoidalLeftAction.actionHomRight_comp, Functor.RightLinear.μᵣ_comp_δᵣ,
                  MonoidalLeftAction.actionHomRight_id, Category.comp_id] }
    invFun F :=
      { toFunctor := F.toFunctor
        rightExactLinear := TensorCat.isRightExactLinear_iff_other.1 F.isRightExactLinear
        leftLinear := F.leftLinear
        rightLinear := F.rightLinear
        μ_middle := fun c m d => by
          change μₗ F.toFunctor c m ⊵ᵣ d ≫ μᵣ F.toFunctor (c ⊙ₗ m) d ≫
              F.toFunctor.map (TensorCat.BimoduleCategory.middleAssocIso c m d).hom =
            (TensorCat.BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) d).hom ≫
              c ⊴ₗ μᵣ F.toFunctor m d ≫ μₗ F.toFunctor c (m ⊙ᵣ d)
          calc _ = (μₗ F.toFunctor c m ⊵ᵣ d ≫ μᵣ F.toFunctor (c ⊙ₗ m) d) ≫
                (F.toFunctor.map (TensorCat.BimoduleCategory.middleAssocIso c m d).hom ≫
                  δₗ F.toFunctor c (m ⊙ᵣ d) ≫ (c ⊴ₗ δᵣ F.toFunctor m d)) ≫
                c ⊴ₗ μᵣ F.toFunctor m d ≫ μₗ F.toFunctor c (m ⊙ᵣ d) := by
                simp only [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc,
                  Functor.RightLinear.δᵣ_comp_μᵣ, MonoidalLeftAction.actionHomRight_id,
                  Category.id_comp, Functor.LeftLinear.δₗ_comp_μₗ, Category.comp_id]
            _ = _ := by
                rw [F.middle]
                simp only [Category.assoc, Functor.RightLinear.μᵣ_comp_δᵣ_assoc,
                  ← MonoidalRightAction.comp_actionHomLeft_assoc, Functor.LeftLinear.μₗ_comp_δₗ,
                  MonoidalRightAction.id_actionHomLeft, Category.id_comp] }
    left_inv _ := rfl
    right_inv _ := rfl }

/-- **The pullback** of a balanced functor of bimodule categories along two bimodule functors is the
official one. -/
theorem equiv_pullback (B : Canon.BimoduleBalancedFunctor k C D E M' N' P)
    (F : Canon.BimoduleFunctor k C D M M') (G : Canon.BimoduleFunctor k D E N N') :
    letI := (bimoduleCategoryEquiv BM).1
    letI := (bimoduleCategoryEquiv BM').1
    letI := (bimoduleCategoryEquiv BN).1
    letI := (bimoduleCategoryEquiv BN').1
    letI := (bimoduleCategoryEquiv BP).1
    BimoduleBalanced.equiv (B.pullback F G) =
      BimoduleBalancedFunctor.pullback (BimoduleBalanced.equiv B) (functorEquiv F)
        (functorEquiv G) :=
  rfl

/-- **The composition** of a balanced functor of bimodule categories with a bimodule functor on its
target is the official one. -/
theorem equiv_postcomp (B : Canon.BimoduleBalancedFunctor k C D E M N P)
    (H : Canon.BimoduleFunctor k C E P Q) :
    letI := (bimoduleCategoryEquiv BM).1
    letI := (bimoduleCategoryEquiv BN).1
    letI := (bimoduleCategoryEquiv BP).1
    letI := (bimoduleCategoryEquiv BQ).1
    BimoduleBalanced.equiv (B.postcomp H) =
      BimoduleBalancedFunctor.postcomp (BimoduleBalanced.equiv B) (functorEquiv H) :=
  rfl

end Published3.Links.BimoduleBalancedComposition
