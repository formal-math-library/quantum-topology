import Canon.Other.Proofs.Category.Ribbon.Functor
import Canon.Other.Proofs.Lemmas.Category.Braided.Trace
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing
import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace

/-!
# Ribbon functors preserve dimensions

The dimension in a ribbon category is the loop of twist, braiding and evaluation of any dual, so a
ribbon functor carries it to the dimension of the image.
-/

open CategoryTheory MonoidalCategory ExactPairing Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [RibbonCategory D]

open RibbonCategory (twist)

/-- The dimension may be computed with any dual. -/
theorem catDim_eq_loop (X X' : C) [p : ExactPairing X X'] :
    catDim X = η_ X X' ≫ (twist X).hom ▷ X' ≫ (β_ X X').hom ≫ ε_ X X' := by
  have h1 : η_ X X' = η_ X (Xᘁ : C) ≫
      X ◁ (rightDualIso (HasRightDual.exact : ExactPairing X (Xᘁ : C)) p).hom :=
    (coevaluation_comp_rightDualIso_hom HasRightDual.exact p).symm
  have h2 : (rightDualIso (HasRightDual.exact : ExactPairing X (Xᘁ : C)) p).hom ▷ X ≫ ε_ X X' =
      ε_ X (Xᘁ : C) :=
    rightDualIso_hom_whiskerRight_comp_evaluation HasRightDual.exact p
  rw [h1, Category.assoc, whisker_exchange_assoc, BraidedCategory.braiding_naturality_right_assoc,
    h2]
  show η_ X Xᘁ ≫ pivotalEvaluation X = _
  rw [pivotalEvaluation_eq]

/-- A ribbon functor carries the dimension to the dimension of the image. -/
theorem IsRibbonFunctor.map_catDim {F : C ⥤ D} [F.Monoidal] (h : IsRibbonFunctor F) (X : C) :
    ε F ≫ F.map (catDim X) ≫ η F = catDim (F.obj X) := by
  let := mapExactPairing F X (Xᘁ : C)
  rw [catDim_eq_loop X (Xᘁ : C), catDim_eq_loop (F.obj X) (F.obj (Xᘁ : C))]
  show _ = (ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ) ≫ (twist (F.obj X)).hom ▷ F.obj Xᘁ ≫
    (β_ (F.obj X) (F.obj Xᘁ)).hom ≫ μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F
  rw [← h.map_twist, reassoc_of% (h.map_braiding X Xᘁ).symm]
  simp only [Category.assoc, μ_natural_left_assoc, Functor.Monoidal.δ_μ_assoc, Functor.map_comp]

end Canon
