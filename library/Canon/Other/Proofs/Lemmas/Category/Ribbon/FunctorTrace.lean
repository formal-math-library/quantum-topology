import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Lemmas.Category.Ribbon.FunctorDim
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Ribbon functors preserve traces

The trace in a ribbon category is the loop of twist, braiding and evaluation of any dual, so a
ribbon functor carries it to the trace of the image, and a linear one keeps its scalar.

## Main results

* `Canon.IsRibbonFunctor.map_catTrace`
* `Canon.IsRibbonFunctor.endScalar_catTrace_map`
-/

open CategoryTheory MonoidalCategory ExactPairing Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [RibbonCategory D]

open RibbonCategory (twist)

/-- The trace may be computed with any dual. -/
theorem catTrace_eq_loop {X : C} (f : X ⟶ X) (X' : C) [p : ExactPairing X X'] :
    catTrace f = η_ X X' ≫ (f ≫ (twist X).hom) ▷ X' ≫ (β_ X X').hom ≫ ε_ X X' := by
  rw [RibbonCategory.catTrace_eq f, ← coevaluation_comp_rightDualIso_hom HasRightDual.exact p,
    ← rightDualIso_hom_whiskerRight_comp_evaluation HasRightDual.exact p, Category.assoc,
    whisker_exchange_assoc, BraidedCategory.braiding_naturality_right_assoc]

variable {F : C ⥤ D} [F.Monoidal]

/-- A ribbon functor carries traces to traces. -/
theorem IsRibbonFunctor.map_catTrace (h : IsRibbonFunctor F) {X : C} (f : X ⟶ X) :
    ε F ≫ F.map (catTrace f) ≫ η F = catTrace (F.map f) := by
  let := mapExactPairing F X (Xᘁ : C)
  rw [catTrace_eq_loop f (Xᘁ : C), catTrace_eq_loop (F.map f) (F.obj (Xᘁ : C))]
  show _ = (ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ) ≫
    (F.map f ≫ (twist (F.obj X)).hom) ▷ F.obj Xᘁ ≫
    (β_ (F.obj X) (F.obj Xᘁ)).hom ≫ μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F
  rw [← h.map_twist, reassoc_of% (h.map_braiding X Xᘁ).symm]
  simp only [Category.assoc, Functor.map_comp, Functor.Monoidal.map_whiskerRight]

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [F.Linear k] [HasScalarEnd_o k (𝟙_ C)] [HasScalarEnd_o k (𝟙_ D)]

/-- A linear ribbon functor keeps the scalars of traces. -/
theorem IsRibbonFunctor.endScalar_catTrace_map (h : IsRibbonFunctor F) {X : C} (f : X ⟶ X) :
    endScalar k (X := 𝟙_ D) (catTrace (F.map f)) = endScalar k (X := 𝟙_ C) (catTrace f) := by
  rw [endScalar_eq_iff, ← h.map_catTrace f]
  conv_lhs => rw [← endScalar_smul_id (k := k) (catTrace f)]
  rw [F.map_smul, F.map_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    Functor.Monoidal.ε_η]

end Canon
