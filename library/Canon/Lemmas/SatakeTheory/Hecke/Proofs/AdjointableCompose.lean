import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableSquares
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SliceCriterion

/-!
# Pullbacks of universally left adjointable de Rham maps to prestacks of elements

Universal left adjointability is kept by composing with a pointwise equivalence on the left, and
passes from a morphism of prestacks in groupoids to its pullback to a prestack of elements of the
target.

## Main definitions and results

* `SatakeTheory.Hecke.elementsPullback F Φ`
* `SatakeTheory.Hecke.isUniversallyLeftAdjointable_deRhamMap_elementsPullback`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat DerivedGeometry

noncomputable section

namespace SatakeTheory.Hecke

section

variable {k : Type u} [CommRing k] {W V : ClassicalPrestack k}

/-- The pullback of a morphism to a prestack of elements of its target. -/
def elementsPullback (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) (Φ : V.obj ⥤ Type u) :
    (ClassicalPrestack.elementsPrestack W (F.toFunctor ⋙ Φ)).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.elementsPrestack V Φ).toBasedCategory where
  toFunctor := InfinityCat.elementsBaseMap F.toFunctor Φ
  w := by
    change InfinityCat.elementsBaseMap F.toFunctor Φ ⋙ CategoryOfElements.π Φ ⋙ V.p =
      CategoryOfElements.π (F.toFunctor ⋙ Φ) ⋙ W.p
    exact congrArg (CategoryOfElements.π (F.toFunctor ⋙ Φ) ⋙ ·) F.w

variable [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)]

/-- A pointwise equivalence followed by a universally left adjointable map is one. -/
theorem IsUniversallyLeftAdjointable.of_pointwiseEquivalence_comp {X Y Z : Prestack k}
    {a : X ⟶ Y} {f : Y ⟶ Z} (ha : Prestack.IsPointwiseEquivalence a)
    (hf : Prestack.IsUniversallyLeftAdjointable f) :
    Prestack.IsUniversallyLeftAdjointable (a ≫ f) :=
  hf.of_square ha (Prestack.isPointwiseEquivalence_id _) (Category.comp_id _).symm

/-- **The pullback of a universally left adjointable de Rham map** to a prestack of elements. -/
theorem isUniversallyLeftAdjointable_deRhamMap_elementsPullback
    {F : W.toBasedCategory ⥤ᵇ V.toBasedCategory} (Φ : V.obj ⥤ Type u)
    (hF : Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap F)) :
    Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (elementsPullback F Φ)) := by
  let s := ClassicalPrestack.elementsProj V Φ
  let t := ClassicalPrestack.elementsProj W (F.toFunctor ⋙ Φ)
  have hs := ClassicalPrestack.leftFibrations_pointsMap_elementsProj V Φ
  have w : ClassicalPrestack.deRhamMap t ≫ ClassicalPrestack.deRhamMap F =
      ClassicalPrestack.deRhamMap (elementsPullback F Φ) ≫ ClassicalPrestack.deRhamMap s :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)
  have hsq : IsPullback (Prestack.Hom.points (ClassicalPrestack.deRhamMap t))
      (Prestack.Hom.points (ClassicalPrestack.deRhamMap (elementsPullback F Φ)))
      (Prestack.Hom.points (ClassicalPrestack.deRhamMap F))
      (Prestack.Hom.points (ClassicalPrestack.deRhamMap s)) :=
    ClassicalPrestack.isPullback_points_deRhamMap
      (InfinityCat.isPullback_nerve_elementsBaseMap F.toFunctor Φ) w
  have hκ := LanglandsSpectral.isPointwiseEquivalence_lift_right
    (ClassicalPrestack.leftFibrations_points_deRhamMap s hs) hsq w
  refine (hF.baseChange (ClassicalPrestack.deRhamMap s)).of_square hκ
    (Prestack.isPointwiseEquivalence_id _) ?_
  rw [Prestack.fibreProduct.lift_snd, Category.comp_id]

end

end SatakeTheory.Hecke
