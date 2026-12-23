import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts

/-!
# Squares of products of prestacks

The product of a map of prestacks in groupoids with a third prestack is a base change of the map,
and products of pullback squares of points are pullback squares of points.

## Main definitions and results

* `SatakeTheory.MainEquivalence.timesMap`: the product of a map with a prestack.
* `SatakeTheory.MainEquivalence.leftFibrations_prodSnd`: projections are left fibrations.
* `SatakeTheory.MainEquivalence.isPullback_timesMap`: it is a base change.
* `SatakeTheory.MainEquivalence.isPullback_timesMap_square`: products of squares.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {A B C D : ClassicalPrestack k}

/-- The first factor of a point of a product. -/
@[reducible] def prodFst (A Z : ClassicalPrestack k) :
    (A.prod Z).toBasedCategory ⥤ᵇ A.toBasedCategory :=
  fiberProductFst A.toFinal Z.toFinal

/-- The second factor of a point of a product. -/
@[reducible] def prodSnd (A Z : ClassicalPrestack k) :
    (A.prod Z).toBasedCategory ⥤ᵇ Z.toBasedCategory :=
  fiberProductSnd A.toFinal Z.toFinal

/-- The projection of a product to a factor is a left fibration. -/
theorem leftFibrations_prodSnd (A Z : ClassicalPrestack k) :
    SSet.leftFibrations (pointsMap (prodSnd A Z)) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (LanglandsTheory.isPullback_pointsMap_prod A Z) A.leftFibrations_pointsProjection

/-- Products of a prestack with a map are base changes of the map. -/
theorem isPullback_prodSnd (A : ClassicalPrestack k) {Y Z : ClassicalPrestack k}
    (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    IsPullback (pointsMap (prodLift (prodFst A Y) ((prodSnd A Y).comp F)))
      (pointsMap (prodSnd A Y)) (pointsMap (prodSnd A Z)) (pointsMap F) := by
  have s : IsPullback (pointsMap (prodLift (prodFst A Y) ((prodSnd A Y).comp F)) ≫
      pointsMap (prodFst A Z)) (pointsMap (prodSnd A Y)) A.pointsProjection
      (pointsMap F ≫ Z.pointsProjection) := by
    rw [pointsMap_pointsProjection]
    exact LanglandsTheory.isPullback_pointsMap_prod A Y
  exact s.of_right rfl (LanglandsTheory.isPullback_pointsMap_prod A Z)

/-- The product of a map of prestacks with a prestack. -/
@[reducible] def timesMap (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) (Z : ClassicalPrestack k) :
    (A.prod Z).toBasedCategory ⥤ᵇ (B.prod Z).toBasedCategory :=
  prodLift ((prodFst A Z).comp F) (prodSnd A Z)

/-- Products of composites with a prestack. -/
theorem deRhamMap_timesMap_comp (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (G : B.toBasedCategory ⥤ᵇ C.toBasedCategory) (Z : ClassicalPrestack k) :
    deRhamMap (timesMap F Z) ≫ deRhamMap (timesMap G Z) = deRhamMap (timesMap (F.comp G) Z) :=
  LanglandsTheory.deRhamMap_comp_eq _ _

/-- **Products of a map with a prestack** are base changes of the map. -/
theorem isPullback_timesMap (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (Z : ClassicalPrestack k) : IsPullback (pointsMap (prodFst A Z)) (pointsMap (timesMap F Z))
      (pointsMap F) (pointsMap (prodFst B Z)) := by
  have s : IsPullback (pointsMap (timesMap F Z) ≫ pointsMap (prodSnd B Z)) (pointsMap (prodFst A Z))
      Z.pointsProjection (pointsMap F ≫ B.pointsProjection) := by
    rw [pointsMap_pointsProjection]
    exact (LanglandsTheory.isPullback_pointsMap_prod A Z).flip
  exact (s.of_right rfl (LanglandsTheory.isPullback_pointsMap_prod B Z).flip).flip

/-- The product of a map with a prestack lies over the prestack. -/
theorem deRhamMap_timesMap_snd (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (Z : ClassicalPrestack k) :
    deRhamMap (timesMap F Z) ≫ deRhamMap (prodSnd B Z) = deRhamMap (prodSnd A Z) :=
  LanglandsTheory.deRhamMap_comp_eq _ _

/-- The product of a map with a prestack lies over the map. -/
theorem deRhamMap_timesMap (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) (Z : ClassicalPrestack k) :
    deRhamMap (timesMap F Z) ≫ deRhamMap (prodFst B Z) =
      deRhamMap (prodFst A Z) ≫ deRhamMap F :=
  (LanglandsTheory.deRhamMap_comp_eq _ _).trans (LanglandsTheory.deRhamMap_comp_eq _ _).symm

/-- Products of left fibrations with a prestack are left fibrations. -/
theorem leftFibrations_timesMap {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
    (hF : SSet.leftFibrations (pointsMap F)) (Z : ClassicalPrestack k) :
    SSet.leftFibrations (pointsMap (timesMap F Z)) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_timesMap F Z) hF

/-- **Products of pullback squares with a prestack.** -/
theorem isPullback_timesMap_square {p : D.toBasedCategory ⥤ᵇ A.toBasedCategory}
    {q : D.toBasedCategory ⥤ᵇ B.toBasedCategory} {f : A.toBasedCategory ⥤ᵇ C.toBasedCategory}
    {g : B.toBasedCategory ⥤ᵇ C.toBasedCategory}
    (h : IsPullback (pointsMap p) (pointsMap q) (pointsMap f) (pointsMap g))
    (Z : ClassicalPrestack k) : IsPullback (pointsMap (timesMap p Z)) (pointsMap (timesMap q Z))
      (pointsMap (timesMap f Z)) (pointsMap (timesMap g Z)) := by
  have s : IsPullback (pointsMap (timesMap p Z) ≫ pointsMap (prodFst A Z))
      (pointsMap (timesMap q Z)) (pointsMap f)
      (pointsMap (timesMap g Z) ≫ pointsMap (prodFst C Z)) :=
    (isPullback_timesMap q Z).paste_horiz h
  exact s.of_right ((LanglandsTheory.isPullback_pointsMap_prod C Z).hom_ext
    (congrArg (pointsMap (prodFst D Z) ≫ ·) h.w) rfl) (isPullback_timesMap f Z)

end SatakeTheory.MainEquivalence

end
