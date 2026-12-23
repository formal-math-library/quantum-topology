import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ProductClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ProductBaseChange

/-!
# Bundles of classes on the product with a derived point

For classes over the point with values in the shift by two of the unit, bundles of classes on
`O × Y` exist, are unique, pull back along maps of `Y`, multiply, are non-trivial for non-zero
classes and are trivial along a point of `Y`.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `LanglandsSpectral.RankOne.DerivedPoint.nonempty_colourFromPoint_iso_degree`;
* `DerivedPoint.IsBundleOfClass.pullback_prod`, `DerivedPoint.IsBundleOfClass.eq_one_iff_prod`,
  `DerivedPoint.IsBundleOfClass.pullback_point`;
* `DerivedPoint.IsBundleOfClass.eq_zero_of_mul_eq`: a twist of the bundle of a non-zero class is
  not pulled back from the second factor.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations CommDGAlgCat DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  RK1.preadditive_hoSheaves

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} {D : DerivedPoint hm O}
  {Y Y₂ : Prestack k} {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}

variable (D) in
/-- The shift by two of the unit of the point pulls back to the degree. -/
theorem nonempty_colourFromPoint_iso_degree
    (i : letI := RK1.hasShift_hoSheaves (Prestack.point k);
      L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧) :
    Nonempty (colourFromPoint hm D.base L ≅ D.baseTriangle.degree) := by
  obtain ⟨e⟩ := D.nonempty_degree_iso
  let := (chosenColours hm (Prestack.point k)).commShift
  let H := hoToColours hm (Prestack.point k)
  let F := pullbackColourMap hm (toPoint D.base)
  exact ⟨F.mapIso (H.mapIso i ≪≫ (H.commShiftIso (2 : ℤ)).app _ ≪≫
      (shiftFunctor _ (2 : ℤ)).mapIso (colourUnitPoint hm)) ≪≫
    (F.commShiftIso (2 : ℤ)).app _ ≪≫
      (shiftFunctor _ (2 : ℤ)).mapIso (Functor.Monoidal.εIso F).symm ≪≫ e.symm⟩

variable {d : colourFromPoint hm D.base L ≅ D.baseTriangle.degree}
  {e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L} {c : SheafClasses (Prestack.prod O Y)}

/-- **Bundles of classes on products pull back along maps of the second factor.** -/
theorem IsBundleOfClass.pullback_prod
    (h : D.IsBundleOfClass d (Prestack.prod.fst O Y) (Prestack.prod.snd O Y) e c) (g : Y₂ ⟶ Y) :
    D.IsBundleOfClass d (Prestack.prod.fst O Y₂) (Prestack.prod.snd O Y₂)
      (RK1.pointClassPullback g e) (pullbackClass (Prestack.prod.map (𝟙 O) g) c) :=
  h.pullback _ _ g ((Prestack.prod.map_fst _ _).trans (Category.comp_id _))
    (Prestack.prod.map_snd _ _)

/-- **On a product only the zero class has the trivial bundle.** -/
theorem IsBundleOfClass.eq_one_iff_prod
    (h : D.IsBundleOfClass d (Prestack.prod.fst O Y) (Prestack.prod.snd O Y) e c) :
    c = 1 ↔ e = 0 :=
  h.eq_one_iff (D.isEquivalence_points_closedPoint _ _ (isPullback_points_prod O Y))

/-- **Bundles of classes are trivial along points of the second factor.** -/
theorem IsBundleOfClass.pullback_point
    (i : letI := RK1.hasShift_hoSheaves (Prestack.point k);
      L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    (h : D.IsBundleOfClass d (Prestack.prod.fst O Y) (Prestack.prod.snd O Y) e c)
    (g : Prestack.point k ⟶ Y) : pullbackClass (Prestack.prod.map (𝟙 O) g) c = 1 :=
  (h.pullback_prod g).eq_one_iff_prod.2 (eq_zero_of_class_point i _)

/-- **A twist of the bundle of a non-zero class is not pulled back from the second factor.** -/
theorem IsBundleOfClass.eq_zero_of_mul_eq
    (h : D.IsBundleOfClass d (Prestack.prod.fst O Y) (Prestack.prod.snd O Y) e c)
    {u u' : SheafClasses Y} (hu : IsUnit u)
    (he : c * pullbackClass (Prestack.prod.snd O Y) u =
      pullbackClass (Prestack.prod.snd O Y) u') : e = 0 := by
  obtain ⟨x, t, rfl, hx, ht⟩ := id h
  have ht₁ : pullbackClass (D.incl (Prestack.prod.fst O Y)) (sheafClass x) = 1 :=
    (pullbackClass_sheafClass _ _).trans (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨t⟩)
  have he' := congrArg (pullbackClass (D.incl (Prestack.prod.fst O Y))) he
  rw [map_mul, ht₁, one_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass] at he'
  let π := D.incl (Prestack.prod.fst O Y) ≫ Prestack.prod.snd O Y
  have hu' : u = u' := by
    obtain ⟨y, rfl⟩ := exists_sheafClass_eq u
    obtain ⟨y', rfl⟩ := exists_sheafClass_eq u'
    rw [pullbackClass_sheafClass, pullbackClass_sheafClass] at he'
    obtain ⟨i⟩ := sheafClass_eq_iff.1 he'
    have := hm.1.1
    have := SSet.quasicategory_of_innerFibration (moduleFamilyProj k)
    have : (hoPullback π).IsEquivalence := isEquivalence_hoFunctor_map
      (isEquivalence_underlyingPullback_of_isEquivalence π
        (D.isEquivalence_points_closedPoint _ _ (isPullback_points_prod O Y)))
    exact sheafClass_eq_iff.2 ⟨(hoPullback π).preimageIso i⟩
  refine h.eq_one_iff_prod.1 ((hu.map (pullbackClass (Prestack.prod.snd O Y))).mul_right_cancel ?_)
  rw [one_mul, he, hu']

end SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

end
