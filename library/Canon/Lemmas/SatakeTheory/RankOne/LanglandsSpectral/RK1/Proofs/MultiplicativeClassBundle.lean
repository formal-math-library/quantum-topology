import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ProductBundle

/-!
# The bundle of a class on the de Rham prestack of the Picard stack

A class of degree two on `Pic_dR` gives a line bundle on `O × Pic_dR` for a derived point `O`:
its restrictions are the bundles of the pulled-back classes, and it is multiplicative along the
maps where the class is additive.

See more: Laumon, *Transformation de Fourier généralisée*, Section 6.

## Main results

* `LanglandsSpectral.RK1.exists_multiplicativeBundle_of_class`.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite InfinityCat InfinityFoundations
open MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack ClassicalLanglands AlgebraicGeometry
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement.RankOne LanglandsSpectral.RankOne
  SatakeTheory.RankOne.LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  preadditive_hoSheaves

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} {D : DerivedPoint hm O}
  {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
  (d : colourFromPoint hm D.base L ≅ D.baseTriangle.degree)
  (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))

/-- **The multiplicative line bundle of an additive class on `Pic_dR`.** -/
theorem exists_multiplicativeBundle_of_class
    (e : unitSheaf (ClassicalPrestack.deRham (k := k) (picardPrestack X)) ⟶
      (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) (picardPrestack X)))).obj L) :
    ∃ P, IsLineBundle (Prestack.prod O (ClassicalPrestack.deRham (k := k) (picardPrestack X))) P ∧
      (∀ {Y : Prestack k} (g : Y ⟶ (ClassicalPrestack.deRham (k := k) (picardPrestack X))),
        D.IsBundleOfClass d (Prestack.prod.fst O Y) (Prestack.prod.snd O Y)
          (pointClassPullback g e)
          (pullbackClass (Prestack.prod.map (𝟙 O) g) (sheafClass P))) ∧
      ∀ m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
        pointClassPullback (ClassicalPrestack.deRhamMap (k := k) m) e =
          pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareFst X)) e +
            pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareSnd X)) e →
        IsMultiplicativeBundle m P := by
  obtain ⟨c, hc⟩ := D.exists_isBundleOfClass d
    (Prestack.prod.fst O (ClassicalPrestack.deRham (k := k) (picardPrestack X)))
    (Prestack.prod.snd O (ClassicalPrestack.deRham (k := k) (picardPrestack X))) e
  obtain ⟨P, -, rfl, hP, -⟩ := id hc
  refine ⟨P, hP, fun g => hc.pullback_prod g, fun m hadd => ?_⟩
  have hprod := (hc.pullback_prod (ClassicalPrestack.deRhamMap (k := k) (picardSquareFst X))).mul
    (hc.pullback_prod (ClassicalPrestack.deRhamMap (k := k) (picardSquareSnd X)))
  rw [← hadd] at hprod
  have heq := (hc.pullback_prod (ClassicalPrestack.deRhamMap (k := k) m)).unique hprod
  rw [pullbackClass_sheafClass, pullbackClass_sheafClass, pullbackClass_sheafClass] at heq
  exact (isMultiplicativeBundle_iff (isSymmetricMonoidal_qcoh _)).2 (sheafClass_eq_mul_iff.1 heq)

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
