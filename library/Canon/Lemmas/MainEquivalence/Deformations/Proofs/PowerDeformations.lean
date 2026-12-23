import Canon.Lemmas.MainEquivalence.Deformations.Proofs.BundleClasses
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ScalarOperators

/-!
# Deformations by powers of a line bundle

Let `f` be a map from the product of `Z` with a derived point to `Z`.  If it changes a sheaf by a
power of a line bundle with a known class, then the class of the deformation of this sheaf is the
multiple of that class.

## Main results

* `SatakeTheory.MainEquivalence.givesClassOver_of_power`
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap SplitThickening.pushProdLax

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O Y Z : Prestack k}

/-- Constant classes and maps of the coefficients. -/
theorem constantClass_comp {ℓ ℓ' : ColoursQCoh hm (point k)}
    (s : 𝟙_ (ColoursQCoh hm Y) ⟶ (pullbackColourMap hm (toPoint Y)).obj ℓ) (a : ℓ ⟶ ℓ') :
    constantClass Z (s ≫ (pullbackColourMap hm (toPoint Y)).map a) = constantClass Z s ≫
      (pullbackColourMap hm (prod.fst Z Y)).map ((pullbackColourMap hm (toPoint Z)).map a) := by
  unfold constantClass
  rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ _ ≫ ·) ((pullbackSquare hm _).hom.naturality a)

/-- **Deformations by powers of a line bundle** have the multiples of a class. -/
theorem givesClassOver_of_power {D : DerivedPoint hm O}
    {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    {d : colourFromPoint hm D.base L ≅ D.baseTriangle.degree} {f : prod O Z ⟶ Z}
    {χ : Multiplicative ℤ →* SheafClasses (prod (prod O Z) Y)}
    {e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L}
    (h : D.IsBundleOfClass d (prod.fst (prod O Z) Y ≫ prod.fst O Z) (prod.snd (prod O Z) Y) e
      (χ (.ofAdd 1))) {M : ColoursQCoh hm (prod Z Y)} {n : ℤ}
    (hM : toSkeleton ((pullbackColourMap hm (prod.map f (𝟙 Y))).obj M) = χ (.ofAdd n) *
      toSkeleton ((pullbackColourMap hm (prod.map (prod.snd O Z) (𝟙 Y))).obj M))
    {p : (pullbackColourMap hm f ⋙ pullbackColourMap hm (pointThickening D Z).incl).obj
      (colourFromPoint hm Z L) = colourFromPoint hm (pointThickening D Z).closed L} :
    (pointThickening D Z).GivesClassOver f (eqToHom p ≫ (pointDegree d Z).hom) Y
      (n • ((ρ_ M).inv ≫ M ◁ constantClass Z (colourClass hm e))) := by
  have := fun B A => (pointThickening D Z).isIso_projectionMap_prod Y B A
  refine ((pointThickening D Z).givesClassOver_iff_isScalarClass f _ _ n M).2 ?_
  obtain ⟨M₁, hM₁⟩ := Quotient.exists_rep (χ (.ofAdd 1))
  exact (isScalarClass_of_isBundleOfClass h hM₁).of_power
    ((pointThickening D Z).isDerivation_triangleProd Y) hM₁ hM

end SatakeTheory.MainEquivalence

end
