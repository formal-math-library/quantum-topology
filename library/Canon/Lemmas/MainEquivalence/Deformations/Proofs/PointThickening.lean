import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ProductClasses
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.DerivedThickening

/-!
# Products with derived points

The product of a prestack `Z` with a derived point is a split first-order thickening of `Z`.

## Main definitions

* `SatakeTheory.MainEquivalence.pointThickening`: the thickening.
* `SatakeTheory.MainEquivalence.constantClass`, `SatakeTheory.MainEquivalence.SplitThickening.scalar`:
  classes on products that come from the second factor.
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
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k}

/-- **The product with a derived point**, as a split first-order thickening of the other factor. -/
def pointThickening (D : DerivedPoint hm O) (Z : Prestack k) : SplitThickening hm (prod O Z) where
  closed := D.closedPoint (prod.fst O Z)
  incl := D.incl (prod.fst O Z)
  leftFibrations_incl := D.leftFibrations_incl _
  isAffineMorphism_incl := D.isAffineMorphism_incl _
  base := Z
  retraction := prod.snd O Z
  isPointwiseEquivalence_comp := by
    refine isPointwiseEquivalence_of_rlp ?_
    have h := D.rlp_monomorphisms_base_proj
    rw [← Hom.points_proj] at h
    exact MorphismProperty.of_isPullback ((D.isPullback (prod.fst O Z)).paste_vert
      (DerivedPoint.isPullback_points_prod O Z)) h
  push := D.push _
  adj := D.adj _
  isIso_projectionMap := D.isIso_projectionMap _
  triangle := D.triangle _
  isDerivation := D.isDerivation_triangle _

/-- The degree of the thickening is constant. -/
def pointDegree {D : DerivedPoint hm O} {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    (d : colourFromPoint hm D.base L ≅ D.baseTriangle.degree) (Z : Prestack k) :
    (pullbackColourMap hm (toPoint (pointThickening D Z).closed)).obj
      ((hoToColours hm (point k)).obj L) ≅ (pointThickening D Z).triangle.degree :=
  (asIso (degreeMap hm d (D.toBase (prod.fst O Z))) ≪≫ D.degreeIso (prod.fst O Z) :)

/-- A map from the unit to a constant sheaf on `Y`, on a product with `Y`. -/
def constantClass (Z : Prestack k) {Y : Prestack k} {ℓ : ColoursQCoh hm (point k)}
    (s : 𝟙_ (ColoursQCoh hm Y) ⟶ (pullbackColourMap hm (toPoint Y)).obj ℓ) :
    𝟙_ (ColoursQCoh hm (prod Z Y)) ⟶
      (pullbackColourMap hm (prod.fst Z Y)).obj ((pullbackColourMap hm (toPoint Z)).obj ℓ) :=
  ε (pullbackColourMap hm (prod.snd Z Y)) ≫ (pullbackColourMap hm (prod.snd Z Y)).map s ≫
    (pullbackSquare hm (toPoint_ext (prod.fst Z Y ≫ toPoint Z)
      (prod.snd Z Y ≫ toPoint Y))).hom.app ℓ

/-- A map from the unit to a constant sheaf on `Y`, as a map to the degree of the product of a
thickening with `Y`. -/
def SplitThickening.scalar (D : SplitThickening hm O) {Y : Prestack k}
    {ℓ : ColoursQCoh hm (point k)}
    (κ : (pullbackColourMap hm (toPoint D.closed)).obj ℓ ⟶ D.triangle.degree)
    (s : 𝟙_ (ColoursQCoh hm Y) ⟶ (pullbackColourMap hm (toPoint Y)).obj ℓ) :
    𝟙_ (ColoursQCoh hm (prod D.closed Y)) ⟶ (D.triangleProd Y).degree :=
  constantClass D.closed s ≫ (pullbackColourMap hm (prod.fst D.closed Y)).map κ ≫
    (D.degreeIso Y).hom

end SatakeTheory.MainEquivalence

end
