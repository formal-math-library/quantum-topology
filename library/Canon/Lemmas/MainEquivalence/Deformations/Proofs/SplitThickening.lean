import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.DerivationBaseChange
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClassData
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PullbackSquares
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights

/-!
# Split first-order thickenings

A split first-order thickening is a prestack with an affine closed subspace onto which it retracts,
such that the cofibre of the restriction of functions is a direct image from the closed subspace,
and the connecting map is a derivation.  Its product with any prestack is one, too.

## Main definitions and results

* `SatakeTheory.MainEquivalence.SplitThickening`.
* `SatakeTheory.MainEquivalence.SplitThickening.triangleProd`: the triangle of a product, a derivation
  by `SatakeTheory.MainEquivalence.SplitThickening.isDerivation_triangleProd`.
* `SatakeTheory.MainEquivalence.SplitThickening.isBaseChange_map`: these triangles change base.
* `SatakeTheory.MainEquivalence.SplitThickening.constants`: constant deformations.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat
open LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- A **split first-order thickening**: an affine map with a retraction, up to an equivalence, such
that the cofibre of the unit of direct image along it is a direct image, and the connecting map is a
derivation. -/
structure SplitThickening (O : Prestack k) where
  /-- The closed subspace. -/
  closed : Prestack k
  /-- The inclusion. -/
  incl : closed ⟶ O
  leftFibrations_incl : SSet.leftFibrations (Hom.points incl)
  isAffineMorphism_incl : IsAffineMorphism (Hom.points incl)
  /-- The closed subspace, up to an equivalence. -/
  base : Prestack k
  /-- The retraction. -/
  retraction : O ⟶ base
  isPointwiseEquivalence_comp : IsPointwiseEquivalence (incl ≫ retraction)
  /-- Direct image. -/
  push : ColoursQCoh hm closed ⥤ ColoursQCoh hm O
  adj : pullbackColourMap hm incl ⊣ push
  isIso_projectionMap (B A) : IsIso (adj.projectionMap B A)
  /-- The triangle of the unit. -/
  triangle : UnitTriangle adj
  isDerivation :
    letI := adj.rightAdjointLaxMonoidal
    triangle.IsDerivation

namespace SplitThickening

variable {hm} {O : Prestack k} (D : SplitThickening hm O) (Y : Prestack k)

/-- The inclusion of the closed subspace, times a prestack. -/
abbrev inclProd : prod D.closed Y ⟶ prod O Y :=
  prod.map D.incl (𝟙 Y)

theorem leftFibrations_inclProd : SSet.leftFibrations (Hom.points (D.inclProd Y)) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
    (isPullback_prodMap_fst D.incl Y).flip D.leftFibrations_incl

theorem isAffineMorphism_inclProd : IsAffineMorphism (Hom.points (D.inclProd Y)) :=
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base O
  D.isAffineMorphism_incl.of_isPullback_over D.leftFibrations_incl O.property
    (by rw [Hom.points_proj]; exact (prod O Y).property)
    (isPullback_prodMap_fst D.incl Y).flip

/-- Direct image along the product. -/
def pushProd : ColoursQCoh hm (prod D.closed Y) ⥤ ColoursQCoh hm (prod O Y) :=
  (exists_affineProjection hm (D.inclProd Y) (D.leftFibrations_inclProd Y)
    (D.isAffineMorphism_inclProd Y)).choose

/-- Direct image along the product is right adjoint to inverse image. -/
def adjProd : pullbackColourMap hm (D.inclProd Y) ⊣ D.pushProd Y :=
  (exists_affineProjection hm (D.inclProd Y) (D.leftFibrations_inclProd Y)
    (D.isAffineMorphism_inclProd Y)).choose_spec.choose

theorem isIso_projectionMap_prod (B A) : IsIso ((D.adjProd Y).projectionMap B A) :=
  (exists_affineProjection hm (D.inclProd Y) (D.leftFibrations_inclProd Y)
    (D.isAffineMorphism_inclProd Y)).choose_spec.choose_spec B A

/-- The square of the projections from the product. -/
abbrev square : pullbackColourMap hm (prod.fst O Y) ⋙ pullbackColourMap hm (D.inclProd Y) ≅
    pullbackColourMap hm D.incl ⋙ pullbackColourMap hm (prod.fst D.closed Y) :=
  pullbackSquare hm (prod.map_fst D.incl (𝟙 Y)).symm

theorem isIso_exchangeMap_square (M) :
    IsIso (D.adj.exchangeMap (D.adjProd Y) (D.square Y).hom M) :=
  isIso_exchangeMap_pullbackSquare hm D.leftFibrations_incl D.isAffineMorphism_incl
    (isPullback_prodMap_fst D.incl Y).flip D.adj (D.adjProd Y) M

/-- The triangle of the thickening changes base to the product. -/
theorem exists_triangleProd : ∃ (T : UnitTriangle (D.adjProd Y))
    (l : (pullbackColourMap hm (prod.fst D.closed Y)).obj D.triangle.degree ≅ T.degree),
      D.triangle.IsBaseChange T (D.square Y) l.hom :=
  have := D.isIso_exchangeMap_square Y (𝟙_ _)
  have := D.isIso_exchangeMap_square Y D.triangle.degree
  UnitTriangle.exists_isBaseChange (D.square Y) D.triangle
    (app_unit_comp_map_η (D.square Y).hom)

/-- The triangle of the product. -/
def triangleProd : UnitTriangle (D.adjProd Y) :=
  (D.exists_triangleProd Y).choose

/-- The degree of the product is an inverse image. -/
def degreeIso : (pullbackColourMap hm (prod.fst D.closed Y)).obj D.triangle.degree ≅
    (D.triangleProd Y).degree :=
  (D.exists_triangleProd Y).choose_spec.choose

theorem isBaseChange_triangleProd :
    D.triangle.IsBaseChange (D.triangleProd Y) (D.square Y) (D.degreeIso Y).hom :=
  (D.exists_triangleProd Y).choose_spec.choose_spec

/-- Direct image is lax monoidal. -/
@[reducible] def pushLax : D.push.LaxMonoidal :=
  D.adj.rightAdjointLaxMonoidal

/-- Direct image along the product is lax monoidal. -/
@[reducible] def pushProdLax : (D.pushProd Y).LaxMonoidal :=
  (D.adjProd Y).rightAdjointLaxMonoidal

attribute [local instance] pushLax pushProdLax

/-- **The connecting map of a product is a derivation.** -/
theorem isDerivation_triangleProd : (D.triangleProd Y).IsDerivation :=
  have := D.isIso_exchangeMap_square Y (𝟙_ _)
  (D.isBaseChange_triangleProd Y).isDerivation D.isDerivation

/-- Constant deformations on a product. -/
abbrev constants : ColoursQCoh hm (prod D.base Y) ⥤ ColoursQCoh hm (prod O Y) :=
  pullbackColourMap hm (prod.map D.retraction (𝟙 Y))

instance isEquivalence_constants :
    (D.constants Y ⋙ pullbackColourMap hm (D.inclProd Y)).IsEquivalence := by
  have e : prod.map D.incl (𝟙 Y) ≫ prod.map D.retraction (𝟙 Y) =
      prod.map (D.incl ≫ D.retraction) (𝟙 Y) := by
    simp only [prodMap_comp_prodMap, Category.id_comp]
  have := Tori.isEquivalence_colourPullback (D.isPointwiseEquivalence_comp.prodMap Y)
  exact Functor.isEquivalence_of_iso
    (F := pullbackColourMap hm (prod.map (D.incl ≫ D.retraction) (𝟙 Y)))
    (eqToIso (pullbackColourMap_comp hm e).symm)

instance isEquivalence_retraction :
    (pullbackColourMap hm D.retraction ⋙ pullbackColourMap hm D.incl).IsEquivalence := by
  have := Tori.isEquivalence_colourPullback D.isPointwiseEquivalence_comp
  exact Functor.isEquivalence_of_iso (F := pullbackColourMap hm (D.incl ≫ D.retraction))
    (eqToIso (pullbackColourMap_comp hm rfl).symm)

variable {Y} {Y' : Prestack k} (g : Y' ⟶ Y)

/-- The square of the closed subspaces of two products. -/
abbrev mapSquare : pullbackColourMap hm (prod.map (𝟙 O) g) ⋙ pullbackColourMap hm (D.inclProd Y') ≅
    pullbackColourMap hm (D.inclProd Y) ⋙ pullbackColourMap hm (prod.map (𝟙 D.closed) g) :=
  pullbackSquare hm (prodMap_square D.incl g)

/-- **The triangles of two products** change base to each other. -/
theorem isBaseChange_map :
    (D.triangleProd Y).IsBaseChange (D.triangleProd Y') (D.mapSquare g)
      ((pullbackColourMap hm (prod.map (𝟙 D.closed) g)).map (D.degreeIso Y).inv ≫
        (pullbackColourMapOfEq hm (prodMap_id_fst D.closed g)).inv.app D.triangle.degree ≫
          (D.degreeIso Y').hom) := by
  have := D.isIso_exchangeMap_square Y (𝟙_ _)
  exact UnitTriangle.IsBaseChange.of_comp_eqToHom (adj := D.adj) (adj' := D.adjProd Y)
    (adj'' := D.adjProd Y') (c₁ := D.square Y) (c₂ := D.mapSquare g) (c₃ := D.square Y')
    (T₀ := D.triangle) (T₁ := D.triangleProd Y) (T₂ := D.triangleProd Y') (l₁ := D.degreeIso Y)
    (l₃ := D.degreeIso Y') (D.isBaseChange_triangleProd Y) (D.isBaseChange_triangleProd Y')
    (pullbackColourMapOfEq hm (prodMap_id_fst O g))
    (pullbackColourMapOfEq hm (prodMap_id_fst D.closed g))
    (pullbackSquare_hom_app hm _) (pullbackSquare_hom_app hm _) (pullbackSquare_hom_app hm _)
    (exists_pullbackColourMapOfEq_app hm _) (exists_pullbackColourMapOfEq_app hm _)

theorem exists_constants_iso (A : ColoursQCoh hm (prod D.base Y)) :
    ∃ A', Nonempty ((pullbackColourMap hm (prod.map (𝟙 O) g)).obj ((D.constants Y).obj A) ≅
      (D.constants Y').obj A') :=
  ⟨(pullbackColourMap hm (prod.map (𝟙 D.base) g)).obj A,
    ⟨((pullbackSquare hm (prodMap_square D.retraction g)).app A).symm⟩⟩

end SplitThickening

end SatakeTheory.MainEquivalence

end
