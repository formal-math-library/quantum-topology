import Canon.Lemmas.Algebra.Homology.DerivedCategory.LinearHomology
import Canon.Lemmas.CategoryTheory.Triangulated.LinearTruncations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartModule
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafMultiples

/-!
# The cohomology modules of a crystal on charts

The restriction of a crystal to a point with a smooth algebra is a complex of modules over the
differential operators.  In coordinates its cohomology modules are linear in the crystal, and along
smooth maps of points they are inverse images.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Joint.chartCohomology`: the modules.
* `SatakeTheory.CoarseFunctor.Joint.linear_chartCohomology`: linearity.
* `SatakeTheory.CoarseFunctor.Joint.nonempty_chartCohomology_iso`: inverse images.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Limits
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} (w : X.obj) [Algebra.Smooth k (X.p.obj w)] (i : ℤ)

/-- **The cohomology modules of a crystal** at a point with a smooth algebra. -/
abbrev chartCohomology : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
    ModuleCat.{u} (differentialOperators k (X.p.obj w)) :=
  chartComplex w ⋙ DerivedCategory.homologyFunctor _ i

instance additive_chartCohomology : (chartCohomology w i).Additive := by
  have hP {Y Z : Prestack k} (f : Y ⟶ Z) : (hoPull f).Additive := inferInstance
  have : (chartRestriction w).Additive := hP _
  have : (toComplex w).Additive :=
    have := preservesBinaryBiproducts_of_preservesBinaryProducts (toComplex w)
    Functor.additive_of_preservesBinaryBiproducts _
  exact inferInstanceAs
    ((chartRestriction w ⋙ toComplex w) ⋙ DerivedCategory.homologyFunctor _ i).Additive

variable {w} in
/-- In coordinates cohomology is linear in the crystal on the affine scheme. -/
theorem linear_toComplex_comp_homologyFunctor {n : ℕ}
    (c : CoordinateSystem k (X.p.obj w) (Fin n)) :
    (toComplex w ⋙ DerivedCategory.homologyFunctor _ i).Linear k := by
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj w))) ⥤
      StableHomotopy (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec w))) :=
    crystal k (X.p.obj w)
  have : E.IsEquivalence := isEquivalence_crystal k (X.p.obj w)
  exact DerivedCategory.linear_inv_comp_homologyFunctor (E := E) (fun f a =>
    (crystal_map_smul k _ c f a).trans
      (congrArg (E.map f ≫ ·) (sectionScalar_eq_smul_id (E.obj _) a))) i

variable {w} in
/-- In coordinates the cohomology modules are linear in the crystal. -/
theorem linear_chartCohomology {n : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n)) :
    (chartCohomology w i).Linear k := by
  have := linear_toComplex_comp_homologyFunctor i c
  have hP {Y Z : Prestack k} (f : Y ⟶ Z) : (hoPull f).Linear k := inferInstance
  have : (chartRestriction w).Linear k := hP _
  exact inferInstanceAs
    ((chartRestriction w ⋙ (toComplex w ⋙ DerivedCategory.homologyFunctor _ i)).Linear k)

open SmoothCrystals (inverseImage)

variable {w} in
/-- **The cohomology modules on two charts** with a smooth map between them are inverse images. -/
theorem nonempty_chartCohomology_iso {w' : X.obj} [Algebra.Smooth k (X.p.obj w')] (g : w ⟶ w')
    (hg : (X.p.map g).hom.toRingHom.Smooth) :
    letI := (X.p.map g).hom.toRingHom.toAlgebra
    haveI : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
      IsScalarTower.of_algebraMap_eq fun c => ((X.p.map g).hom.commutes c).symm
    Nonempty (chartCohomology w i ⋙ inverseImage k (X.p.obj w) (X.p.obj w') ≅
      chartCohomology w' i) := by
  let := (X.p.map g).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
    IsScalarTower.of_algebraMap_eq fun c => ((X.p.map g).hom.commutes c).symm
  have : Algebra.Smooth (X.p.obj w) (X.p.obj w') := hg
  have : Module.Flat (X.p.obj w) (X.p.obj w') := inferInstance
  obtain ⟨_, _⟩ := SmoothCrystals.preservesFiniteLimits_colimits_inverseImage (k := k)
    (R := X.p.obj w) (S := X.p.obj w')
  obtain ⟨e⟩ := nonempty_chartComplex_iso g
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback (X.p.map g).hom)
  let H := DerivedCategory.homologyFunctor
    (ModuleCat.{u} (differentialOperators k (X.p.obj w'))) i
  exact ⟨Functor.isoWhiskerLeft (chartComplex w)
    (((inverseImage k (X.p.obj w) (X.p.obj w')).mapDerivedHomologyIso i).symm ≪≫
      Functor.isoWhiskerRight d.symm H) ≪≫ Functor.isoWhiskerRight e H⟩

end SatakeTheory.CoarseFunctor.Joint

end
