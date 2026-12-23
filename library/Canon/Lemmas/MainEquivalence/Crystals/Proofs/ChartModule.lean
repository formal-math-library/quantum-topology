import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.MainEquivalence.Crystals.HomologyOfEquivalence
import Canon.Lemmas.MainEquivalence.Crystals.NoetherianHomology
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ModuleCrystals
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.CrystalComplexes
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartHomology

/-!
# The modules over the operators of a crystal on a prestack

The restriction of a crystal to a point with a smooth algebra is a complex of modules over the
differential operators of the algebra, so its cohomology consists of such modules. They form a
homological functor of the crystal that preserves coproducts. On points that reach the whole
prestack they detect zero crystals.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Joint.chartModule`: the functor.
* `SatakeTheory.CoarseFunctor.Joint.nonempty_chartModule_shift_iso`: its values on translates.
* `SatakeTheory.CoarseFunctor.Joint.isZero_of_chartModule`: zero crystals.
* `SatakeTheory.CoarseFunctor.Joint.finite_chartModule`: compact crystals.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Limits Simplicial SSet
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh isCocomplete_qcoh
  preservesSmallColimits_underlyingPullback_field)
open SatakeTheory.CoarseFunctor.Frame

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} (w : X.obj) [Algebra.Smooth k (X.p.obj w)]

/-- The restriction of crystals to a point, on homotopy categories. -/
abbrev chartRestriction (w : X.obj) : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
    StableHomotopy (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec w))) :=
  StableHomotopy.map _ _ (pointRestriction X w)

/-- The complex of modules over the operators of a crystal at a point with a smooth algebra. -/
def chartComplex : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj w))) :=
  chartRestriction w ⋙ (moduleCrystal k (X.p.obj w)).inv

/-- **The module over the operators of a crystal** at a point with a smooth algebra: the cohomology
in degree zero of its complex. -/
def chartModule : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
    ModuleCat.{u} (differentialOperators k (X.p.obj w)) :=
  chartRestriction w ⋙ (moduleCrystal k (X.p.obj w)).inv ⋙ DerivedCategory.homologyFunctor _ 0

/-- The functor from crystals on the affine scheme of a point to complexes. -/
abbrev toComplex : StableHomotopy (isStableCategory_qcoh
    (LanglandsStatement.schemeDeRham (pointSpec w))) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj w))) :=
  (moduleCrystal k (X.p.obj w)).inv

instance : (toComplex w).IsEquivalence :=
  inferInstanceAs (moduleCrystal k (X.p.obj w)).inv.IsEquivalence

/-- Triangles of crystals give long exact sequences of modules. -/
instance isHomological_chartModule : (chartModule w).IsHomological := by
  obtain ⟨h, h'⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh X.deRham) (hD := isStableCategory_qcoh
      (LanglandsStatement.schemeDeRham (pointSpec w))) (F := pointRestriction X w)
    (preservesSmallColimits_underlyingPullback_field _)
  have := DerivedCategory.isHomological_comp_homologyFunctor (toComplex w)
  exact inferInstanceAs
    (chartRestriction w ⋙ toComplex w ⋙ DerivedCategory.homologyFunctor _ 0).IsHomological

/-- The modules of a coproduct of crystals are the coproducts of the modules. -/
instance preservesCoproducts_chartModule (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (chartModule w) := by
  have : PreservesColimitsOfShape (Discrete J) (chartRestriction w) :=
    FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh _)
      (preservesSmallColimits_underlyingPullback_field _) J
  exact inferInstanceAs (PreservesColimitsOfShape (Discrete J)
    (chartRestriction w ⋙ toComplex w ⋙ DerivedCategory.homologyFunctor _ 0))

/-- The complexes of the translates of a crystal are the translates of its complex. -/
theorem nonempty_toComplex_shift_iso (Y : StableHomotopy (isStableCategory_qcoh
    (LanglandsStatement.schemeDeRham (pointSpec w)))) (n : ℤ) :
    Nonempty ((toComplex w).obj (Y⟦n⟧) ≅ ((toComplex w).obj Y)⟦n⟧) := by
  let E := moduleCrystal k (X.p.obj w)
  let c (Z : StableHomotopy (isStableCategory_qcoh
      (LanglandsStatement.schemeDeRham (pointSpec w)))) : E.obj ((toComplex w).obj Z) ≅ Z :=
    E.asEquivalence.counitIso.app Z
  obtain ⟨i⟩ := nonempty_moduleCrystal_shift_iso k (X.p.obj w) ((toComplex w).obj Y) n
  exact ⟨E.preimageIso (c (Y⟦n⟧) ≪≫ (shiftFunctor (StableHomotopy _) n).mapIso (c Y).symm ≪≫
    i.symm)⟩

/-- **The module of a translate** is the cohomology of the complex in this degree. -/
theorem nonempty_chartModule_shift_iso (F : StableHomotopy (isStableCategory_qcoh X.deRham))
    (n : ℤ) : Nonempty ((chartModule w).obj (F⟦n⟧) ≅
      (DerivedCategory.homologyFunctor _ n).obj ((chartComplex w).obj F)) := by
  obtain ⟨h, h'⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh X.deRham) (hD := isStableCategory_qcoh
      (LanglandsStatement.schemeDeRham (pointSpec w))) (F := pointRestriction X w)
    (preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨i⟩ := nonempty_toComplex_shift_iso w ((chartRestriction w).obj F) n
  let H := DerivedCategory.homologyFunctor
    (ModuleCat.{u} (differentialOperators k (X.p.obj w))) 0
  exact ⟨H.mapIso ((toComplex w).mapIso (((chartRestriction w).commShiftIso n).app F) ≪≫ i) ≪≫
    (H.shiftIso n 0 n (add_zero n)).app _⟩

/-- **Modules on charts detect zero crystals**, if the charts reach all points. -/
theorem isZero_of_chartModule {ι : Type (u + 1)} (a : ι → X.obj)
    [∀ i, Algebra.Smooth k (X.p.obj (a i))]
    (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (i : ι) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hF : ∀ i (n : ℤ), IsZero ((chartModule (a i)).obj (F⟦n⟧))) : IsZero F := by
  refine (FurtherTheory.isZeroVertex_iff_isZero (isStableCategory_qcoh _)).1
    (isZeroVertex_of_pointRestriction a ha fun i =>
      (FurtherTheory.isZeroVertex_iff_isZero (isStableCategory_qcoh _)).2 ?_)
  have h : IsZero ((chartComplex (a i)).obj F) := by
    refine DerivedCategory.isZero_of_homology fun n => ?_
    obtain ⟨e⟩ := nonempty_chartModule_shift_iso (a i) F n
    exact (hF i n).of_iso e.symm
  exact IsZero.of_full_of_faithful_of_isZero (toComplex (a i)) _ h

/-- **The modules of a compact crystal are finite**, and zero in all but finitely many degrees. -/
theorem finite_chartModule {n : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n))
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hF : factorsFiniteSums.{u} _ ((chartRestriction w).obj F)) :
    (∀ i : ℤ, Module.Finite (differentialOperators k (X.p.obj w)) ((chartModule w).obj (F⟦i⟧))) ∧
      ∃ N : ℤ, ∀ i : ℤ, N < |i| → IsZero ((chartModule w).obj (F⟦i⟧)) := by
  have := c.isNoetherianRing_differentialOperators.1
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh
      (LanglandsStatement.schemeDeRham (pointSpec w)))) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have : (toComplex w).asEquivalence.inverse.Additive :=
    have := hasBinaryBiproducts_of_finite_biproducts
      (DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj w))))
    have := preservesBinaryBiproducts_of_preservesBinaryProducts (toComplex w).asEquivalence.inverse
    Functor.additive_of_preservesBinaryBiproducts _
  have h : factorsFiniteSums.{u} _ ((chartComplex w).obj F) :=
    Triangulated.factorsFiniteSums_obj (toComplex w).asEquivalence.toAdjunction hF
  obtain ⟨h₁, N, h₂⟩ := DerivedCategory.noetherianHomology_of_factorsFiniteSums h
  refine ⟨fun i => ?_, N, fun i hi => ?_⟩
  · obtain ⟨e⟩ := nonempty_chartModule_shift_iso w F i
    have := h₁ i
    exact Module.Finite.equiv e.symm.toLinearEquiv
  · obtain ⟨e⟩ := nonempty_chartModule_shift_iso w F i
    exact (h₂ i hi).of_iso e

section Smooth

open SmoothCrystals (inverseImage)

omit [CharZero k] in
/-- Along a flat map the derived inverse image is the inverse image of all terms. -/
theorem IsDerivedInverseImage.nonempty_iso_mapDerivedCategory {A B : Type u} [CommRing A]
    [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [PreservesFiniteLimits (inverseImage k A B)]
    [PreservesFiniteColimits (inverseImage k A B)]
    {G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    (hG : IsDerivedInverseImage k A B G) :
    Nonempty (G ≅ (inverseImage k A B).mapDerivedCategory) := by
  obtain ⟨e⟩ := hG
  let F := CochainComplex.SemifreeResolution.functor (differentialOperators k A)
  let Ψ := (inverseImage k A B).mapHomologicalComplex (ComplexShape.up ℤ)
  let α : F ⋙ Ψ ⋙ DerivedCategory.Q ⟶ 𝟭 _ ⋙ Ψ ⋙ DerivedCategory.Q := Functor.whiskerRight
    (CochainComplex.SemifreeResolution.augmentation (differentialOperators k A)) _
  have : IsIso α := by
    have : ∀ K, IsIso (α.app K) := fun K => by
      have := CochainComplex.SemifreeResolution.quasiIso_augmentation_app
        (differentialOperators k A) K
      exact inferInstanceAs (IsIso (DerivedCategory.Q.map (Ψ.map
        ((CochainComplex.SemifreeResolution.augmentation (differentialOperators k A)).app K))))
    exact NatIso.isIso_of_isIso_app α
  exact ⟨Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ _) _ _ _ _
    (e ≪≫ asIso α ≪≫ (inverseImage k A B).mapDerivedCategoryFactors.symm)⟩

variable {w}

/-- A square of functors with two equivalences, after inverting these. -/
theorem nonempty_inv_square {A A' B B' C : Type*} [Category* A] [Category* A'] [Category* B]
    [Category* B'] [Category* C] {r : C ⥤ B} {r' : C ⥤ B'} {P : B ⥤ B'} (i : r ⋙ P ≅ r')
    {E : A ⥤ B} [E.IsEquivalence] {E' : A' ⥤ B'} [E'.IsEquivalence] {G : A ⥤ A'}
    (d : G ⋙ E' ≅ E ⋙ P) : Nonempty ((r ⋙ E.inv) ⋙ G ≅ r' ⋙ E'.inv) :=
  let a : E.inv ⋙ G ≅ P ⋙ E'.inv :=
    Functor.isoWhiskerLeft (E.inv ⋙ G) E'.asEquivalence.unitIso ≪≫
      Functor.isoWhiskerLeft E.inv (Functor.isoWhiskerRight d E'.inv) ≪≫
      Functor.isoWhiskerRight E.asEquivalence.counitIso (P ⋙ E'.inv)
  ⟨Functor.isoWhiskerLeft r a ≪≫ Functor.isoWhiskerRight i E'.inv⟩

/-- The complexes of a crystal at two points are derived inverse images. -/
theorem nonempty_chartComplex_iso {w' : X.obj} [Algebra.Smooth k (X.p.obj w')] (g : w ⟶ w') :
    Nonempty (chartComplex w ⋙ derivedPullback (X.p.map g).hom ≅ chartComplex w') := by
  have h := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec w')))
    (areNaturallyEquivalent_pointRestriction g)
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at h
  obtain ⟨i⟩ := h
  let E (v : X.obj) [Algebra.Smooth k (X.p.obj v)] :
      DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj v))) ⥤
      StableHomotopy (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec v))) :=
    moduleCrystal k (X.p.obj v)
  have : (E w).IsEquivalence := isEquivalence_moduleCrystal k (X.p.obj w)
  have : (E w').IsEquivalence := isEquivalence_moduleCrystal k (X.p.obj w')
  let d : derivedPullback (X.p.map g).hom ⋙ E w' ≅
      E w ⋙ StableHomotopy.map _ _ (DerivedGeometry.Prestack.underlyingPullback (pointMap g)) :=
    derivedPullbackCompModuleCrystal (X.p.map g).hom
  exact nonempty_inv_square i d

/-- **The modules of a crystal on two charts** with a smooth map between them are inverse images. -/
theorem nonempty_chartModule_iso {w' : X.obj} [Algebra.Smooth k (X.p.obj w')] (g : w ⟶ w')
    (hg : (X.p.map g).hom.toRingHom.Smooth) :
    letI := (X.p.map g).hom.toRingHom.toAlgebra
    haveI : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
      IsScalarTower.of_algebraMap_eq fun c => ((X.p.map g).hom.commutes c).symm
    Nonempty (chartModule w ⋙ inverseImage k (X.p.obj w) (X.p.obj w') ≅ chartModule w') := by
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
    (ModuleCat.{u} (differentialOperators k (X.p.obj w'))) 0
  exact ⟨Functor.isoWhiskerLeft (chartComplex w)
    (((inverseImage k (X.p.obj w) (X.p.obj w')).mapDerivedHomologyIso 0).symm ≪≫
      Functor.isoWhiskerRight d.symm H) ≪≫ Functor.isoWhiskerRight e H⟩

end Smooth

end SatakeTheory.CoarseFunctor.Joint

end
