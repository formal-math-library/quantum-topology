import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.TwistedMaps
import Canon.Lemmas.SatakeTheory.CasselmanShalika.Coefficients
import Canon.Lemmas.SatakeTheory.CasselmanShalika.ConstantFactor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CrystalSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeExponentials
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.UniversalArrow
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.IntermediateCrystals

/-!
# Twisted cohomology of crystals of modules

Let `M` be a holonomic module on a smooth scheme.  If the cohomology of its inverse image on an
affine space, twisted by the exponential of a function, vanishes, then so does that of its crystal.

## Main result

* `SatakeTheory.HeckeSlices.AreComparisons.isAcyclic_of_isZero_push`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits DerivedCategory DerivedGeometry LanglandsTheory
  LanglandsStatement MonoidalCategory Simplicial SSet
open ClassicalLanglands hiding schemePrestack
open ClassicalLanglands.ProperComparison LanglandsSatake
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SatakeTheory.Transforms

namespace SatakeTheory.HeckeSlices

section Maps

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ X)
  [Smooth X.hom] [Smooth Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom]
  [HasDerivedCategory.{w} (DModule X)] [HasDerivedCategory.{w} (DModule Y)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- Maps to the inverse image of the crystal of a module are maps to its derived inverse image. -/
theorem subsingleton_hom_crystal
    (W : MorphismProperty (isKFlatDModuleComplex X).FullSubcategory)
    [(fromKFlat X ⋙ Q).IsLocalization W] {CX CY : Type*} [Category* CX] [Category* CY]
    {E : DerivedCategory (DModule Y) ⥤ CY} [E.IsEquivalence]
    {E' : DerivedCategory (DModule X) ⥤ CX} {H : CX ⥤ CY}
    (i : transferKFlat f ⋙ (fromKFlat Y ⋙ Q) ⋙ E ≅ ((fromKFlat X ⋙ Q) ⋙ E') ⋙ H)
    {M : DModule X} {J : DerivedCategory (DModule Y)} (hJ : TStructure.t.bounded J) {n : ℤ}
    (hb : TStructure.t.bounded ((derivedInverseImage f).obj ((singleFunctor _ n).obj M.obj)))
    (h : Subsingleton ((isQuasicoherentDModule Y).ι.mapDerivedCategory.obj J ⟶
      (derivedInverseImage f).obj ((singleFunctor _ n).obj M.obj))) :
    Subsingleton (E.obj J ⟶ H.obj (E'.obj ((singleFunctor _ n).obj M))) := by
  obtain ⟨β⟩ := nonempty_derivedInverseImage_iso f W (L := E' ⋙ H ⋙ E.inv)
    (Functor.isoWhiskerRight i.symm E.inv ≪≫
      Functor.isoWhiskerLeft (transferKFlat f ⋙ fromKFlat Y ⋙ Q) E.asEquivalence.unitIso.symm)
    (singleFunctor _ n) n
  let Z := H.obj (E'.obj ((singleFunctor _ n).obj M))
  let j : (derivedInverseImage f).obj ((singleFunctor _ n).obj M.obj) ≅
      (isQuasicoherentDModule Y).ι.mapDerivedCategory.obj (E.inv.obj Z) :=
    (derivedInverseImage f).mapIso
      (((isQuasicoherentDModule X).ι.mapDerivedCategorySingleFunctor n).app M).symm ≪≫ β.app M
  have hZ : boundedHomologyIn (C := DModule Y)
      ((⊤ : ObjectProperty _).inverseImage (isQuasicoherentDModule Y).ι) (E.inv.obj Z) :=
    boundedHomologyIn_of_mapDerivedCategory _
      ⟨TStructure.t.bounded.prop_of_iso j hb, fun _ => trivial⟩
  refine (((Functor.FullyFaithful.ofFullyFaithful E.inv).homEquiv.trans
    ((E.asEquivalence.unitIso.app J).symm.homCongr (Iso.refl _))).subsingleton_congr).2 ?_
  refine (Equiv.ofBijective _ (bijective_map_dModule hJ hZ.1)).subsingleton_congr.2 ?_
  exact (((Iso.refl _).homCongr j).subsingleton_congr).1 h

end Maps

/-- A map with irreducible source has one pair of dimensions. -/
theorem exists_top_le_dimensionPairLocus {k : Type u} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [IrreducibleSpace X.left]
    (f : X ⟶ Y) : ∃ p, ⊤ ≤ dimensionPairLocus f p := by
  have h (y : X.left) : ∃ p, y ∈ dimensionPairLocus f p :=
    TopologicalSpace.Opens.mem_iSup.1
      ((iSup_dimensionPairLocus f).ge (TopologicalSpace.Opens.mem_top y))
  obtain ⟨x⟩ : Nonempty X.left := inferInstance
  obtain ⟨p, hp⟩ := h x
  refine ⟨p, fun y _ => ?_⟩
  obtain ⟨q, hq⟩ := h y
  obtain ⟨z, hz, hz'⟩ := nonempty_preirreducible_inter (dimensionPairLocus f p).2
    (dimensionPairLocus f q).2 ⟨x, hp⟩ ⟨y, hq⟩
  obtain rfl : p = q := by_contra fun h =>
    (pairwise_disjoint_dimensionPairLocus f h).le ⟨hz, hz'⟩
  exact hq

/-- Maps between shifts. -/
theorem subsingleton_hom_shift {C : Type*} [Category* C] [HasShift C ℤ] {X Z : C}
    (h : ∀ m : ℤ, Subsingleton (X⟦m⟧ ⟶ Z)) (j r : ℤ) : Subsingleton (X⟦j⟧ ⟶ Z⟦r⟧) :=
  ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C r)).homEquiv.trans
    (((shiftFunctorAdd' C (j - r) r j (sub_add_cancel j r)).symm.app X).homCongr
      (Iso.refl _))).subsingleton_congr.1 (h (j - r))

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    HoCrystals (schemePrestack X.obj)} (hE : AreComparisons E)
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w'} k} (T : ExponentialTwists P)
  {Y : (smoothSeparatedFiniteType k).FullSubcategory} {M : DModule Y.obj}
  (hM : IsHolonomicDModule M.obj)

include hE

/-- Exponential modules have no maps to crystals whose twist has no cohomology. -/
theorem AreComparisons.subsingleton_hom_singleCrystal
    {A : (smoothSeparatedFiniteType k).FullSubcategory} [IrreducibleSpace A.obj.left] (f : A ⟶ Y)
    {F G : Γ(A.obj.left, ⊤)} (h : IsZero ((P.holPush (toPoint A)).obj ((T.twist A F).obj
      ((P.holPull f).obj (moduleComplex Y hM))))) (hG : G = -F) (q j : ℤ) :
    Subsingleton ((E A).obj (((singleFunctor _ 0).obj
        (⟨exponentialModule G, isQuasicoherentDModule_exponentialModule _⟩ : DModule A.obj))⟦j⟧) ⟶
      (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor.obj
            ((E Y).obj ((singleFunctor _ q).obj M))) := by
  subst hG
  have := A.property.2.2
  have := hE.isLocalization Y
  have := (hE.isCrystalComparison A).isEquivalence
  obtain ⟨i⟩ := hE.nonempty_pullback f
  obtain ⟨d, _⟩ := exists_smoothOfRelativeDimension_hom A.obj
  obtain ⟨⟨a, b⟩, hab⟩ := exists_top_le_dimensionPairLocus f.hom
  let K := (P.holPull f).obj (moduleComplex Y hM)
  let D := derivedInverseImage f.hom
  let r : ℤ := (b : ℤ) - a - q
  let e : K.obj⟦r⟧ ≅ D.obj ((singleFunctor _ q).obj M.obj) :=
    (shiftFunctor _ r).mapIso ((shriekPullbackShiftIso f.hom hab).app _) ≪≫
      (shiftFunctorAdd' _ _ r (-q) (by lia)).symm.app _ ≪≫ ((D.commShiftIso (-q)).app _).symm ≪≫
        D.mapIso (((singleFunctors _).shiftIso (-q) q 0 (neg_add_cancel q)).app M.obj)
  let J : DModule A.obj :=
    ⟨exponentialModule (-F), isQuasicoherentDModule_exponentialModule _⟩
  let e' : ((singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf A.obj)) 0).obj
      J.obj)⟦j⟧ ≅ (isQuasicoherentDModule A.obj).ι.mapDerivedCategory.obj
        (((singleFunctor _ 0).obj J)⟦j⟧) :=
    (shiftFunctor _ j).mapIso
      (((isQuasicoherentDModule A.obj).ι.mapDerivedCategorySingleFunctor 0).app J).symm ≪≫
      (((isQuasicoherentDModule A.obj).ι.mapDerivedCategory.commShiftIso j).app _).symm
  refine subsingleton_hom_crystal f.hom ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)) i
    (TStructure.t.bounded.le_shift j _ ⟨⟨0, inferInstance⟩, 0, inferInstance⟩)
    (TStructure.t.bounded.prop_of_iso e (TStructure.t.bounded.le_shift r _ K.property.1)) ?_
  exact (e'.homCongr e).subsingleton_congr.1 (subsingleton_hom_shift (fun m =>
    ⟨fun g g' => (eq_zero_of_isZero_push_twist d T h g).trans
      (eq_zero_of_isZero_push_twist d T h g').symm⟩) j r)

variable {e₀ : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  (he₀ : IsExponentialCrystal e₀) {n : ℕ}

include he₀

/-- Exponential crystals have no maps to crystals whose twist has no cohomology. -/
theorem AreComparisons.subsingleton_functionTwist_hom {R : CommAlgCat.{u} k} [Algebra.Smooth k R]
    (c : CoordinateSystem k R (Fin n)) [IrreducibleSpace (smoothSpec k R).obj.left]
    (f : smoothSpec k R ⟶ Y) {F : R}
    (h : IsZero ((P.holPush (toPoint (smoothSpec k R))).obj
      ((T.twist _ ((smoothSpecFunctions k R).symm F)).obj
        ((P.holPull f).obj (moduleComplex Y hM))))) (q j : ℤ) :
    Subsingleton ((functionTwist ((Crystals.ofStable _).obj (hoObj e₀)) (-F))⟦j⟧ ⟶
      (Crystals.pull (schemeMap f.hom)).obj (singleCrystal E M q)) := by
  have := hE.isLocalization (smoothSpec k R)
  obtain ⟨a⟩ := nonempty_toStable_functionTwist_iso c he₀ hE.extendsReductionPoints (-F) j
  let b : (Crystals.toStable _).obj ((Crystals.pull (schemeMap f.hom)).obj (singleCrystal E M q)) ≅
      (SSet.hoFunctor.map (Prestack.underlyingPullback
        ((Prestack.schemeDeRham k).map f.hom))).toFunctor.obj
          ((E Y).obj ((singleFunctor _ q).obj M)) :=
    (Crystals.toStable _).mapIso ((InfinityCat.Operators.underlyingToColoursIso
      (LanglandsSpectral.isSymmetricMonoidalFunctor_pullback
        (deRhamMap (schemeMap f.hom)))).app _) ≪≫
      ((Crystals.ofStable _).asEquivalence.unitIso.app _).symm
  refine ((Functor.FullyFaithful.ofFullyFaithful (Crystals.toStable _)).homEquiv.trans
    (a.homCongr b)).subsingleton_congr.2 ?_
  exact hE.subsingleton_hom_singleCrystal T hM f h (map_neg (smoothSpecFunctions k R).symm F) q j

/-- **Crystals of modules whose twist has no cohomology** on an affine space. -/
theorem AreComparisons.isAcyclic_of_isZero_push (f : smoothSpec k (affineAlgebra k n) ⟶ Y)
    {F : affineAlgebra k n}
    (h : IsZero ((P.holPush (toPoint (smoothSpec k (affineAlgebra k n)))).obj
      ((T.twist _ ((smoothSpecFunctions k (affineAlgebra k n)).symm F)).obj
        ((P.holPull f).obj (moduleComplex Y hM))))) (q : ℤ) :
    IsAcyclic (schemePoints (affineSpace k n)).toFinal
      ((Crystals.pull (schemeMap f.hom)).obj (singleCrystal E M q) ⊗
        functionTwist ((Crystals.ofStable _).obj (hoObj e₀)) F) := by
  have : IrreducibleSpace (smoothSpec k (affineAlgebra k n)).obj.left :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (MvPolynomial (Fin n) k)))
  exact isAcyclic_of_subsingleton_sections fun j => subsingleton_sections_functionTwist he₀
    (hE.subsingleton_functionTwist_hom T hM he₀ (.ofMvPolynomial AlgEquiv.refl) f h q j)

end SatakeTheory.HeckeSlices

end
