import Canon.Lemmas.MainEquivalence.Averaging.Proofs.ProperKernel
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AffineComplexes
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedPairs
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.InvariantPoints

/-!
# The average of a complex as a universal arrow

Let `a` and `p` be the action and the projection of the jets on the lattices of level `N`, and `M` a
holonomic complex on the affine Grassmannian.  The crystal of `a^* M`, extended by zero along an
immersion of the jets into a smooth proper scheme, has a universal arrow to the pullback of a
crystal: that of the average of `M`, whose cohomology consists of Satake modules.

## Main results

* `SatakeTheory.MainEquivalence.exists_averagedComplex`: smooth maps and affine projections.
* `SatakeTheory.MainEquivalence.exists_jetAveragedComplex`: the average over the jets.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory DerivedGeometry HopfAlgebra
  LanglandsTheory.CrystalPoint LanglandsSatake LanglandsStatement SatakeTheory.OneLabel
open ClassicalLanglands hiding schemePrestack
open ClassicalLanglands.ProperComparison (SmoothVariety toSchemeHom)
open DerivedGeometry.ClassicalPrestack (ofFunctorMap)
open DerivedGeometry.ClosedSupport (pointRange)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.Kashiwara (avoiding)
open SatakeTheory.CoarseFunctor.Joint (algebraSpec)

namespace SatakeTheory.MainEquivalence

/-- The cohomology of a complex of quasi-coherent D-modules that is a shift. -/
theorem nonempty_homology_iso_of_shift {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [HasDerivedCategory.{w} (DModule X)]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {R : DerivedCategory (DModule X)}
    {B : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))} {c : ℤ}
    (r : (isQuasicoherentDModule X).ι.mapDerivedCategory.obj R ≅ B⟦c⟧) (n : ℤ) :
    Nonempty (((homologyFunctor _ n).obj R).obj ≅ (homologyFunctor _ (c + n)).obj B) :=
  ⟨(((isQuasicoherentDModule X).ι.mapDerivedHomologyIso n).app R).symm ≪≫
    (homologyFunctor _ n).mapIso r ≪≫ ((homologyFunctor _ 0).shiftIso c n (c + n) rfl).app B⟩

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    DerivedCategory (DModule Y.obj) ⥤ HoCrystals (schemePrestack Y.obj)}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        crystalPullback (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f.hom))))

omit [IsAlgClosed k] in
include hE hloc hpull in
/-- **Inverse images along smooth maps** of holonomic complexes. -/
theorem exists_smoothInverseImage {S T : (smoothSeparatedFiniteType k).FullSubcategory} (a : S ⟶ T)
    [Smooth a.hom.left] {M : DerivedCategory (DModule T.obj)}
    (hM : holonomicComplexes T.obj ((isQuasicoherentDModule T.obj).ι.mapDerivedCategory.obj M)) :
    ∃ M' : DerivedCategory (DModule S.obj),
      Nonempty ((isQuasicoherentDModule S.obj).ι.mapDerivedCategory.obj M' ≅
        (derivedInverseImage a.hom).obj
          ((isQuasicoherentDModule T.obj).ι.mapDerivedCategory.obj M)) ∧
      Nonempty ((crystalPullback (schemeMap a.hom)).obj ((E T).obj M) ≅ (E S).obj M') ∧
      ∀ U : T.obj.left.Opens, (∀ n, IsZeroOn ((homologyFunctor _ n).obj
        ((isQuasicoherentDModule T.obj).ι.mapDerivedCategory.obj M)) U) →
          ∀ n, IsZeroOn ((homologyFunctor _ n).obj M').obj (a.hom.left ⁻¹ᵁ U) := by
  have := S.property.2.2
  have := T.property.2.2
  have hM' := holonomicComplexes_derivedInverseImage_of_smooth a.hom hM
  obtain ⟨M', ⟨e⟩⟩ := exists_mapDerivedCategory_iso hM'
  have := hloc T
  have := (hE S).isEquivalence
  obtain ⟨i⟩ := hpull a
  refine ⟨M', ⟨e⟩, nonempty_pullback_iso_of_derivedInverseImage a.hom
    ((qcQuasiIso _).inverseImage (fromKFlat T.obj)) i hM.1
      ((TStructure.t.bounded).prop_of_iso e.symm hM'.1) e.symm, fun U hU n => ?_⟩
  let S' : SmoothVariety k := ⟨S.obj, S.property⟩
  let T' : SmoothVariety k := ⟨T.obj, T.property⟩
  let a' : S' ⟶ T' := ObjectProperty.homMk a.hom
  have : Smooth (toSchemeHom a') := ‹Smooth a.hom.left›
  exact (isZeroOn_homology_derivedInverseImage a' hM hU n).of_iso
    ((((isQuasicoherentDModule S.obj).ι.mapDerivedHomologyIso n).app M').symm ≪≫
      (homologyFunctor _ n).mapIso e).symm

include hE hloc hpull in
/-- **The average of a complex**, as a universal arrow. -/
theorem exists_averagedComplex {Y S T : (smoothSeparatedFiniteType k).FullSubcategory}
    (a p : S ⟶ T) (q : S ⟶ Y) [Smooth a.hom.left] [IsIso (prod.lift q.hom p.hom)]
    [IsAffine Y.obj.left] (d : ℕ) [SmoothOfRelativeDimension d Y.obj.hom]
    {M : DerivedCategory (DModule T.obj)}
    (hM : holonomicComplexes T.obj ((isQuasicoherentDModule T.obj).ι.mapDerivedCategory.obj M))
    {U : T.obj.left.Opens} (hU : a.hom.left ⁻¹ᵁ U = p.hom.left ⁻¹ᵁ U)
    (hoff : ∀ n, IsZeroOn ((homologyFunctor _ n).obj
        ((isQuasicoherentDModule T.obj).ι.mapDerivedCategory.obj M)) U) :
    ∃ (Q : Over (Spec (.of k))) (_ : smoothSeparatedFiniteType k Q) (_ : IsProper Q.hom)
      (v : Y.obj ⟶ Q) (_ : IsImmersion v.left) (R : DerivedCategory (DModule T.obj)) (c : ℤ)
      (K : HoCrystals (schemePrestack (Q ⨯ T.obj))),
      Nonempty ((isQuasicoherentDModule T.obj).ι.mapDerivedCategory.obj R ≅ ((directImage p.hom).obj
        ((derivedInverseImage a.hom).obj
          ((isQuasicoherentDModule T.obj).ι.mapDerivedCategory.obj M)))⟦c⟧) ∧
      Nonempty ((crystalPullback (schemeMap (prod.lift (q.hom ≫ v) p.hom))).obj K ≅
        (crystalPullback (schemeMap a.hom)).obj ((E T).obj M)) ∧
      ZeroOver (avoiding _ {x | pointRange x ⊆ Set.range (prod.lift (q.hom ≫ v) p.hom).left}) K ∧
      ZeroOver {x | pointRange x ⊆ (prod.snd : Q ⨯ T.obj ⟶ _).left ⁻¹ᵁ U} K ∧
      ∃ η : K ⟶ (crystalPullback (schemeMap prod.snd)).obj ((E T).obj R),
        (crystalPullback _).IsUniversalArrowTo η := by
  obtain ⟨M', ⟨e⟩, ⟨i⟩, hM'⟩ := exists_smoothInverseImage hE hloc hpull a hM
  have := S.property.2.2
  have := T.property.2.2
  obtain ⟨Q, hQ, hQ', v, hv, R, c, K, ⟨r⟩, ⟨j⟩, hK, hz, η, hη⟩ :=
    exists_properKernel hE hloc hpull q p d ((holonomicComplexes S.obj).prop_of_iso e.symm
      (holonomicComplexes_derivedInverseImage_of_smooth a.hom hM))
  exact ⟨Q, hQ, hQ', v, hv, R, c, K,
    ⟨r ≪≫ (shiftFunctor _ c).mapIso ((directImage p.hom).mapIso e)⟩, ⟨j ≪≫ i.symm⟩, hK,
    hz U fun n => hU ▸ hM' U hoff n, η, hη⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  [Algebra.Smooth k H] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) (P : BorelTorus k H X)

include hH P hE hloc hpull in
/-- **The average of a complex over the jets**, as a universal arrow. -/
theorem exists_jetAveragedComplex {N : ℕ} {M : DerivedCategory (DModule (ambientSmooth ρ N).obj)}
    (hM : holonomicComplexes (ambientSmooth ρ N).obj
      ((isQuasicoherentDModule (ambientSmooth ρ N).obj).ι.mapDerivedCategory.obj M))
    (hoff : ∀ n, IsZeroOn ((homologyFunctor _ n).obj
      ((isQuasicoherentDModule (ambientSmooth ρ N).obj).ι.mapDerivedCategory.obj M))
        (latticeLocus ρ N N).compl)
    (h0 : ¬ IsZero ((jetAverage ρ N).obj
      ((isQuasicoherentDModule (ambientSmooth ρ N).obj).ι.mapDerivedCategory.obj M))) :
    ∃ (Q : Over (Spec (.of k))) (_ : smoothSeparatedFiniteType k Q) (_ : IsProper Q.hom)
      (v : ((Scheme.schemePoints (CommRingCat.of k)).obj Q).obj
        (CommAlgCat.of k (JetAlgebra k H (2 * N)))) (_ : IsImmersion v.left)
      (R : DerivedCategory (DModule (ambientSmooth ρ N).obj))
      (K : HoCrystals (schemePrestack (Q ⨯ ρ.latticeAmbient N k))),
      TStructure.t.bounded R ∧ (∀ n, ρ.IsSatakeModule P N ((homologyFunctor _ n).obj R).obj) ∧
      ¬ IsZero R ∧
      ZeroOver {x | pointRange x ⊆ (latticeLocus ρ N N).compl} ((E (ambientSmooth ρ N)).obj R) ∧
      Nonempty ((crystalPullback (schemeMap (prod.lift
          (familyParameter ρ (JetAlgebra k H (2 * N)) N ≫ v) (ρ.ambientProjection N _)))).obj K ≅
        (crystalPullback (schemeMap (ρ.ambientAction N))).obj ((E (ambientSmooth ρ N)).obj M)) ∧
      ZeroOver (avoiding _ {x | pointRange x ⊆ Set.range
        (prod.lift (familyParameter ρ (JetAlgebra k H (2 * N)) N ≫ v) (ρ.ambientProjection N _) :
          _ ⟶ Q ⨯ ρ.latticeAmbient N k).left}) K ∧
      ZeroOver {x | pointRange x ⊆
        (prod.snd : Q ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹ᵁ (latticeLocus ρ N N).compl} K ∧
      ∃ η : K ⟶ (crystalPullback (schemeMap prod.snd)).obj ((E (ambientSmooth ρ N)).obj R),
        (crystalPullback _).IsUniversalArrowTo η := by
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨d, hd⟩ := exists_smoothOfRelativeDimension_jets (k := k) (H := H) (2 * N)
  have := JetAlgebra.smooth k H (2 * N)
  let S : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨_, smoothSeparatedFiniteType_ambientFamily ρ N (.of k (JetAlgebra k H (2 * N)))⟩
  let a : S ⟶ ambientSmooth ρ N := ObjectProperty.homMk (ρ.ambientAction N)
  let p : S ⟶ ambientSmooth ρ N :=
    ObjectProperty.homMk (ρ.ambientProjection N (JetAlgebra k H (2 * N)))
  let q : S ⟶ algebraSpec k (JetAlgebra k H (2 * N)) :=
    ObjectProperty.homMk (familyParameter ρ (JetAlgebra k H (2 * N)) N)
  have : Smooth a.hom.left := ρ.smooth_ambientAction N
  have h := isIso_familySource_lift (k := k) ρ (JetAlgebra k H (2 * N)) N
  have hqp : prod.lift p.hom q.hom ≫ (Limits.prod.braiding _ _).hom = prod.lift q.hom p.hom :=
    (prod.comp_lift _ _ _).trans (congrArg₂ prod.lift (prod.lift_snd _ _) (prod.lift_fst _ _))
  have : IsIso (prod.lift q.hom p.hom) := hqp ▸ IsIso.comp_isIso' h inferInstance
  have : IsAffine (algebraSpec k (JetAlgebra k H (2 * N))).obj.left :=
    inferInstanceAs (IsAffine (Spec _))
  have : SmoothOfRelativeDimension d (algebraSpec k (JetAlgebra k H (2 * N))).obj.hom := hd
  obtain ⟨Q, hQ, hQ', v, hv, R, c, K, ⟨r⟩, hK⟩ := exists_averagedComplex hE hloc hpull a p q d hM
    (U := (latticeLocus ρ N N).compl) (TopologicalSpace.Opens.ext (congrArg compl
      (preimage_ambientAction_closure_boundedPoints hH P ρ (le_refl N)))) hoff
  have hj : haveI := smooth_of_fullSubcategory S
    jetAverage ρ N = derivedInverseImage a.hom ⋙ directImage p.hom := rfl
  have hj' := Functor.congr_obj hj
    ((isQuasicoherentDModule (ambientSmooth ρ N).obj).ι.mapDerivedCategory.obj M)
  rw [Functor.comp_obj] at hj'
  rw [← hj'] at r
  refine ⟨Q, hQ, hQ', v, hv, R, K, ?_, fun n => ?_, fun h => h0 ?_,
    zeroOver_of_isZeroOn (hE (ambientSmooth ρ N)) (K := R) (U := (latticeLocus ρ N N).compl)
      fun n => ?_, hK⟩
  · exact bounded_of_mapDerivedCategory (TStructure.t.bounded.prop_of_iso r.symm
      ((holonomicComplexes _).le_shift c _ (holonomicComplexes_jetAverage ρ N hM)).1)
  · obtain ⟨j⟩ := nonempty_homology_iso_of_shift r n
    exact .of_iso j.symm (isSatakeModule_homology_jetAverage ρ N hM hH P hoff _)
  · exact (((isQuasicoherentDModule (ambientSmooth ρ N).obj).ι.mapDerivedCategory.map_isZero
      h).of_iso r.symm).of_full_of_faithful_of_isZero (shiftFunctor _ c) _
  · obtain ⟨j⟩ := nonempty_homology_iso_of_shift r n
    exact (isZeroOn_homology_jetAverage ρ N hM hH P hoff _).of_iso j.symm

end SatakeTheory.MainEquivalence
