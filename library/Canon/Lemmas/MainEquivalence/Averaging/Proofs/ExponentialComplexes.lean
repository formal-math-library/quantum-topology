import Canon.Lemmas.MainEquivalence.Averaging.Proofs.ExponentialPoints
import Canon.Lemmas.MainEquivalence.Averaging.Proofs.ImmersedCrystals
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AffineComplexes
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.HolonomicModule

/-!
# The exponential on an immersed affine scheme

The pullback of the exponential crystal along a function on a smooth affine scheme is a holonomic
D-module.  If the scheme is irreducible and immersed in a smooth scheme, its extension by zero is
the crystal of a holonomic complex, with fibres different from zero at the rational points.

## Main results

* `SatakeTheory.MainEquivalence.exists_exponentialComplex`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory DerivedGeometry Opposite
  DerivedGeometry.ClassicalPrestack LanglandsTheory.CrystalPoint LanglandsSatake
open ClassicalLanglands hiding schemePrestack
open ClassicalLanglands.ProperComparison (SmoothVariety)
open DerivedGeometry.ClosedSupport (pointRange)
open DerivedGeometry.Prestack (QCoh)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.Kashiwara (avoiding)
open LanglandsStatement (IsExponentialCrystal)
open SatakeTheory.CoarseFunctor.Joint (algebraSpec)
open SatakeTheory.OneLabel (ZeroOver crystalPullback)
open SSet (hoObj)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    DerivedCategory (DModule Y.obj) ⥤ HoCrystals (schemePrestack Y.obj)}
  (hE : ∀ Y, IsCrystalComparison Y (E Y)) (hX : ExtendsReductionPoints E)
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        crystalPullback (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f.hom))))
  {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
  {A : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [IsDomain A]
  {Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : algebraSpec k A ⟶ Y)
  [IsImmersion f.hom.left] (χ : CommAlgCat.of k A)

include hE hX hloc hpull he in
/-- **The exponential along a function** on an immersed affine scheme, extended by zero. -/
theorem exists_exponentialComplex : ∃ M : DerivedCategory (DModule Y.obj),
    holonomicComplexes Y.obj ((isQuasicoherentDModule Y.obj).ι.mapDerivedCategory.obj M) ∧
    (∀ V : Y.obj.left.Opens, f.hom.left ⁻¹ᵁ V = ⊥ → ∀ n, IsZeroOn ((homologyFunctor _ n).obj
      ((isQuasicoherentDModule Y.obj).ι.mapDerivedCategory.obj M)) V) ∧
    (∀ φ : CommAlgCat.of k A ⟶ .of k k, ¬ IsZero ((derivedInverseImage
      ((algSpec (.of k)).map φ.op ≫ f.hom)).obj
        ((isQuasicoherentDModule Y.obj).ι.mapDerivedCategory.obj M))) ∧
    Nonempty ((crystalPullback (ofFunctorMap (coyonedaEquiv.symm f.hom :
      coyoneda.obj (op (CommAlgCat.of k A)) ⟶ (Scheme.schemePoints (.of k)).obj Y.obj))).obj
        ((E Y).obj M) ≅ (crystalPullback (functionMap χ)).obj (hoObj e)) ∧
    ZeroOver (avoiding _ {a | pointRange a ⊆ Set.range f.hom.left}) ((E Y).obj M) := by
  let X := algebraSpec k A
  obtain ⟨χ', hχ⟩ := exists_comp_eq_functionMap χ
  obtain ⟨M₀, hM₀, ⟨i₀⟩⟩ := he.exists_isHolonomicDModule_iso hX X χ'
  have hirr : IrreducibleSpace X.obj.left :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum A))
  obtain ⟨c, hc⟩ := exists_codimension f.hom
  have := hloc Y
  obtain ⟨i⟩ := hpull f
  have := (hE X).isEquivalence
  have hM : holonomicComplexes X.obj ((isQuasicoherentDModule X.obj).ι.mapDerivedCategory.obj
      ((singleFunctor _ 0).obj M₀)) := (holonomicComplexes X.obj).prop_of_iso
        (((isQuasicoherentDModule X.obj).ι.mapDerivedCategorySingleFunctor 0).app M₀).symm
          (ProperComparison.holonomicComplexes_single X.obj hM₀)
  obtain ⟨K, ⟨j₁⟩, ⟨j₂⟩, hK⟩ := exists_immersedCrystal (hE Y) f
    ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)) i hc hM
  have := X.property.2.2
  have := Y.property.2.2
  let X' : SmoothVariety k := ⟨X.obj, X.property⟩
  let Y' : SmoothVariety k := ⟨Y.obj, Y.property⟩
  let f' : X' ⟶ Y' := ObjectProperty.homMk f.hom
  have hM' := (holonomicComplexes X.obj).le_shift (-c) _ hM
  have h₁ : directImage f'.hom = directImage f.hom := rfl
  have h₂ : singleFunctor (isQuasicoherentDModule X.obj).FullSubcategory 0 =
    singleFunctor (DModule X.obj) 0 := rfl
  let j₃ := (eqToIso h₁).app _ ≪≫ j₁.symm
  have hK' := (holonomicComplexes Y.obj).prop_of_iso j₃ (holonomicPreservation.push f' _ hM')
  obtain ⟨j⟩ := nonempty_functionMap_iso hχ f.hom
    (j₂ ≪≫ (E X).mapIso ((eqToIso h₂).app M₀) ≪≫ i₀)
  refine ⟨K, hK', fun V hV n => (isZeroOn_homology_directImage f' hM' hV n).of_iso
      ((homologyFunctor _ n).mapIso j₃), fun φ hφ => ?_, ⟨j⟩, hK⟩
  let g : algebraSpec k k ⟶ Y := ObjectProperty.homMk ((algSpec (.of k)).map φ.op ≫ f.hom)
  obtain ⟨i'⟩ := hpull g
  have := (hE (algebraSpec k k)).isEquivalence
  have := (algebraSpec k k).property.2.2
  have hz := isZero_pullback_of_derivedInverseImage g.hom
    ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)) i' hK'.1 hφ
  exact not_isZero_pullback_point he φ j hz

end SatakeTheory.MainEquivalence

end
