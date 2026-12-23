import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftConcentration
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.LocalForm

/-!
# The lift of a module on a section chart

On a chart, a closed subvariety `i : X ⟶ V` of an open of `Z` smooth of relative dimension `d`
over `B`, the sections of `q^! M` with support are `i_* p^! M`, `p = q|_X`. Hence their cohomology
in degree `-d`, the lift of `M`, is there the module `i_* p^* M`.

## Main results

* `LanglandsSatake.nonempty_pull_homology_sectionsSupport_iso`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)
  {Z B : SmoothVariety k} (q : Z ⟶ B) (D : Z.obj.left.Opens)
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u}
    (restrictSheafRing D (differentialOperatorSheaf Z.obj)))]
  {J : DerivedCategory (SheafOfModules.{u}
      (restrictSheafRing D (differentialOperatorSheaf Z.obj))) ⥤
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))}
  (adjJ : (restrictModules D (differentialOperatorSheaf Z.obj)).mapDerivedCategory ⊣ J)
  (W : B.obj.left.Opens) {M : SheafOfModules.{u} (differentialOperatorSheaf B.obj)}
  (hM : holonomicComplexes B.obj ((singleFunctor _ 0).obj M))
  (hW : IsZero ((restrictModules W (differentialOperatorSheaf B.obj)).obj M))
  {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))}
  (a : A ⟶ (shriekPullback q.hom).obj ((singleFunctor _ 0).obj M))
  (δ : J.obj ((restrictModules D (differentialOperatorSheaf Z.obj)).mapDerivedCategory.obj
      ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj M))) ⟶ A⟦(1 : ℤ)⟧)
  (hΔ : Triangle.mk a (adjJ.unit.app _) δ ∈ distTriang _)
  (hA : supportOutside D (differentialOperatorSheaf Z.obj) A)

include P I hM hW hΔ hA in
/-- **The lift on a chart.** The cohomology in degree `-d` of the sections of `q^! M` with support
is, over the chart, the direct image of the inverse image of `M`. -/
theorem nonempty_pull_homology_sectionsSupport_iso {X : SmoothVariety k} (V : Z.obj.left.Opens)
    (i : X ⟶ restrictOpen Z V) [IsClosedImmersion (toSchemeHom i)]
    (hrange : ∀ p : (restrictOpen Z V).obj.left, V.ι p ∈ D ∨ p ∈ Set.range (toSchemeHom i))
    (hover : ∀ x, toSchemeHom (i ≫ openInclusion Z V) x ∈ D →
      toSchemeHom ((i ≫ openInclusion Z V) ≫ q) x ∈ W) (d : ℕ)
    [SmoothOfRelativeDimension d ((i ≫ openInclusion Z V) ≫ q).hom.left] :
    Nonempty ((shriekPullback (openInclusion Z V).hom).obj
        ((singleFunctor _ 0).obj ((homologyFunctor _ (-d : ℤ)).obj A)) ≅
      (directImage i.hom).obj ((singleFunctor _ 0).obj
        ((transferBimodule ((i ≫ openInclusion Z V) ≫ q).hom).sheafTensorOnSheaves.obj M))) := by
  obtain ⟨e⟩ := nonempty_pull_sectionsSupport_iso P I q D adjJ W hM hW a δ hΔ hA V i hrange hover
  let p := (i ≫ openInclusion Z V) ≫ q
  have := X.property.1
  have := X.property.2.2
  have := B.property.1
  have : Smooth p.hom.left := SmoothOfRelativeDimension.smooth d p.hom.left
  let A' : Hol.{w} Z := ⟨A, holonomicComplexes_of_distTriang_unit D adjJ a δ hΔ (P.pull q _ hM)⟩
  obtain ⟨c⟩ := nonempty_restrict_homology_iso_of_localForm (P := P) V i A'
    ((P.holPull p).obj ⟨_, hM⟩) ((holonomicComplexes _).fullyFaithfulι.preimageIso e) (-d : ℤ)
  exact ⟨c ≪≫ (directImage i.hom).mapIso ((singleFunctor _ 0).mapIso
    ((homologyFunctor _ (-d : ℤ)).mapIso
        ((shriekPullbackSmoothIso p.hom d).app ((singleFunctor _ 0).obj M)) ≪≫
      ((homologyFunctor _ 0).shiftIso (d : ℤ) (-d) 0 (by omega)).app _ ≪≫
      (homologyFunctor _ 0).mapIso ((derivedInverseImageSingleIso p.hom 0).app M) ≪≫
        (singleFunctorCompHomologyFunctorIso _ 0).app _))⟩

end SatakePackage.LanglandsSatake

end
