import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.DirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.TransferData
import Canon.Lemmas.ClassicalLanglands.SixOperations.SmoothRelativeShift
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.BaseChangeClosedInputs.Vanishing

/-!
# Degrees along closed immersions, smooth maps and open immersions

Direct image along a closed immersion keeps the degrees in which a complex bounded above has
cohomology, the extraordinary inverse image of a module along a map smooth of relative dimension
`d` lives in degree `-d`, and along an open immersion a vanishing cohomology of `j^!` means that
the cohomology vanishes on the open.

## Main results

* `LanglandsSatake.isZero_homology_directImage_of_isClosedImmersion`
* `LanglandsSatake.isZero_homology_shriekPullback_single_of_smooth`
* `LanglandsSatake.isZero_restrict_homology_of_shriekPullback`
-/

noncomputable section

universe w w' w₁ u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands DerivedCategory TopologicalSpace

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- Direct image along a closed immersion keeps the degrees of the cohomology of complexes bounded
above. -/
theorem isZero_homology_directImage_of_isClosedImmersion [IsClosedImmersion f.left]
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hK : (TStructure.t (C := SheafOfModules.{u} (differentialOperatorSheaf X))).minus K) {i : ℤ}
    (h : IsZero ((homologyFunctor _ i).obj K)) :
    IsZero ((homologyFunctor _ i).obj ((directImage f).obj K)) := by
  have hf : Topology.IsClosedEmbedding f.left.base := f.left.isClosedEmbedding
  have hflat := isStalkFlat_transferBimoduleLeft_of_isClosedImmersion f
  obtain ⟨_, _⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  exact ((transferBimoduleLeft f).embeddingImage.map_isZero h).of_iso
    ((homologyFunctor _ i).mapIso ((directImageIsoEmbeddingImage f hf hflat).app ⟨K, hK⟩) ≪≫
      ((transferBimoduleLeft f).embeddingImage.mapDerivedHomologyIso i).app K)

/-- **The extraordinary inverse image of a module along a smooth map of relative dimension `d` is
in degree `-d`.** -/
theorem isZero_homology_shriekPullback_single_of_smooth [Smooth f.left] (d : ℕ)
    [SmoothOfRelativeDimension d f.left] [QuasiCompact X.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) {i : ℤ} (h : i ≠ -d) :
    IsZero ((homologyFunctor _ i).obj
      ((shriekPullback f).obj ((singleFunctor _ 0).obj M))) := by
  refine (isZero_homology_derivedInverseImage_single f M (n := 0) (i := i + d) (by omega)).of_iso ?_
  exact (homologyFunctor _ i).mapIso ((shriekPullbackSmoothIso f d).app _) ≪≫
    ((homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).shiftIso (d : ℤ) i
      (i + d) (by omega)).app _

/-- **Where the cohomology of `j^!` vanishes so does the cohomology**, for an open immersion `j`
and a complex bounded above. -/
theorem isZero_restrict_homology_of_shriekPullback [IsOpenImmersion f.left] [QuasiCompact X.hom]
    [HasDerivedCategory.{w₁}
      (SheafOfModules.{u} (restrictSheafRing f.left.opensRange (differentialOperatorSheaf Y)))]
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hK : (TStructure.t (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).minus K) {i : ℤ}
    (h : IsZero ((homologyFunctor _ i).obj ((shriekPullback f).obj K))) :
    IsZero ((restrictModules f.left.opensRange (differentialOperatorSheaf Y)).obj
      ((homologyFunctor _ i).obj K)) := by
  have : SmoothOfRelativeDimension 0 f.left := inferInstance
  have : Smooth f.left := SmoothOfRelativeDimension.smooth 0 f.left
  let T := (transferBimodule f).sheafTensorOnSheaves
  have := preservesFiniteLimits_transferPullback f
  have := preservesFiniteColimits_transferPullback f
  let M := (homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf Y)) i).obj K
  have hM : IsZero (T.obj M) := h.of_iso
    (((homologyFunctor _ i).mapIso ((shriekPullbackSmoothIso f 0).app K ≪≫
      (shiftFunctorZero (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) ℤ).app
          _ ≪≫
      ((isStalkFlat_transferBimodule f).derivedTensorIsoOfFlat (constantsHom Y)).app ⟨K, hK⟩)) ≪≫
      (T.mapDerivedHomologyIso i).app K).symm
  have hres := isZero_restrict_of_isZero_derivedInverseImage f i
    (inferInstanceAs (((singleFunctor _ i).obj M).IsLE i))
    (((singleFunctor _ i).map_isZero hM).of_iso ((derivedInverseImageSingleIso f i).app M))
  let R := restrictModules f.left.opensRange (differentialOperatorSheaf Y)
  exact ((homologyFunctor _ i).map_isZero hres).of_iso
    ((((singleFunctorCompHomologyFunctorIso _ i).app (R.obj M)).symm) ≪≫
      (homologyFunctor _ i).mapIso ((R.mapDerivedCategorySingleFunctor i).app M).symm)

end SatakePackage.LanglandsSatake

end
