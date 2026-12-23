import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.PointComparisons
import Canon.Lemmas.InfinityCat.EquivalentOverFibre
import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Resolution.KFlatNerveLocalization

/-!
# Complexes of all D-modules from the K-flat ones

If a comparison, on single complexes with K-flat underlying complexes, is a localisation at
quasi-isomorphisms, then after K-flat resolution it localises all complexes of quasi-coherent
D-modules, compatibly with the comparison.

## Main results

* `DerivedGeometry.exists_isCompatibleLocalization_of_isLocalizationAt`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open Prestack _root_.DerivedGeometry.SmoothCrystals
  SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k]
    {P : ObjectProperty (Over (AlgebraicGeometry.Spec (CommRingCat.of k)))}
  {X : P.FullSubcategory} [X.obj.left.IsSeparated] [Smooth X.obj.hom] [CompactSpace X.obj.left]
  {Y : Prestack k}

/-- **D-modules localise all complexes once they localise the K-flat ones.** -/
theorem exists_isCompatibleLocalization_of_isLocalizationAt
    {Λ : (dModuleOver X).toSSet ⟶ Prestack.DModTensor Y}
    {s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet}
    (hs : s ≫ (operatorFibre (DModuleTuple.proj (P := P)) X).ι = nerveMap (DModuleTuple.single X))
    {l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ Prestack.DMod Y}
    (hlι : l ≫ (Prestack.DMod Y).ι = s ≫ Λ)
    (hl : IsLocalizationAt (nerveEdges ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))) l) :
    ∃ L, IsCompatibleLocalization Λ L := by
  have : Quasicategory (Prestack.DMod Y : SSet.{u + 1}) := quasicategory_qcoh (deRham Y)
  have := quasicategory_dgAlgebra k
  have : InnerFibration (qcohProj (deRham Y)) :=
    (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
      (deRham Y)).isCoCartesianFibration.1
  obtain ⟨R, S, M, r, t, τ, σ, hR, hr, ht, hτ, hσ⟩ := exists_kFlatResolution_inverse X.obj
  have hL : IsLocalizationAt (nerveEdges (qcQuasiIso X.obj)) (nerveMap R ≫ l) :=
    isLocalizationAt_nerveMap_comp_of_zigzag hl R (fromKFlat X.obj) hR (fun _ _ _ hf ↦ hf) t r
      ht hr σ τ hσ hτ
  have h₁ := natEquiv_nerveMap_comp_of_app hl.1 τ hτ
  have h₂ := natEquiv_nerveMap_comp_of_app hl.1 σ hσ
  have heq : AreNaturallyEquivalent (nerveMap (fromKFlat X.obj ⋙ R) ≫ l) l :=
    CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv
      (CobordismGeneral.Localisation.natEquiv_trans h₁
        (CobordismGeneral.Localisation.natEquiv_symm h₂))
  refine ⟨nerveMap R ≫ l, isLocalization_of_isLocalizationAt_mem hL, s, fromKFlat X.obj,
    ⟨fromKFlatIso X.obj⟩, hs, ?_⟩
  rw [← hlι]
  exact heq.comp_fibre_ι

end SatakeTheory.RankOne.DerivedGeometry

end
