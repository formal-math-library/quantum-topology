import Canon.DerivedGeometry.DeRham
import Canon.InfinityCat.Localization
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DeRhamLine.FinitePointSections
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylQuasiIso
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.EquivalentOverFibre
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.LocalizationDeformation

/-!
# D-modules on the line from resolutions by modules with connection

A functor that resolves complexes of Weyl modules by modules with connection on the line keeps
quasi-isomorphisms.  The D-modules of the resolutions are those of the complexes.

## Main results

* `SatakeTheory.DeRhamLine.isQuasiIso_single_map_resolution`;
* `SatakeTheory.DeRhamLine.areNaturallyEquivalentOver_resolution`.
-/

noncomputable section

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry DerivedGeometry.DeRhamLine
  DerivedGeometry.Prestack CobordismGeneral.Localisation

namespace SatakeTheory.DeRhamLine

variable {k : Type u} [Field k]
  {R : ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ ⥤ ConnectionModule (lineDerivation k)}
  (τ : R ⋙ toWeylComplex k ⟶ 𝟭 _) (hτ : ∀ K, QuasiIso (τ.app K))

include hτ

/-- A functorial resolution by modules with connection keeps quasi-isomorphisms. -/
theorem isQuasiIso_single_map_resolution
    {K K' : ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ} (f : K ⟶ K') (hf : QuasiIso f) :
    ModuleTuple.IsQuasiIso ((ConnectionModule.single (lineDerivation k)).map (R.map f)).1.1 := by
  rw [isQuasiIso_single_map_iff]
  have := hτ K
  have := hτ K'
  have h : QuasiIso ((toWeylComplex k).map (R.map f) ≫ τ.app K') := by
    rw [show (toWeylComplex k).map (R.map f) ≫ τ.app K' = τ.app K ≫ f from τ.naturality f]
    infer_instance
  exact quasiIso_of_comp_right _ (τ.app K')

variable [CharZero k]
  {Λ : nerve (ConnectionTuples (lineDerivation k)) ⟶ DModTensor (linePrestack k)}
  {L : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶ DMod (linePrestack k)}

/-- **A functor on modules with connection, on resolutions of complexes of Weyl modules.** -/
theorem areNaturallyEquivalentOver_resolution
    (hL : InfinityCat.IsLocalization L {e | QuasiIso (show ComposableArrows
      (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) 1 from e).hom})
    (hLs : AreNaturallyEquivalentOver (qcohProj (deRham (linePrestack k)))
      (nerveMap (toWeylComplex k) ≫ L ≫ (DMod (linePrestack k)).ι)
      (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ Λ)) :
    AreNaturallyEquivalentOver (qcohProj (deRham (linePrestack k)))
      (nerveMap (R ⋙ ConnectionModule.single (lineDerivation k)) ≫ Λ)
      (L ≫ (DMod (linePrestack k)).ι) := by
  have := hL.1
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (qcohProj (deRham (linePrestack k))) :=
    (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) _).isCoCartesianFibration
  have := hq.1
  have h₁ := (areNaturallyEquivalent_of_natEquiv (natEquiv_nerveMap_comp_of_app
    (T := HomologicalComplex.quasiIso _ _) (isLocalizationAt_mem_of_isLocalization hL).1 τ
      hτ)).comp_fibre_ι
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap R) hLs
  exact CatTransfer.areNaturallyEquivalentOver_trans hq
    (CatTransfer.areNaturallyEquivalentOver_symm hq h₂) h₁

end SatakeTheory.DeRhamLine
