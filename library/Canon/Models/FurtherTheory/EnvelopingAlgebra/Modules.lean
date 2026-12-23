import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.InitialPoint
import Canon.Lemmas.FurtherTheory.EnvelopingAlgebra.PresentablyStable
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Models.FurtherTheory.SimplicialModules.Generated

/-!
# Modules over a ring form a presentably stable symmetric monoidal infinity-category

## Main results

* `FurtherTheory.exists_isPresentablyStableSymmetricMonoidal_algebraModules`: modules over a
  simplicial commutative algebra.
* `FurtherTheory.exists_isPresentablyStableSymmetricMonoidal_qc_of_isStronglyInitial`: sheaves on a
  prestack with an initial point, and in particular on `Spec k`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.SimplicialModuleTuple DerivedGeometry.FurtherTheory
  FurtherTheory.SimplicialModules

namespace FurtherTheory

variable {k : Type u} [CommRing k]

/-- **Modules over a simplicial commutative algebra are presentable and stable**, and their tensor
product preserves small colimits in each variable. -/
theorem exists_isPresentablyStableSymmetricMonoidal_algebraModules
    (A : SimplicialObject (CommAlgCat.{u} k)) :
    ∃ h : IsSymmetricMonoidal (algebraModulesProj A),
      SymmetricMonoidalInfinityCategory.IsPresentablyStableSymmetricMonoidal.{u}
        ⟨_, algebraModulesProj A, h⟩ := by
  obtain ⟨hqc, e, hl, hz⟩ := exists_isLocalizationAt_member A
  let D : SSet.QCat.{u + 1} := ⟨(underlying (algebraModulesProj A) : SSet.{u + 1}), hqc⟩
  have hj := isLocalizationAt_nerveMap_fibreResolution_comp A hl
  have hA := isSymmetricMonoidal_algebraModulesProj A
  exact ⟨hA, ⟨⟨hqc, (compactlyGenerated_algebraModules A).1.isPresentable⟩, fun T hT =>
    preservesColimitsInEachVariable_algebraModules A hA
      (isCocomplete_totalQuasiIsos_localisation (D := D) hj) hT⟩,
    isStableCategory_totalQuasiIsos_localisation (D := D) hj⟩

/-- **Quasi-coherent sheaves on a prestack with an initial point**, which are the modules over the
algebra of that point, form a presentably stable symmetric monoidal infinity-category. -/
theorem exists_isPresentablyStableSymmetricMonoidal_qc_of_isStronglyInitial (Y : Prestack k)
    {v : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v) :
    ∃ h : IsSymmetricMonoidal (qcProj Y),
      SymmetricMonoidalInfinityCategory.IsPresentablyStableSymmetricMonoidal.{u}
        ⟨_, qcProj Y, h⟩ := by
  obtain ⟨e, he, hp⟩ := exists_isEquivalence_qc_of_isStronglyInitial Y hv
  refine exists_isPresentablyStableSymmetricMonoidal_of_isEquivalence ?_
    (isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) _) he hp
  obtain ⟨A, hA⟩ := nerveEquiv.symm.surjective ((simplicialPointsOf.algebra Y).app _ v)
  rw [← hA]
  exact exists_isPresentablyStableSymmetricMonoidal_algebraModules A

/-- **Quasi-coherent sheaves on `Spec k`**, which are the modules over `k`, form a presentably stable
symmetric monoidal infinity-category. -/
theorem exists_isPresentablyStableSymmetricMonoidal_qc_point (k : Type u) [CommRing k] :
    ∃ h : IsSymmetricMonoidal (qcProj (point k)),
      SymmetricMonoidalInfinityCategory.IsPresentablyStableSymmetricMonoidal.{u}
        ⟨_, qcProj (point k), h⟩ :=
  have ⟨_, hv, _⟩ := exists_isStronglyInitial_point k
  exists_isPresentablyStableSymmetricMonoidal_qc_of_isStronglyInitial (point k) hv

end FurtherTheory
