import Canon.DerivedGeometry.SimplicialMonoidalPullback
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.FurtherTheory.EnvelopingAlgebra.StableAlgebra
import Canon.Lemmas.FurtherTheory.RelativeTensor.FunctorUnitLaw
import Canon.Lemmas.FurtherTheory.RelativeTensor.StableComparison
import Canon.Lemmas.InfinityCat.Operators.DualisableEquivalence
import Canon.Lemmas.InfinityCat.Stable.ZeroSuspension
import Canon.Lemmas.InfinityCat.UnitObjectExists
import Canon.Lemmas.InfinityTwo.HoVertex
import Canon.Models.FurtherTheory.EnvelopingAlgebra.Modules
import Canon.Models.FurtherTheory.SimplicialModules.PointPerfect
import Canon.Models.FurtherTheory.SimplicialModules.SheavesStable

/-!
# Sheaves on an affine prestack as a tensor product

For a map `f : X ⟶ Y` of affine prestacks, prestacks with an initial point, sheaves on `X` are the
tensor product of sheaves on `X` and sheaves on `Y` over sheaves on `Y`.  Over a nonzero ring `k`
some sheaf on `Spec k` is not zero.

## Main results

* `FurtherTheory.exists_isStableRelativeTensor_qc`
* `FurtherTheory.exists_not_isHomInitial_qc_point`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheory

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- **Sheaves on `X` are their own tensor product with sheaves on `Y`**, for a map `X ⟶ Y` of
prestacks with initial points. -/
theorem exists_isStableRelativeTensor_qc {x : (simplicialPointsOf X : SSet.{u + 1}) _⦋0⦌}
    (hx : IsStronglyInitial x) {y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y) (f : X ⟶ Y) :
    ∃ P, IsStableRelativeTensor.{u} (associativeMonoidal (qcProj Y))
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj Y)) (𝟙 _))
      (T := deltaUnderlying 1 (associativeMonoidal (qcProj X))) P := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨hX, hX'⟩ := exists_isPresentablyStableSymmetricMonoidal_qc_of_isStronglyInitial X hx
  obtain ⟨hY, hY'⟩ := exists_isPresentablyStableSymmetricMonoidal_qc_of_isStronglyInitial Y hy
  obtain ⟨_, hXp⟩ := StableAlgebra.isPresentable hX'
  obtain ⟨_, hYp⟩ := StableAlgebra.isPresentable hY'
  obtain ⟨P, hP⟩ := exists_isRelativeTensor_rightModuleOfFunctor
    (isDeltaMonoidal_associativeMonoidal (qcProj Y))
    (isDeltaMonoidal_associativeMonoidal (qcProj X)) (isMonoidalFunctor_qcMonoidalPullback hq f)
    hYp.1 (fun _ => StableAlgebra.preservesColimitsInEachVariable hY') hXp.1
    (fun _ => StableAlgebra.preservesColimitsInEachVariable hX')
    (preservesSmallColimits_qcMonoidalPullback hq
      (fun L hL A => SimplicialModules.hasColimitsOfShape_modulesOver L hL A)
      (fun L _ _ _ φ => SimplicialModules.exists_baseChange_preservesColimits L φ) f)
  exact ⟨P, hP.isStableRelativeTensor ⟨_, hXp⟩ (StableAlgebra.isStableCategory hX')⟩

/-- **Over a nonzero ring `k` some sheaf on `Spec k` is not zero.** -/
theorem exists_not_isHomInitial_qc_point (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ t : (deltaUnderlying 1 (associativeMonoidal (qcProj (point k))) : SSet.{u + 1}) _⦋0⦌,
      ¬ IsHomInitial _ t := by
  by_contra! h
  obtain ⟨x, -, hx⟩ := DerivedGeometry.FurtherTheory.exists_not_isDualisable_point k
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := isSymmetricMonoidal_qcProj hq (point k)
  obtain ⟨z, hz⟩ := (qcMonoidal hq (point k)).exists_unit_object
  have := isIso_associativeUnderlying (qcProj (point k))
  have := quasicategory_nDelta_one.{u + 1}
  have := (isDeltaMonoidal_associativeMonoidal (qcProj (point k))).isCoCartesianFibration.1
  have := quasicategory_fibre (associativeMonoidal (qcProj (point k))) (NDelta.corolla.{u + 1} 1)
  have hs (a b) := subsingleton_hom_of_isHomInitial (h a) b
  let α := associativeUnderlying (qcProj (point k))
  have hα (y : (underlying (qcProj (point k)) : SSet.{u + 1}) _⦋0⦌) :
      α.app _ ((inv α).app _ y) = y := congrArg (fun φ => φ.app _ y) (IsIso.inv_hom_id α)
  obtain ⟨f⟩ := (h ((inv α).app _ x)).nonempty_edge ((inv α).app _ z)
  obtain ⟨g⟩ := (h ((inv α).app _ z)).nonempty_edge ((inv α).app _ x)
  obtain ⟨e⟩ := nonempty_hoIso_map α ⟨⟨Truncated.HomotopyCategory.homMk f.toTruncated,
    Truncated.HomotopyCategory.homMk g.toTruncated, (hs _ _).elim _ _, (hs _ _).elim _ _⟩⟩
  rw [hα, hα] at e
  exact hx (Operators.isDualisable_of_iso (C := qcMonoidal hq (point k)) e
    (Operators.isDualisable_of_isUnitObject hz))

end FurtherTheory
