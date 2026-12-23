import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.DerivedGeometry.IntegralTransform
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.DualWords.CutMaps
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.InfinityCat.ExteriorProduct.Cocontinuous

/-!
# Exterior products of sheaves are balanced and preserve colimits in each variable

The underlying functor of monoidal pullback is pullback of sheaves.  So when pullback preserves
small colimits and the sheaves on the fibre product are presentably symmetric monoidal, every
exterior product on a fibre product is balanced and cocontinuous in each variable.

## Main results

* `DerivedGeometry.Prestack.preservesSmallColimits_fibreMap_monoidalPullback`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Over the corolla monoidal pullback is pullback of sheaves. -/
theorem fibreMap_monoidalPullback_associativeUnderlying {X Y : Prestack k} (f : X ⟶ Y) :
    fibreMap (monoidalPullback f) (monoidalPullback_proj f) (NDelta.corolla.{u + 1} 1) ≫
        associativeUnderlying (qcohProj X) =
      associativeUnderlying (qcohProj Y) ≫ underlyingPullback f := by
  refine (cancel_mono (QCoh X).ι).1 ?_
  simp only [associativeUnderlying, underlyingPullback, fibreMap, Category.assoc,
    Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  rw [monoidalPullback_fst]

/-- When pullback of sheaves preserves small colimits, so does the underlying functor of
monoidal pullback. -/
theorem preservesSmallColimits_fibreMap_monoidalPullback [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y : Prestack k} (f : X ⟶ Y)
    (hf : PreservesSmallColimits.{u} (underlyingPullback f)) :
    PreservesSmallColimits.{u}
      (fibreMap (monoidalPullback f) (monoidalPullback_proj f) (NDelta.corolla.{u + 1} 1)) := by
  have := isSymmetricMonoidal_qcohProj hq X
  have := isSymmetricMonoidal_qcohProj hq Y
  have := (isDeltaMonoidal_associativeMonoidal (qcohProj X)).isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal (qcohProj Y)).isCoCartesianFibration.1
  have := isIso_associativeUnderlying (qcohProj X)
  have := isIso_associativeUnderlying (qcohProj Y)
  rw [← Category.comp_id (fibreMap _ _ _), ← IsIso.hom_inv_id (associativeUnderlying (qcohProj X)),
    ← Category.assoc, fibreMap_monoidalPullback_associativeUnderlying, Category.assoc]
  exact PresentableObj.preservesSmallColimits_comp
    (isEquivalence_of_isIso (associativeUnderlying (qcohProj Y))).preservesSmallColimits
    (PresentableObj.preservesSmallColimits_comp hf
      (isEquivalence_of_isIso (inv (associativeUnderlying (qcohProj X)))).preservesSmallColimits)

end SatakeTheory.RankOne.DerivedGeometry.Prestack
