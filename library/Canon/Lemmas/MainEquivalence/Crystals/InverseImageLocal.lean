import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImage
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Maps of modules over the operators are local

Inverse images of modules over the differential operators are linear over the ground field, and a
map of such modules is determined by its inverse images on an open cover by principal open sets.

## Main results

* `DerivedGeometry.SmoothCrystals.linear_inverseImage`: the inverse image is a linear functor.
* `DerivedGeometry.SmoothCrystals.eq_of_inverseImage_map_eq`: maps are determined locally.
-/

noncomputable section

universe u

open TensorProduct

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- **The inverse image is linear** over the ground field. -/
instance linear_inverseImage {S : Type u} [CommRing S] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] : (inverseImage k R S).Linear k where
  map_smul {M N} u c := ModuleCat.hom_ext (LinearMap.ext fun x => by
    have hu (m : M) : functionsMap (c • u) m = algebraMap k R c • functionsMap u m := by
      refine (congrArg (· • u.hom m) ?_ : algebraMap k (differentialOperators k R) c • u.hom m = _)
      exact (mulOperator.commutes c).symm
    have key : LinearMap.lTensor S (functionsMap (c • u)) (toTensor M x) =
        algebraMap k S c • LinearMap.lTensor S (functionsMap u) (toTensor M x) := by
      induction toTensor M x using TensorProduct.induction_on with
      | zero => simp only [map_zero, smul_zero]
      | add y z hy hz => simp only [map_add, hy, hz, smul_add]
      | tmul a m =>
        rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hu, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul', algebraMap_smul, algebraMap_smul]
    refine key.trans ((inducedAction_mulOperator N (mulOperator_smul N) _ _).symm.trans ?_)
    rw [mulOperator.commutes]
    rfl)

/-- **Maps of modules over the operators are determined on an open cover.** -/
theorem eq_of_inverseImage_map_eq {s : Set R} (hs : Ideal.span s = ⊤) (S : s → Type u)
    [∀ g, CommRing (S g)] [∀ g, Algebra k (S g)] [∀ g, Algebra R (S g)]
    [∀ g, IsScalarTower k R (S g)] [∀ g, IsLocalization.Away g.1 (S g)]
    {M N : ModuleCat.{u} (differentialOperators k R)} {u v : M ⟶ N}
    (h : ∀ g, (inverseImage k R (S g)).map u = (inverseImage k R (S g)).map v) : u = v := by
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  refine Module.eq_of_isLocalized_span s hs (fun g => S g ⊗[R] N)
    (fun g => TensorProduct.mk R (S g) N 1) _ _ fun g => ?_
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (h g))
    (show (inverseImage k R (S g)).obj M from (1 : S g) ⊗ₜ[R] m)

end DerivedGeometry.SmoothCrystals

end
