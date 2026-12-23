import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ChangeRing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FormalChains

/-!
# Khovanov's matrices over the integers and over any ring

The coefficients of cobordisms over a ring are those over the integers, and so are the matrices of
formal cobordisms with changed coefficients.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology

open BarNatan

variable {R : Type*} [CommRing R]

/-- The coefficient of a cobordism over a ring is that over the integers. -/
theorem cast_cobordismCoeff {S T : Smoothing 0} (f : Cobordism S T)
    (x : S.Circle → KhovanovLabel) (y : T.Circle → KhovanovLabel) :
    ((cobordismCoeff ℤ f x y : ℤ) : R) = cobordismCoeff R f x y := by
  rw [cobordismCoeff, cobordismCoeff, stateValue, stateValue, ← eq_intCast (Int.castRingHom R),
    map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, componentValue, apply_ite (Int.castRingHom R), map_pow, map_zero,
    map_ofNat]

/-- Khovanov's matrix of a formal cobordism with changed coefficients is the integral one, cast. -/
theorem dottedHomMap_changeLocalHom {S T : Smoothing 0}
    (e : LocalHom (localRelations ℤ) S T) (w : (S.Circle → KhovanovLabel) → R)
    (y : T.Circle → KhovanovLabel) :
    dottedHomMap R S T (localToDotted S T (changeLocalHom (Int.castRingHom R) S T e)) w y =
      ∑ x, (dottedHomMap ℤ S T (localToDotted S T e) (Pi.single x 1) y : R) * w x := by
  induction e using Submodule.Quotient.induction_on with | _ z =>
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, LinearMap.add_apply, Pi.add_apply,
      ha, hb, map_add, map_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by
      rw [LinearMap.add_apply, Pi.add_apply, Int.cast_add, add_mul]
  | single f c =>
    have h : (Submodule.Quotient.mk (Finsupp.single f c) : LocalHom (localRelations ℤ) S T) =
        c • localClass (localRelations ℤ) f := by
      rw [localClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single_one]
    rw [h, map_smulₛₗ, changeLocalHom_localClass, map_smul, localToDotted_localClass, map_smul,
      map_smul, localToDotted_localClass, dottedHomMap_localClass, map_smul,
      dottedHomMap_localClass]
    simp [cobordismMap, Matrix.mulVec, dotProduct, Finset.mul_sum, cast_cobordismCoeff, mul_assoc]

end Canon.LinkHomology

end
