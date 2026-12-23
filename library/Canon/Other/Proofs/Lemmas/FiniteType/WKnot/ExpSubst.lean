import Canon.Other.Proofs.FiniteType.WKnot.Alexander
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Substituting the exponential into Laurent polynomials

The substitution of the exponential series is a homomorphism of rings.
-/

namespace Canon.FiniteType.WKnot

open LaurentPolynomial

/-- The exponential series of the multiples of the variable, as a monoid homomorphism. -/
noncomputable def expPowers : Multiplicative ℤ →* PowerSeries ℚ where
  toFun k := PowerSeries.rescale ((k.toAdd : ℤ) : ℚ) (PowerSeries.exp ℚ)
  map_one' := by simp
  map_mul' a b := by simp [PowerSeries.exp_mul_exp_eq_exp_add]

/-- `expSubst` as a homomorphism. -/
noncomputable def expSubstHom : LaurentPolynomial ℤ →+* PowerSeries ℚ :=
  (AddMonoidAlgebra.lift ℤ (PowerSeries ℚ) ℤ expPowers).toRingHom

theorem expSubstHom_apply (p : LaurentPolynomial ℤ) : expSubstHom p = expSubst p := by
  rw [expSubstHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_apply, expSubst]
  exact Finset.sum_congr rfl fun n _ => by
    simp [expPowers, Int.cast_smul_eq_zsmul]
    exact zsmul_eq_mul _ _

theorem expSubstHom_T (n : ℤ) :
    expSubstHom (T n) = PowerSeries.rescale (n : ℚ) (PowerSeries.exp ℚ) := by
  show AddMonoidAlgebra.lift ℤ (PowerSeries ℚ) ℤ expPowers (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.lift_single]
  exact one_zsmul _

theorem prod_rescale_exp {ι : Type*} (S : Finset ι) (f : ι → ℚ) :
    ∏ i ∈ S, PowerSeries.rescale (f i) (PowerSeries.exp ℚ) =
      PowerSeries.rescale (∑ i ∈ S, f i) (PowerSeries.exp ℚ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, PowerSeries.exp_mul_exp_eq_exp_add]

end Canon.FiniteType.WKnot
