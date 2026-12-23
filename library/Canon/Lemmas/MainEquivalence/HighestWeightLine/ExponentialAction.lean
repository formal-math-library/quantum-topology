import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Exponential
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.LieAction
import Canon.Lemmas.SatakeTheory.CentreAutomorphism.PointAction

/-!
# The exponential of a nilpotent vector acting on representations over an algebra

Let `ξ` be a vector of the Lie algebra of `G = Spec H` with locally nilpotent invariant derivation,
and `s` an element of an algebra `R` over the base field.  The point `exp (s ξ)` of `G` with values
in `R` acts on `R ⊗ M`, for a representation `M`, by the exponential series of `s ξ`.

## Main results

* `MainEquivalence.pointAct_expCurve`: the statement.
-/

noncomputable section

universe u

open HopfAlgebra WithConv FDComod SatakeTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] (M : FDComod k H)
  (ξ : PointDerivation k H) (hξ : ∀ f, ∃ n, (invariantDerivation k H ξ)^[n] f = 0)

omit [CharZero k] in
/-- The convolution powers of a vector act as the powers of its action. -/
theorem act_pow_toForm (n : ℕ) :
    act (toConv (PointDerivation.toForm k H ξ) ^ n).ofConv M = M.lieAction ξ ^ n :=
  map_pow M.toRightComodule.convAction _ n

/-- **The exponential series**: the action of the point `exp (s ξ)` on a representation. -/
theorem pointAct_expCurve (s : R) {N : ℕ} (hN : M.lieAction ξ ^ N = 0) :
    pointAct ((Polynomial.aeval s).comp (expCurve ξ hξ)).toLinearMap M =
      ∑ n ∈ Finset.range N, s ^ n • ((n.factorial : k)⁻¹ • M.lieAction ξ ^ n).baseChange R := by
  refine ext_one_tmul fun v => ext_evalScalars fun ψ => ?_
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun η => ?_)
  rw [map_sub, sub_eq_zero, evalScalars_pointAct, apply_act]
  have hcoeff : ∀ n, (expCurve ξ hξ (coeffMap M η v)).coeff n =
      (n.factorial : k)⁻¹ * η ((M.lieAction ξ ^ n) v) := fun n => by
    rw [coeff_expCurve, ← apply_act, act_pow_toForm]
  have hdeg : (expCurve ξ hξ (coeffMap M η v)).natDegree < N + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
      rw [hcoeff, pow_eq_zero_of_le hn.le hN, LinearMap.zero_apply, map_zero, mul_zero])
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    Polynomial.aeval_eq_sum_range' hdeg, Finset.sum_range_succ, hcoeff N, hN, LinearMap.zero_apply,
    map_zero, mul_zero, zero_smul, add_zero, LinearMap.sum_apply, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [hcoeff, LinearMap.smul_apply, LinearMap.baseChange_tmul, TensorProduct.smul_tmul',
    evalScalars_tmul, map_smul, smul_eq_mul, mul_one]
  ring

end MainEquivalence

end
