import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.CasimirTensor
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.LegEval

/-!
# Series in two legs of Serre's Lie algebra acting on pairs of weight representations

Serre's Lie algebra acts in two legs on the tensor product of two weight representations at
parameter one, a leg on each factor. On a tensor placed in the two legs this is the action of the
tensor on the pair, exchanging the factors exchanges the legs, and morphisms commute with it.

## Main definitions

* `Canon.WeightRepresentation.pairEnvAction`: the action of two legs.

## Main results

* `Canon.WeightRepresentation.pairEnvAction_placeTwo`
* `Canon.WeightRepresentation.comm_comp_adicEval_pairEnvAction`
* `Canon.WeightRepresentation.isAdicSum_expTerm_pairAction`
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxSynthPendingDepth 3

namespace Canon.WeightRepresentation

open FiniteType EnvelopingPower SerreAlgebra

attribute [local instance] endAlgebra endAlgebra_isScalarTower

universe u v

variable {k : Type u} [Field k] {I : Type} [DecidableEq I] {D : CartanDatum I} {X : Type v}
  [AddCommGroup X] {R : RootDatum D X} (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))

/-- The action of two legs on a tensor product of weight representations, a leg on each factor. -/
def pairEnvAction : EnvelopingPower k (D.lieAlgebra k) 2 →ₐ[k]
    Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space) :=
  EnvelopingPower.lift
    ![rightFactor.toLieHom.comp (lieAction V), leftFactor.toLieHom.comp (lieAction W)]
    fun i j h x y => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl h
      · exact commute_factors _ _
      · exact (commute_factors _ _).symm
      · exact absurd rfl h

/-- The values of the action of two legs. -/
theorem pairEnvAction_leg (x : D.lieAlgebra k) :
    pairEnvAction V W (leg 0 x) = (lieAction V x).rTensor W.space ∧
      pairEnvAction V W (leg 1 x) = (lieAction W x).lTensor V.space :=
  ⟨lift_leg _ _ _ _, lift_leg _ _ _ _⟩

/-- A tensor placed in the two legs acts as the tensor on the pair. -/
theorem pairEnvAction_placeTwo (t : D.lieAlgebra k ⊗[k] D.lieAlgebra k) :
    pairEnvAction V W (placeTwo 0 1 t) = pairAction V W t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha, hc]
  | tmul a c =>
    rw [placeTwo_tmul, map_mul, (pairEnvAction_leg V W a).1, (pairEnvAction_leg V W c).2,
      pairAction_tmul]

/-- Exchanging the factors exchanges the legs. -/
theorem comm_comp_adicEval_pairEnvAction
    (u : PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2)) :
    (TensorProduct.comm (PowerSeries k) V.space W.space).toLinearMap ∘ₗ
        adicEval (pairEnvAction V W) (legMapSeries ![some 1, some 0] u) =
      adicEval (pairEnvAction W V) u ∘ₗ
        (TensorProduct.comm (PowerSeries k) V.space W.space).toLinearMap := by
  refine adicEval_legMapSeries_intertwine _ _ _ _ (fun i x => TensorProduct.ext' fun v w => ?_) u
  fin_cases i <;>
    simp [Finset.sum_filter, Fin.sum_univ_two, pairEnvAction_leg]

variable [CharZero k]

/-- The value of `exp (ℏ t / 2)` is the sum of the exponential of half the action of `t`. -/
theorem isAdicSum_expTerm_pairAction (t : D.lieAlgebra k ⊗[k] D.lieAlgebra k) :
    IsAdicSum (expTerm (PowerSeries.C (algebraMap ℚ k (1 / 2)) • pairAction V W t))
      (adicEval (pairEnvAction V W) (halfExp t)) := by
  intro N m
  obtain ⟨r, hr⟩ := adicSum_spec (k := k)
    (fun n => pairEnvAction V W (PowerSeries.coeff n (halfExp t))) N
  have hterm : ∀ n, pairEnvAction V W (PowerSeries.coeff n (halfExp t)) =
      expTerm (PowerSeries.C (algebraMap ℚ k (1 / 2)) • pairAction V W t) n := fun n => by
    rw [halfExp, PowerSeries.coeff_mk, map_smul, map_pow, endAlgebra_smul, expTerm, smul_pow,
      smul_smul, pairEnvAction_placeTwo]
    congr 1
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
    congr 2
    ring
  refine ⟨r m, ?_⟩
  rw [← adicEval_apply] at hr
  simp only [hterm] at hr
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun hr m

end Canon.WeightRepresentation

end
