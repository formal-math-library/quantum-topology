import Canon.Other.Proofs.Lemmas.Algebra.Adic.SeriesEnd
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalMonodromy
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalSpace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.TensorBaseChange

/-!
# Series in two legs on the square of a module over power series

A series in two legs acts on the tensor square of `V⟦ℏ⟧` by its `ℏ`-adic value, and this is the
extension of the series of its actions on `V ⊗ V`.

## Main results

* `Canon.WeightRepresentation.adicEval_eq_seriesEnd`: the identification.
-/

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

noncomputable section

namespace Canon.WeightRepresentation

open FiniteType FiniteType.KZ EnvelopingPower FormalQuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] endAlgebra endAlgebra_isScalarTower

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {V : Type} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V]
  [FiniteDimensional ℂ V]

/-- An element of the Lie algebra acts on `V⟦ℏ⟧` by the extension of its action. -/
theorem envelopingAction_ofLieModule (hD : D.IsFiniteType) (x : D.lieAlgebra ℂ) :
    ((ofLieModule V hD).baseChangeOne (PowerSeries ℂ)).envelopingAction
        (UniversalEnvelopingAlgebra.ι ℂ x) =
      (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x).baseChange (PowerSeries ℂ) := by
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add a b ha hb =>
    exact ((map_add _ a b).trans (congrArg₂ (· + ·) ha hb)).trans (map_add _ a b).symm
  | tmul f v =>
    refine (envelopingAction_baseChangeOne _ _ f v).trans ?_
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, serreAction_ofLieModule]
    rfl

/-- The value of a series in two legs on the tensor square of `V⟦ℏ⟧` is the extension of the
series of its actions. -/
theorem adicEval_eq_seriesEnd (hD : D.IsFiniteType)
    (π : EnvelopingPower ℂ (D.lieAlgebra ℂ) 2 →ₐ[ℂ] Module.End (PowerSeries ℂ)
      (((ofLieModule V hD).baseChangeOne (PowerSeries ℂ)).space ⊗[PowerSeries ℂ]
        ((ofLieModule V hD).baseChangeOne (PowerSeries ℂ)).space))
    (hπ : ∀ x, π (leg 0 x) =
        rightFactor (N := ((ofLieModule V hD).baseChangeOne (PowerSeries ℂ)).space)
          (((ofLieModule V hD).baseChangeOne (PowerSeries ℂ)).envelopingAction
            (UniversalEnvelopingAlgebra.ι ℂ x)) ∧
      π (leg 1 x) = leftFactor (M := ((ofLieModule V hD).baseChangeOne (PowerSeries ℂ)).space)
          (((ofLieModule V hD).baseChangeOne (PowerSeries ℂ)).envelopingAction
            (UniversalEnvelopingAlgebra.ι ℂ x)))
    (u : PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2)) :
    adicEval π u = (distribBaseChange ℂ (PowerSeries ℂ) V V).conj
      (seriesEnd ℂ _
        (PowerSeries.map (twoPlaceAction (D.lieAlgebra ℂ) V).toRingHom u)) := by
  refine adicEval_eq_conj_seriesEnd π (twoPlaceAction (D.lieAlgebra ℂ) V)
    (distribBaseChange ℂ (PowerSeries ℂ) V V) (fun a => ?_) u
  have ha : a ∈ Algebra.adjoin ℂ (Set.range fun p : Fin 2 × D.lieAlgebra ℂ =>
      leg (k := ℂ) p.1 p.2) := by
    rw [BraidedPair.adjoin_leg]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ hp =>
    obtain ⟨⟨j, x⟩, rfl⟩ := hp
    refine LinearMap.ext fun z => ?_
    obtain ⟨y, rfl⟩ := (distribBaseChange ℂ (PowerSeries ℂ) V V).surjective z
    refine Eq.trans ?_ (congrArg (distribBaseChange ℂ (PowerSeries ℂ) V V) (congrArg
      (LinearMap.baseChange (PowerSeries ℂ) _)
      ((distribBaseChange ℂ (PowerSeries ℂ) V V).symm_apply_apply y))).symm
    refine LinearMap.congr_fun (f := π (leg j x) ∘ₗ
      (distribBaseChange ℂ (PowerSeries ℂ) V V).toLinearMap)
      (g := (distribBaseChange ℂ (PowerSeries ℂ) V V).toLinearMap ∘ₗ
        LinearMap.baseChange (PowerSeries ℂ) _) (baseChange_ext₂ fun v w => ?_) y
    fin_cases j
    · exact (LinearMap.congr_fun (hπ x).1 _).trans (by
        rw [rightFactor_apply, envelopingAction_ofLieModule]
        simp [twoPlaceAction_leg]
        rfl)
    · exact (LinearMap.congr_fun (hπ x).2 _).trans (by
        rw [leftFactor_apply, envelopingAction_ofLieModule]
        simp [twoPlaceAction_leg]
        rfl)
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    have e : ∀ y : PowerSeries ℂ ⊗[ℂ] (V ⊗[ℂ] V), LinearMap.baseChange (PowerSeries ℂ)
        (algebraMap ℂ (Module.End ℂ (V ⊗[ℂ] V)) r) y = PowerSeries.C r • y := fun y => by
      induction y with
      | zero => simp
      | add a b ha hb => rw [map_add, ha, hb, smul_add]
      | tmul f w =>
        rw [LinearMap.baseChange_tmul, Module.algebraMap_end_apply, TensorProduct.smul_tmul',
          ← TensorProduct.smul_tmul, PowerSeries.smul_eq_C_mul, smul_eq_mul]
    refine LinearMap.ext fun z => ?_
    obtain ⟨y, rfl⟩ := (distribBaseChange ℂ (PowerSeries ℂ) V V).surjective z
    refine Eq.trans ?_ (congrArg (distribBaseChange ℂ (PowerSeries ℂ) V V) ((congrArg _
      ((distribBaseChange ℂ (PowerSeries ℂ) V V).symm_apply_apply y)).trans (e y))).symm
    exact ((distribBaseChange ℂ (PowerSeries ℂ) V V).map_smul (PowerSeries.C r) y).symm
  | add a b _ _ ha hb => rw [map_add, ha, hb, map_add, LinearMap.baseChange_add, map_add]
  | mul a b _ _ ha hb =>
    rw [map_mul, ha, hb, map_mul, LinearMap.baseChange_mul]
    exact ((distribBaseChange ℂ (PowerSeries ℂ) V V).conj_comp _ _).symm

end Canon.WeightRepresentation

end
