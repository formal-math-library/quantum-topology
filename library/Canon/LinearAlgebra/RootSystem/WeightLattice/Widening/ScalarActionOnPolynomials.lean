import Canon.LinearAlgebra.RootSystem.WeightLattice
import Mathlib.RingTheory.Polynomial.Basic


noncomputable section

namespace WeightMultiplicityScalar

open LieModule Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieRingModule.ofAssociativeModule LieModule.ofAssociativeModule

theorem lie_polynomial (x : ℚ) (p : ℚ[X]) : ⁅x, p⁆ = x • p := rfl


theorem weightSpace_id_eq_top_weightMultiplicity_eq_zero :
    weightSpace ℚ[X] ⇑(LinearMap.id : Module.Dual ℚ ℚ) = ⊤ ∧
      weightMultiplicity ℚ ℚ ℚ[X] (LinearMap.id : Module.Dual ℚ ℚ) = 0 ∧
      weightSpace ℚ[X] ⇑(0 : Module.Dual ℚ ℚ) = ⊥ ∧
      weightMultiplicity ℚ ℚ ℚ[X] (0 : Module.Dual ℚ ℚ) = 0 := by
  have htop : weightSpace ℚ[X] ⇑(LinearMap.id : Module.Dual ℚ ℚ) = ⊤ :=
    eq_top_iff.2 fun p _ => (mem_weightSpace _ p).2 fun _ => rfl
  have hbot : weightSpace ℚ[X] ⇑(0 : Module.Dual ℚ ℚ) = ⊥ := by
    refine eq_bot_iff.2 fun p hp => ?_
    have h := (mem_weightSpace _ p).1 hp 1
    rw [lie_polynomial, one_smul, LinearMap.zero_apply, zero_smul] at h
    exact (LieSubmodule.mem_bot p).2 h
  refine ⟨htop, ?_, hbot, ?_⟩
  · refine Module.finrank_of_not_finite fun hf => Polynomial.not_finite (R := ℚ) ?_
    have e : (weightSpace ℚ[X] ⇑(LinearMap.id : Module.Dual ℚ ℚ) : Submodule ℚ ℚ[X]) = ⊤ := by
      rw [htop, LieSubmodule.top_toSubmodule]
    have : Module.Finite ℚ (⊤ : Submodule ℚ ℚ[X]) := by
      rw [← e]
      exact hf
    exact Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl)
  · have : Subsingleton (weightSpace ℚ[X] ⇑(0 : Module.Dual ℚ ℚ)) := by
      rw [hbot]
      infer_instance
    exact Module.finrank_zero_of_subsingleton


theorem not_finite_polynomial : ¬ Module.Finite ℚ ℚ[X] :=
  Polynomial.not_finite (R := ℚ)


theorem weightMultiplicity_pos_of_finite {V : Type} [AddCommGroup V] [Module ℚ V]
    [LieRingModule ℚ V] [LieModule ℚ ℚ V] [Module.Finite ℚ V] (μ : Module.Dual ℚ ℚ)
    (h : weightSpace V μ ≠ ⊥) : 0 < weightMultiplicity ℚ ℚ V μ := by
  rw [weightMultiplicity, Module.finrank_pos_iff_exists_ne_zero]
  by_contra hc
  push Not at hc
  refine h (eq_bot_iff.2 fun v hv => (LieSubmodule.mem_bot v).2 ?_)
  simpa using congrArg Subtype.val (hc ⟨v, hv⟩)

end WeightMultiplicityScalar
