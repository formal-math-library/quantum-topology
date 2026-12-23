/-
The difference equation of the twists.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.TensorStructure

/-!
# The twists solve the abelian difference equations

The inverse of the twist of sign `σ`, moved by one, is a fundamental solution of
`f (s + 1) = R s * f s` for the commutative R-matrix `R` of sign `σ`.

## Main results

* `QuantumGroup.GTL.eventually_twistOp_sub_one`
* `QuantumGroup.GTL.eventually_twistStructure_sub_one`
* `QuantumGroup.GTL.IsStep.tendsto_regStepSolution_ratio`
* `QuantumGroup.GTL.eventually_tendsto_twistStructure_ratio`
-/

noncomputable section

open CategoryTheory Filter Topology
open scoped Matrix.Norms.Operator ModuleCat TensorProduct

namespace QuantumGroup.GTL

open Yangian

universe u v w

/-- **The regularised product is canonical at infinity:** its values at `s + N` and at `s' + N`
are asymptotic, so that only a constant factor is left to a solution of the same equation. -/
theorem IsStep.tendsto_regStepSolution_ratio {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {B L : ℂ → R} {a : R} {F : Finset ℂ} {ω : ℂ} (h : IsStep B L a F)
    (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) {s s' : ℂ} (hs : s ∈ regStepSet F ω)
    (hs' : s' ∈ regStepSet F ω) :
    Tendsto (fun N : ℕ => regStepSolution B ω (-(ω⁻¹ • a)) (s + N) *
      Ring.inverse (regStepSolution B ω (-(ω⁻¹ • a)) (s' + N))) atTop (𝓝 1) := by
  obtain ⟨hA, -, hu⟩ := h.regStepSolution_spec hω hs
  obtain ⟨hA', -, hu'⟩ := h.regStepSolution_spec hω hs'
  set Ψ := regStepSolution B ω (-(ω⁻¹ • a))
  have hv : IsUnit (Ψ s * Ψ s') := hu.mul hu'
  have hlim := hA.mul_const (Ψ s')
  have hc : ContinuousAt Ring.inverse (Ψ s * Ψ s') := by
    obtain ⟨v, hv⟩ := hv
    exact hv ▸ NormedRing.inverse_continuousAt v
  have key := (hc.tendsto.comp hlim).mul (hA'.mul_const (Ψ s))
  rw [mul_comm (Ψ s') (Ψ s), Ring.inverse_mul_cancel _ hv] at key
  refine key.congr' ?_
  filter_upwards [hlim.eventually (Units.isOpen.mem_nhds hv)] with N hN
  obtain ⟨-, e⟩ := h.regStepSolution_eq_prod_mul hω hs N
  obtain ⟨hm, e'⟩ := h.regStepSolution_eq_prod_mul hω hs' N
  have hX := Ring.mul_inverse_cancel _ (h.isUnit_regStepSolution hω hm)
  simp only [Function.comp_apply, Finset.prod_mul_distrib] at hN ⊢
  change Ψ s = _ * Ψ (s + N) at e
  change Ψ s' = _ * Ψ (s' + N) at e'
  change Ψ (s' + N) * Ring.inverse (Ψ (s' + N)) = 1 at hX
  refine hN.mul_left_cancel ?_
  rw [← mul_assoc, Ring.mul_inverse_cancel _ hN, one_mul, e, e']
  linear_combination (-(NormedSpace.exp ((Real.eulerMascheroniConstant : ℂ) • -(ω⁻¹ • a))) *
    (∏ m ∈ Finset.range N, stepSolution B ω (s' + ((m : ℂ) + 1))) *
    (∏ m ∈ Finset.range N, stepSolution B ω (s + ((m : ℂ) + 1))) *
    (∏ m ∈ Finset.range N, NormedSpace.exp (-(((m : ℂ) + 1)⁻¹ • -(ω⁻¹ • a)))) *
    Ψ (s + N)) * hX

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {l : ℕ}
  {c : I → I → LaurentPolynomial ℤ} {σ : Bool}

/-- **The twist at `s - 1` is the twist at `s` times the R-matrix at `s`.** -/
theorem eventually_twistOp_sub_one {V : Type v} [AddCommGroup V] [Module ℂ V]
    [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
    [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) :
    ∀ᶠ s in codiscrete ℂ, twistOp C ħ V W l c σ (s - 1) =
      twistOp C ħ V W l c σ s * rMatrixOp C ħ V W l c σ s := by
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) h σ
  filter_upwards [(tendsto_add_codiscrete (-1)).eventually (regStepSet_mem_codiscrete hω F)]
    with s hs
  have e := hF.regStepSolution_eq hω hs
  rw [RepPair.neg_inv_smul_stepLog, ← sub_eq_add_neg, sub_add_cancel] at e
  have e' : (RepPair.ofModules C ħ V W).twistElt l c σ (s - 1) =
      (RepPair.ofModules C ħ V W).twistElt l c σ s * (RepPair.ofModules C ħ V W).rMatrix l c σ s :=
    e.trans (mul_comm _ _)
  rw [twistOp, twistOp, rMatrixOp, e', Subalgebra.coe_mul, map_mul]

/-- **The twists solve the difference equations of the commutative R-matrices.** -/
theorem eventually_twistStructure_sub_one [DecidableEq I] (hcT : C.IsTCartanInverse l c)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) (V W : ModuleCat.{v} (Yangian C ħ))
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {R : ℂ → Module.End ℂ (V ⊗[ℂ] W)}
    (hR : IsCommutativeRMatrix C ħ l c σ R) :
    ∀ᶠ s in codiscrete ℂ, twistStructure C ħ l c σ V W (s - 1) =
      twistStructure C ħ l c σ V W s * R s := by
  filter_upwards [eventually_twistOp_sub_one (C := C) (V := V) (W := W) (c := c) hω,
    eventually_eq_of_isCommutativeRMatrix hR (isCommutativeRMatrix_rMatrixOp hcT hω)] with s hs hs'
  rw [twistStructure_eq, twistStructure_eq, hs, hs']

/-- **The twists are canonical at infinity:** the quotients of their values at `s + N` and at
`s' + N` tend to the identity as `N → ∞`. -/
theorem eventually_tendsto_twistStructure_ratio (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (V W : ModuleCat.{v} (Yangian C ħ)) [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] :
    ∀ᶠ s in codiscrete ℂ, ∀ᶠ s' in codiscrete ℂ,
      ∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (x : V ⊗[ℂ] W),
        Tendsto (fun N : ℕ => φ ((twistStructure C ħ l c σ V W (s + N) *
          Ring.inverse (twistStructure C ħ l c σ V W (s' + N))) x)) atTop (𝓝 (φ x)) := by
  set π := RepPair.ofModules C ħ V W with hπ
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (π := π) (l := l) (c := c) h σ
  filter_upwards [regStepSet_mem_codiscrete hω F] with s hs
  filter_upwards [regStepSet_mem_codiscrete hω F] with s' hs' φ x
  have key := hF.tendsto_regStepSolution_ratio hω hs hs'
  rw [RepPair.neg_inv_smul_stepLog] at key
  have key' := RepPair.tendsto_linearMap ((φ ∘ₗ LinearMap.applyₗ x) ∘ₗ
    (tensorMatrix V W).symm.toLinearMap) key
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearMap.applyₗ_apply_apply,
    Subalgebra.coe_one, map_one, Module.End.one_apply] at key'
  refine key'.congr fun N => ?_
  have hu := hF.isUnit_regStepSolution hω (hF.regStepSolution_eq_prod_mul hω hs' N).1
  rw [RepPair.neg_inv_smul_stepLog] at hu
  obtain ⟨u, hu⟩ := hu
  let m := (tensorMatrix V W).symm.toAlgHom.comp π.cartan.val
  have e : Ring.inverse (twistStructure C ħ l c σ V W (s' + N)) = m (↑u⁻¹ : π.cartan) := by
    rw [twistStructure_eq]
    refine (congrArg Ring.inverse (show twistOp C ħ V W l c σ (s' + N) =
      (Units.map (m : π.cartan →* Module.End ℂ (V ⊗[ℂ] W)) u : Module.End ℂ (V ⊗[ℂ] W))
        from ?_)).trans (Ring.inverse_unit _)
    exact congrArg m hu.symm
  rw [e, twistStructure_eq, ← hu, Ring.inverse_unit, Subalgebra.coe_mul, map_mul]
  rfl

end QuantumGroup.GTL

end
