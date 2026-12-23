import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.Maschke
import Canon.Lemmas.StatementNotions.AzumayaFibre.Basic

/-!
# Higman's criterion for Hopf algebras

A finite-dimensional Hopf algebra over a field acts on an algebra through an algebra map to it.  Let
`W` be a representation whose action map from the free module on `W` has a linear section.  Then
some operator on `W` has average one under a nonzero left integral.

See more: Larson–Sweedler, *An associative orthogonal bilinear form for Hopf algebras*.

## Main results

* `StatementNotions.exists_innerAct_eq_one`: Higman's criterion.
-/

open TensorProduct Coalgebra HopfAlgebra

noncomputable section

namespace StatementNotions

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- A nonzero left integral has dual bases: `∑ λ(S(t₂) h) t₁ = h` for some linear form `λ`. -/
theorem exists_sum_smul_eq [Module.Finite k H] {t : H} (ht0 : t ≠ 0)
    (ht : Hopf.IsLeftIntegral k t) : ∃ l : H →ₗ[k] k, ∀ h,
      ∑ i ∈ (ℛ k t).index, l (antipode k ((ℛ k t).right i) * h) • (ℛ k t).left i = h := by
  obtain ⟨ψ, hψ0, hψ⟩ := Hopf.exists_isLeftIntegralOn_ne_zero k H
  have hc := hψ.apply_isLeftIntegral_ne_zero hψ0 ht ht0
  let e := LinearEquiv.ofBijective (antipode k) (Hopf.antipode_bijective k H)
  let l : H →ₗ[k] k := (ψ t)⁻¹ • ψ ∘ₗ e.symm.toLinearMap
  have h1 : ∑ i ∈ (ℛ k t).index, l (antipode k ((ℛ k t).right i)) • (ℛ k t).left i = 1 := by
    have h := hψ.sum_comul _ _ _ (ℛ k t).eq
    have hl (x : H) : l (antipode k x) = (ψ t)⁻¹ * ψ x :=
      congrArg (fun y => (ψ t)⁻¹ * ψ y) (e.symm_apply_apply x)
    simp only [hl, mul_smul]
    rw [← Finset.smul_sum, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨l, fun h => ?_⟩
  have h2 := congrArg (fun z => TensorProduct.rid k H (l.lTensor H z))
    (Hopf.tmul_one_mul_lTensor_antipode_comul ht h)
  simp only [← (ℛ k t).eq, map_sum, LinearMap.lTensor_tmul, Finset.mul_sum, Finset.sum_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.rid_tmul] at h2
  rw [← h2]
  simp only [← mul_smul_comm]
  rw [← Finset.mul_sum, h1, mul_one]

/-- **Higman's criterion**: a section of the action that is linear over the Hopf algebra gives an
operator with average one. -/
theorem exists_innerAct_eq_one [Module.Finite k H] {W : Type*} [AddCommGroup W] [Module k W]
    (φ : H →ₐ[k] Module.End k W) {t : H} (ht0 : t ≠ 0) (ht : Hopf.IsLeftIntegral k t)
    (s : W →ₗ[k] H ⊗[k] W) (hs : ∀ h w, s (φ h w) = (LinearMap.mulLeft k h).rTensor W (s w))
    (hs1 : ∀ w, TensorProduct.lift φ.toLinearMap (s w) = w) :
    ∃ f : Module.End k W, innerAct φ t f = 1 := by
  obtain ⟨l, hl⟩ := exists_sum_smul_eq ht0 ht
  refine ⟨(TensorProduct.lid k W).toLinearMap ∘ₗ l.rTensor W ∘ₗ s, LinearMap.ext fun w => ?_⟩
  rw [innerAct_apply φ (ℛ k t).eq, LinearMap.sum_apply]
  refine Eq.trans ?_ (hs1 w)
  simp only [Module.End.mul_apply, LinearMap.comp_apply, hs]
  induction s w using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, Finset.sum_add_distrib, hy, hz]
  | tmul h v =>
    have e := congrArg (fun x => φ x v) (hl h)
    simpa using e

end StatementNotions

end
