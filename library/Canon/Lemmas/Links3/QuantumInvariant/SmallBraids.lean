/-
Enhanced Yang–Baxter operators on a line, and the traces of the smallest braids.
-/
import Canon.Lemmas.YangBaxter.Values
import Canon.RepresentationTheory.QuantumGroup.YangBaxter

/-!
# The smallest braids of an enhanced Yang–Baxter operator

For an enhanced Yang–Baxter operator `(R, μ, a, b)` over a field, the trace of the operator of a
braid after the tensor power of `μ`, for the trivial braid and for the generator on two strands and
its inverse.  On a line the scalars `a` and `b` may be any two units.

## Main results

* `EnhancedYangBaxterOperator.partialTrace_eq_partialTraceRight`: the two partial traces agree.
* `EnhancedYangBaxterOperator.trace_braidRepresentation_one`: the trivial braid.
* `EnhancedYangBaxterOperator.trace_braidRepresentation_σ`: the generator on two strands.
* `EnhancedYangBaxterOperator.exists_line`: the operators on a line.
-/

open TensorProduct

noncomputable section

namespace EnhancedYangBaxterOperator

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The partial trace of an endomorphism of `V ⊗ V` is that of the Yang–Baxter link invariants. -/
theorem partialTrace_eq_partialTraceRight :
    LinearMap.partialTrace K V V = YangBaxter.partialTraceRight K V V := by
  refine YangBaxter.end_tensor_hom_ext fun f g => ?_
  have h : TensorProduct.map f g = homTensorHomEquiv K V V V V (f ⊗ₜ g) := by simp
  rw [YangBaxter.partialTraceRight_map, h, LinearMap.partialTrace]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- If the partial trace of `X (id ⊗ μ)` is the scalar `c`, the trace of `X (μ ⊗ μ)` is
`c Tr μ`. -/
theorem trace_mul_map_of_partialTrace {X : Module.End K (V ⊗[K] V)} {μ : Module.End K V} {c : K}
    (h : LinearMap.partialTrace K V V (X * μ.lTensor V) = c • 1) :
    LinearMap.trace K (V ⊗[K] V) (X * TensorProduct.map μ μ) = c * LinearMap.trace K V μ := by
  have h1 : X * TensorProduct.map μ μ = X * μ.lTensor V * μ.rTensor V := by
    rw [mul_assoc, Module.End.mul_eq_comp (μ.lTensor V), LinearMap.lTensor_comp_rTensor]
  rw [h1, ← YangBaxter.trace_partialTraceRight, YangBaxter.partialTraceRight_mul_rTensor,
    ← partialTrace_eq_partialTraceRight, h, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]

variable (S : EnhancedYangBaxterOperator K V)

/-- The trace of the trivial braid on `n` strands is the `n`-th power of the trace of `μ`. -/
theorem trace_braidRepresentation_one (n : ℕ) :
    LinearMap.trace K (⨂[K]^n V) ((S.braidRepresentation n 1).toLinearMap ∘ₗ
        PiTensorProduct.map fun _ => S.μ.toLinearMap) =
      LinearMap.trace K V S.μ.toLinearMap ^ n := by
  rw [map_one]
  exact YangBaxter.trace_piTensorProduct_map _ n

/-- The trace of the generator on two strands is `a b Tr μ`, and that of its inverse
`a⁻¹ b Tr μ`. -/
theorem trace_braidRepresentation_σ :
    LinearMap.trace K (⨂[K]^2 V)
        ((S.braidRepresentation 2 (Braid.BraidGroup.σ (n := 2) 0)).toLinearMap ∘ₗ
          PiTensorProduct.map fun _ => S.μ.toLinearMap) =
        ((S.a * S.b : Kˣ) : K) * LinearMap.trace K V S.μ.toLinearMap ∧
      LinearMap.trace K (⨂[K]^2 V)
        ((S.braidRepresentation 2 (Braid.BraidGroup.σ (n := 2) 0)⁻¹).toLinearMap ∘ₗ
          PiTensorProduct.map fun _ => S.μ.toLinearMap) =
        ((S.a⁻¹ * S.b : Kˣ) : K) * LinearMap.trace K V S.μ.toLinearMap := by
  have h1 : (S.braidRepresentation 2 (Braid.BraidGroup.σ (n := 2) 0)).toLinearMap =
      (YangBaxter.pairEquiv K V).conj S.R.toLinearMap := by
    rw [← YangBaxter.adjacentSite_two, braidRepresentation, MonoidHom.comp_apply,
      Braid.BraidGroup.lift_σ]
    rfl
  have h2 : (S.braidRepresentation 2 (Braid.BraidGroup.σ (n := 2) 0)⁻¹).toLinearMap =
      (YangBaxter.pairEquiv K V).conj S.R.symm.toLinearMap := by
    rw [← YangBaxter.adjacentSite_two, map_inv, braidRepresentation, MonoidHom.comp_apply,
      Braid.BraidGroup.lift_σ]
    rfl
  rw [h1, h2, ← YangBaxter.pairEquiv_conj_map_map, ← LinearEquiv.conj_comp, ← LinearEquiv.conj_comp,
    LinearMap.trace_conj', LinearMap.trace_conj']
  exact ⟨trace_mul_map_of_partialTrace S.partialTrace_R,
    trace_mul_map_of_partialTrace S.partialTrace_R_symm⟩

/-- **Lines.**  On a line the operators `r` and `m` form an enhanced Yang–Baxter operator, whose
scalars `a = r` and `b = m` are any two units. -/
theorem exists_line (r m : Kˣ) : ∃ S : EnhancedYangBaxterOperator K K,
    S.μ.toLinearMap = (m : K) • 1 ∧ S.a = r ∧ S.b = m := by
  have h1 : ∀ u : Kˣ, (LinearEquiv.smulOfUnit u : K ⊗[K] K ≃ₗ[K] K ⊗[K] K).toLinearMap =
      (u : K) • 1 := fun _ => rfl
  have h2 : (LinearEquiv.smulOfUnit m : K ≃ₗ[K] K).toLinearMap = (m : K) • 1 := rfl
  have h3 : ∀ u : Kˣ, LinearMap.partialTrace K K K
      ((u : K) • 1 * ((m : K) • 1 : Module.End K K).lTensor K) = ((u * m : Kˣ) : K) • 1 := by
    intro u
    rw [LinearMap.lTensor_smul, smul_mul_smul_comm, map_smul, one_mul,
      partialTrace_eq_partialTraceRight, YangBaxter.partialTraceRight_lTensor, LinearMap.trace_one,
      Module.finrank_self, Nat.cast_one, one_smul, Units.val_mul]
    rfl
  refine ⟨⟨LinearEquiv.smulOfUnit r, LinearEquiv.smulOfUnit m, r, m, ?_, ?_, ?_, ?_, inferInstance⟩,
    h2, rfl, rfl⟩
  · rw [h1]
    ext
    simp
  · rw [h1, h2]
    exact (Commute.one_left _).smul_left _
  · rw [h1, h2, h3]
  · have h4 : (LinearEquiv.smulOfUnit r : K ⊗[K] K ≃ₗ[K] K ⊗[K] K).symm.toLinearMap =
        ((r⁻¹ : Kˣ) : K) • 1 := rfl
    rw [h4, h2, h3]

end EnhancedYangBaxterOperator

end
