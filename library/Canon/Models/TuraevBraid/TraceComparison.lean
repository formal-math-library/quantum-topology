import Canon.Models.TuraevBraid.PartialTrace

namespace TuraevBraid

open TensorProduct

section Comparison

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The iterated partial trace `Tr₁ ∘ Tr₂ ∘ ⋯ ∘ Trₙ : End(V^{⊗n}) → End(V^{⊗0})`, each `Tr_{k+1}`
(`TensorPower.partialTrace k`) tracing out the last tensor factor. -/
noncomputable def iteratedPartialTrace :
    (n : ℕ) → Module.End K (⨂[K]^n V) →ₗ[K] Module.End K (⨂[K]^0 V)
  | 0 => LinearMap.id
  | k + 1 => iteratedPartialTrace k ∘ₗ TensorPower.partialTrace k

/-- The iterated partial traces keep the trace: `Tr(Tr₁(⋯ Trₙ(f) ⋯)) = Tr(f)`. -/
theorem trace_iteratedPartialTrace (n : ℕ) (f : Module.End K (⨂[K]^n V)) :
    LinearMap.trace K (⨂[K]^0 V) (iteratedPartialTrace n f) = LinearMap.trace K (⨂[K]^n V) f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [TuraevBraid.trace_eq_trace_tensorPower_partialTrace k f, ← ih]
    rfl

omit [FiniteDimensional K V] in
/-- On `V^{⊗0}`, one-dimensional, an endomorphism is its trace times the identity. -/
theorem eq_trace_smul_one_tensorPowerZero (g : Module.End K (⨂[K]^0 V)) :
    g = LinearMap.trace K (⨂[K]^0 V) g • 1 := by
  set e : ⨂[K]^0 V ≃ₗ[K] K := PiTensorProduct.isEmptyEquiv (Fin 0)
  have hg : g = e.symm.conj (e.conj g) := by simp
  have hK : ∀ h : Module.End K K, h = h 1 • 1 := fun h =>
    LinearMap.ext fun x => by simp [smul_eq_mul]
  have htr : LinearMap.trace K K (e.conj g) = e.conj g 1 := by
    conv_lhs => rw [hK (e.conj g)]
    simp
  rw [hg, LinearMap.trace_conj', htr]
  conv_lhs => rw [hK (e.conj g)]
  ext x
  simp

/-- The iterated partial traces end in the scalar `Tr(f)`: `Tr₁(⋯ Trₙ(f) ⋯) = Tr(f) · id`. -/
theorem iteratedPartialTrace_eq (n : ℕ) (f : Module.End K (⨂[K]^n V)) :
    iteratedPartialTrace n f = LinearMap.trace K (⨂[K]^n V) f • 1 := by
  rw [eq_trace_smul_one_tensorPowerZero (iteratedPartialTrace n f), trace_iteratedPartialTrace]

/-- Turaev's invariant as the page prints it, with the iterated partial traces in place of the
full trace: `T(w) · id = a^{-w(ξ)} b^{-n} Tr₁(Tr₂(⋯ Trₙ(Φ(w) μ^{⊗n}) ⋯))`. -/
theorem turaevInvariant_smul_one_eq_iterated (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) :
    (S.turaevInvariant n w • 1 : Module.End K (⨂[K]^0 V)) =
      ((S.a ^ (-GeometricBraid.wordWrithe w) * S.b ^ (-(n : ℤ)) : Kˣ) : K) •
        iteratedPartialTrace n
          ((QuantumGroup.braidWordHom S.R n (FreeGroup.mk w)).toLinearMap ∘ₗ
            PiTensorProduct.map fun _ => S.μ.toLinearMap) := by
  rw [iteratedPartialTrace_eq, smul_smul, EnhancedYangBaxterOperator.turaevInvariant]

end Comparison

end TuraevBraid
