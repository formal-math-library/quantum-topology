import Canon.Other.Proofs.HopfAlgebra.NegligibleModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Classification
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Negligibility of indecomposable modules

Isomorphic modules have the same quantum dimension. Over an algebraically closed field an
indecomposable module of quantum dimension zero is negligible, as its endomorphisms are scalars
plus nilpotents.

## Main statements

* `Canon.quantumDim_congr`
* `Canon.IsIndecomposableModule.isNegligibleModule_of_quantumDim_eq_zero`
-/

noncomputable section

open Module

namespace Canon

section Hopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {g : H}
  {M : Type*} [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M]
  [FiniteDimensional k M] (hg : IsPivotalElement k g)

/-- Isomorphic modules have the same quantum dimension. -/
theorem quantumDim_congr {N : Type*} [AddCommGroup N] [Module k N] [Module H N]
    [IsScalarTower k H N] [FiniteDimensional k N] (e : M ≃ₗ[H] N) :
    quantumDim M hg = quantumDim N hg := by
  rw [quantumDim, quantumDim, quantumTrace, quantumTrace,
    ← LinearMap.trace_conj' (Algebra.lsmul k k M g ∘ₗ (1 : Module.End H M).restrictScalars k)
      (e.restrictScalars k)]
  congr 1
  refine LinearMap.ext fun y => ?_
  simp [LinearEquiv.conj_apply]

/-- The quantum trace of a nilpotent endomorphism is zero. -/
theorem quantumTrace_eq_zero_of_isNilpotent {f : Module.End H M} (hf : IsNilpotent f) :
    quantumTrace hg f = 0 := by
  obtain ⟨n, hn⟩ := hf
  have hpow : ∀ m, (f.restrictScalars k) ^ m = (f ^ m).restrictScalars k := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, ih, pow_succ]; rfl
  have hc : Commute (Algebra.lsmul k k M g) (f.restrictScalars k) :=
    LinearMap.ext fun x => (f.map_smul g x).symm
  exact (LinearMap.isNilpotent_trace_of_isNilpotent (R := k)
    (hc.isNilpotent_mul_left ⟨n, by rw [hpow, hn]; rfl⟩)).eq_zero

/-- An indecomposable module of quantum dimension zero is negligible. -/
theorem IsIndecomposableModule.isNegligibleModule_of_quantumDim_eq_zero [IsAlgClosed k]
    (hM : IsIndecomposableModule H M) (h0 : quantumDim M hg = 0) : IsNegligibleModule hg M := by
  intro f
  have := hM.1
  have : SMulCommClass H k M := IsScalarTower.to_smulCommClass'
  have : FiniteDimensional k (Module.End H M) := Module.Finite.of_injective
    (LinearMap.restrictScalarsₗ k H M M k) (LinearMap.restrictScalars_injective k)
  obtain ⟨c, hc⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional k f
  have hn : IsNilpotent (f - c • (1 : Module.End H M)) :=
    (hM.bijective_or_isNilpotent (k := k) _).resolve_left fun hu => hc (by
      rw [spectrum.mem_resolventSet_iff, ← neg_sub, Algebra.algebraMap_eq_smul_one]
      exact ((Module.End.isUnit_iff _).2 hu).neg)
  calc quantumTrace hg f
      = quantumTrace hg (f - c • (1 : Module.End H M)) + c • quantumDim M hg := by
        simp only [quantumDim, quantumTrace, ← map_smul, ← map_add]
        congr 1
        ext x
        simp [smul_comm c g x, smul_sub]
    _ = 0 := by rw [quantumTrace_eq_zero_of_isNilpotent hg hn, h0]; simp

end Hopf

end Canon

end
