/-
Weight vectors of the dual representation.
-/
import Canon.Lemmas.QuantumGroup.IntegerBinomialWeight
import Canon.Lemmas.QuantumGroup.RestrictedDual

/-!
# Weight vectors of the dual representation

A weight vector of the dual of a representation of the quantum group vanishes on the vectors of all
weights but the opposite one.
-/

namespace QuantumGroup

open Finset

namespace RestrictedUq

open TensorProduct Finset

section Weight

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}

/-- A weight vector of the dual representation vanishes on the weight vectors of the
representation whose weight is not the opposite weight. -/
theorem apply_eq_zero_of_mem_weightSpace_dualRep {x y : I → ℤ} {φ : Module.Dual k V} {v : V}
    (hφ : φ ∈ weightSpace (Hopf.dualRep ρ) y) (hv : v ∈ weightSpace ρ x) (hxy : y ≠ -x) :
    φ v = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  refine eq_zero_of_zpow_mul_eq_of_qBinomialInt_mul_eq (ζ ^ C.d i) hi (φ v) ?_ fun t => ?_
  · have h := congrArg (fun ψ : Module.Dual k V => ψ v) (hφ i).1
    simp only [Hopf.dualRep_apply_apply, antipode_K, K_neg_root_apply_of_mem_weightSpace hv,
      map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    rw [← h, Pi.neg_apply, zpow_neg]
  · have h := congrArg (fun ψ : Module.Dual k V => ψ v) ((hφ i).2 t)
    simp only [Hopf.dualRep_apply_apply, antipode_kBinomial_zero_apply_of_mem_weightSpace hv,
      map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    rw [← h, Pi.neg_apply]

end Weight

end RestrictedUq

end QuantumGroup
