/-
Traces through Casimir elements.
-/
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The trace through a Casimir element

An element `K` of `C ⊗ C` with `(c ⊗ 1) K = K (1 ⊗ c)` for all `c` writes every element of the
algebra as a combination of finitely many, once a linear form normalises it.  So the algebra is
finite-dimensional, and traces can be taken through `K`.

## Main results

* `StatementNotions.finite_of_casimir`: the algebra is finite-dimensional.
* `StatementNotions.apply_mul'_rTensor_eq_trace`: the trace.
-/

open TensorProduct

namespace StatementNotions

variable {k C : Type*} [Field k] [Ring C] [Algebra k C] {K : C ⊗[k] C} {w : Module.Dual k C}

/-- The elements of the algebra as combinations of finitely many. -/
private theorem exists_sum (hK : ∀ c : C, (c ⊗ₜ[k] 1) * K = K * (1 ⊗ₜ[k] c))
    (hw : TensorProduct.rid k C (w.lTensor C K) = 1) : ∃ s : Finset (C × C),
    K = ∑ p ∈ s, p.1 ⊗ₜ p.2 ∧ ∀ c, c = ∑ p ∈ s, w (p.2 * c) • p.1 := by
  obtain ⟨s, rfl⟩ := exists_finset K
  refine ⟨s, rfl, fun c => ?_⟩
  have h := congrArg (fun L => TensorProduct.rid k C (w.lTensor C L)) (hK c)
  have h' : ∑ p ∈ s, w p.2 • p.1 = 1 := by simpa using hw
  simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    map_sum, LinearMap.lTensor_tmul, rid_tmul] at h
  rw [← h]
  simp only [← mul_smul_comm, ← Finset.mul_sum, h', mul_one]

/-- An algebra with a normalised Casimir element is finite-dimensional. -/
theorem finite_of_casimir (hK : ∀ c : C, (c ⊗ₜ[k] 1) * K = K * (1 ⊗ₜ[k] c))
    (hw : TensorProduct.rid k C (w.lTensor C K) = 1) : Module.Finite k C := by
  classical
  obtain ⟨s, -, hs⟩ := exists_sum hK hw
  refine ⟨⟨s.image Prod.fst, top_le_iff.1 fun c _ => ?_⟩⟩
  rw [hs c]
  exact Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp)))

/-- **The trace through a Casimir element.** -/
theorem apply_mul'_rTensor_eq_trace (hK : ∀ c : C, (c ⊗ₜ[k] 1) * K = K * (1 ⊗ₜ[k] c))
    (hw : TensorProduct.rid k C (w.lTensor C K) = 1) {ν : Module.End k C}
    (hν : ∀ c d, w (c * d) = w (d * ν c)) (θ : Module.End k C) :
    w (LinearMap.mul' k C (θ.rTensor C K)) = LinearMap.trace k C (ν * θ) := by
  have := finite_of_casimir hK hw
  obtain ⟨s, rfl, hs⟩ := exists_sum hK hw
  have h : ν * θ = ∑ p ∈ s, (w ∘ₗ LinearMap.mulLeft k p.2).smulRight (ν (θ p.1)) := by
    refine LinearMap.ext fun c => ?_
    conv_lhs => rw [hs c]
    simp
  rw [h, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.trace_smulRight]
  simp [hν (θ p.1)]

end StatementNotions
