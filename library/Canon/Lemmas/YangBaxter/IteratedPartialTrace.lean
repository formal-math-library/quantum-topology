import Canon.YangBaxter.Invariant
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Trace

/-!
# The invariant of a braid as an iterated partial trace

In a basis of `V` the partial trace `Tr_k` from the endomorphisms of the `k`-th tensor power to
those of the power before sums the coefficients with equal last indices. The partial traces, one
after the other, give the trace.

## Main results

* `YangBaxter.EnhancedYangBaxterOperator.invariant_eq_iterate_partialTrace`: the number of a braid
  is `a ^ (-w) b ^ (-n) Tr₁ (Tr₂ (⋯ Trₙ (Φ μ^{⊗ n}) ⋯))`.
-/

open Module TensorProduct

namespace YangBaxter

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] (e : Basis ι ℂ V)

/-- The coefficients of an endomorphism of a tensor power. -/
theorem exists_coefficients {k : ℕ} (f : End ℂ (⨂[ℂ]^k V)) :
    ∃ c : (Fin k → ι) → (Fin k → ι) → ℂ, ∀ i,
      f (⨂ₜ[ℂ] m, e (i m)) = ∑ j, c i j • ⨂ₜ[ℂ] m, e (j m) := by
  let B : Basis (Fin k → ι) ℂ (⨂[ℂ]^k V) := Basis.piTensorProduct fun _ => e
  refine ⟨fun i => B.repr (f (B i)), fun i => ?_⟩
  have h := (B.sum_repr (f (B i))).symm
  simpa only [B, Basis.piTensorProduct_apply] using h

/-- The trace of an endomorphism of a tensor power is the trace of its partial trace. -/
theorem trace_eq_trace_of_coefficients {k : ℕ} {f : End ℂ (⨂[ℂ]^(k + 1) V)}
    {g : End ℂ (⨂[ℂ]^k V)} {c : (Fin (k + 1) → ι) → (Fin (k + 1) → ι) → ℂ}
    (hf : ∀ i, f (⨂ₜ[ℂ] m, e (i m)) = ∑ j, c i j • ⨂ₜ[ℂ] m, e (j m))
    (hg : ∀ i, g (⨂ₜ[ℂ] m, e (i m)) =
      ∑ j : Fin k → ι, (∑ l, c (Fin.snoc i l) (Fin.snoc j l)) • ⨂ₜ[ℂ] m, e (j m)) :
    LinearMap.trace ℂ _ f = LinearMap.trace ℂ _ g := by
  classical
  let B (k : ℕ) : Basis (Fin k → ι) ℂ (⨂[ℂ]^k V) := Basis.piTensorProduct fun _ => e
  have key {k : ℕ} {f : End ℂ (⨂[ℂ]^k V)} {c : (Fin k → ι) → (Fin k → ι) → ℂ}
      (hf : ∀ i, f (⨂ₜ[ℂ] m, e (i m)) = ∑ j, c i j • ⨂ₜ[ℂ] m, e (j m)) :
      LinearMap.trace ℂ _ f = ∑ i, c i i := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (B k), Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : f (B k i) = ∑ j, c i j • B k j := by
      simpa only [B, Basis.piTensorProduct_apply] using hf i
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, h, Basis.repr_sum_self]
  rw [key hf, key hg, ← (Fin.snocEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type_right]
  rfl

/-- **The number of a braid as an iterated partial trace.** Let `e` be a basis of `V`, and let `Tr`
be the partial traces: `Tr k` takes an endomorphism of the tensor power `k + 1`, with the
coefficients `c i j`, to the endomorphism of the tensor power `k` with the coefficients
`∑ l, c (i, l) (j, l)`. Let `t` be the iterated partial traces, beginning with the trace on one
factor. Then the number of a braid `β` on `n` strands is `a ^ (-w) b ^ (-n) t (Φ(β) μ^{⊗ n})`. -/
theorem EnhancedYangBaxterOperator.invariant_eq_iterate_partialTrace [FiniteDimensional ℂ V]
    (E : EnhancedYangBaxterOperator V)
    {Tr : ∀ k, End ℂ (⨂[ℂ]^(k + 1) V) → End ℂ (⨂[ℂ]^k V)}
    (hTr : ∀ k f (c : (Fin (k + 1) → ι) → (Fin (k + 1) → ι) → ℂ),
      (∀ i, f (⨂ₜ[ℂ] m, e (i m)) = ∑ j, c i j • ⨂ₜ[ℂ] m, e (j m)) → ∀ i,
        Tr k f (⨂ₜ[ℂ] m, e (i m)) =
          ∑ j : Fin k → ι, (∑ l, c (Fin.snoc i l) (Fin.snoc j l)) • ⨂ₜ[ℂ] m, e (j m))
    {t : ∀ n, End ℂ (⨂[ℂ]^n V) → ℂ} (ht₁ : ∀ f, t 1 f = LinearMap.trace ℂ _ f)
    (ht : ∀ n f, t (n + 2) f = t (n + 1) (Tr (n + 1) f)) {n : ℕ} (hn : n ≠ 0)
    (β : Braid.BraidGroup n) :
    E.invariant β = (E.a : ℂ) ^ (-(Braid.BraidGroup.exponentSum n β).toAdd) *
      (E.b : ℂ) ^ (-(n : ℤ)) *
        t n ((E.braidRep n β).val ∘ₗ PiTensorProduct.map fun _ => E.μ.toLinearMap) := by
  have key : ∀ n f, t (n + 1) f = LinearMap.trace ℂ _ f := fun n => by
    induction n with
    | zero => exact ht₁
    | succ n h =>
      intro f
      obtain ⟨c, hc⟩ := exists_coefficients e f
      rw [ht, h, trace_eq_trace_of_coefficients e hc (hTr _ f c hc)]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [key]
  rfl

end YangBaxter
