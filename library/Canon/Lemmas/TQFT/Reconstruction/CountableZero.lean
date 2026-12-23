import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Zeros of a proper ideal in countably many variables

Over an uncountable algebraically closed field a proper ideal of polynomials in countably many
variables has a zero: the residue field at a maximal ideal has countable dimension, so it is
algebraic over the scalars, as `(x - a)⁻¹`, `a` a scalar, are independent for transcendental `x`.

## Main results

* `TensorReconstruction.exists_eval_eq_zero_of_countable`: the zero.
-/

open Cardinal MvPolynomial

namespace TensorReconstruction

universe u v

/-- A proper ideal in countably many variables over an uncountable algebraically closed field
has a zero. -/
theorem exists_eval_eq_zero_of_countable {σ : Type u} [Countable σ] {k : Type v} [Field k]
    [IsAlgClosed k] (hk : ℵ₀ < Cardinal.mk k) {I : Ideal (MvPolynomial σ k)} (hI : I ≠ ⊤) :
    ∃ x : σ → k, ∀ P ∈ I, eval x P = 0 := by
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  let : Field (MvPolynomial σ k ⧸ m) := Ideal.Quotient.field m
  have : Algebra.IsAlgebraic k (MvPolynomial σ k ⧸ m) := ⟨fun z => by
    by_contra hz
    have h1 := (Transcendental.linearIndependent_sub_inv hz).cardinal_lift_le_rank
    have h2 : Module.rank k (MvPolynomial σ k ⧸ m) ≤ ℵ₀ := by
      refine le_trans (LinearMap.rank_le_of_surjective
        (Ideal.Quotient.mkₐ k m).toLinearMap (Ideal.Quotient.mkₐ_surjective k m)) ?_
      rw [MvPolynomial.rank_eq_lift, lift_le_aleph0]
      exact mk_le_aleph0
    have h3 : lift.{max u v} (Cardinal.mk k) ≤ ℵ₀ := h1.trans ((lift_le.2 h2).trans (lift_aleph0).le)
    exact absurd h3 (not_le.2 (by simpa using lift_lt.{v, max u v}.2 hk))⟩
  let φ : (MvPolynomial σ k ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨fun i => φ (Ideal.Quotient.mk m (X i)), fun P hP => ?_⟩
  have h : aeval (fun i => φ (Ideal.Quotient.mk m (X i))) = φ.comp (Ideal.Quotient.mkₐ k m) := by
    ext i
    simp
  rw [← coe_aeval_eq_eval, RingHom.coe_coe, h, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.2 (hIm hP), map_zero]

/-- A proper ideal of complex polynomials in countably many variables has a zero. -/
theorem exists_eval_eq_zero_complex {σ : Type u} [Countable σ] {I : Ideal (MvPolynomial σ ℂ)}
    (hI : I ≠ ⊤) : ∃ x : σ → ℂ, ∀ P ∈ I, eval x P = 0 :=
  exists_eval_eq_zero_of_countable (by rw [mk_complex]; exact aleph0_lt_continuum) hI

end TensorReconstruction
