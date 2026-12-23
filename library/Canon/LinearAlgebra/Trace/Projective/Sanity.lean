/-
Tests for the trace on a finitely generated projective module.
-/
import Canon.LinearAlgebra.Trace.Projective
import Canon.Lemmas.LinearAlgebra.IdempotentIdeal
import Canon.RingTheory.GradedAlgebra.CrossedGroupAlgebra
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `Module.Projective.trace`

The trace is determined by its values on the endomorphisms `x ↦ φ x • p`, where it is `φ p`.  It
is Mathlib's `LinearMap.trace` on finitely generated free modules, so over a field it is the sum
of the diagonal entries of the matrix of the endomorphism in any basis.  It is symmetric in the
two factors of a composite, also for maps between two different modules, and so it can be
computed on any free module of which `P` is a direct summand.  The worked example that is not
free is the ideal `{0, 3}` of `ℤ / 6`: the trace of its identity is `3`, whereas Mathlib's
`LinearMap.trace` vanishes on it.
-/

namespace Module.Projective

open TensorProduct

variable {K P Q : Type*} [CommRing K] [AddCommGroup P] [Module K P] [Module.Finite K P]
  [Module.Projective K P] [AddCommGroup Q] [Module K Q] [Module.Finite K Q]
  [Module.Projective K Q]

/-- The trace of the endomorphism `x ↦ φ x • p` is `φ p`. -/
theorem trace_dualTensorHom (φ : Module.Dual K P) (p : P) :
    Projective.trace K P (dualTensorHom K P P (φ ⊗ₜ p)) = φ p := by
  have h : (dualTensorHomEquiv K P P).symm (dualTensorHom K P P (φ ⊗ₜ p)) = φ ⊗ₜ p :=
    (dualTensorHomEquiv K P P).symm_apply_apply (φ ⊗ₜ p)
  simp only [Projective.trace, LinearMap.comp_apply, LinearEquiv.coe_coe, h,
    contractLeft_apply]

/-- The trace is the only linear map on the endomorphisms of `P` whose value at every
endomorphism `x ↦ φ x • p` is `φ p`. -/
theorem eq_trace_of_forall_dualTensorHom (t : (P →ₗ[K] P) →ₗ[K] K)
    (ht : ∀ (φ : Module.Dual K P) (p : P), t (dualTensorHom K P P (φ ⊗ₜ p)) = φ p) :
    t = Projective.trace K P := by
  have h : t ∘ₗ dualTensorHom K P P = Projective.trace K P ∘ₗ dualTensorHom K P P :=
    TensorProduct.ext' fun φ p => by
      simp only [LinearMap.comp_apply, ht, trace_dualTensorHom]
  ext f
  obtain ⟨x, rfl⟩ := (dualTensorHom_bijective (R := K) (M := P) (N := P)).2 f
  exact congrArg (fun u => u x) h

/-- The trace is the same map as the helper `LinearMap.projectiveTrace` of the library. -/
theorem trace_eq_projectiveTrace : Projective.trace K P = LinearMap.projectiveTrace K P := rfl

/-- On a finitely generated free module the trace is Mathlib's `LinearMap.trace`. -/
theorem trace_eq_linearMapTrace [Module.Free K P] : Projective.trace K P = LinearMap.trace K P :=
  (LinearMap.trace_eq_contract' K P).symm

/-- The trace of an endomorphism is the sum of the diagonal entries of its matrix in any finite
basis of the module. -/
theorem trace_eq_matrix_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K P)
    (f : P →ₗ[K] P) : Projective.trace K P f = (LinearMap.toMatrix b b f).trace := by
  have : Module.Free K P := Module.Free.of_basis b
  rw [trace_eq_linearMapTrace, LinearMap.trace_eq_matrix_trace K b]

/-- The trace of the endomorphism of `K^n` given by a square matrix is the trace of the matrix. -/
theorem trace_toLin' {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n K) :
    Projective.trace K (n → K) (Matrix.toLin' A) = A.trace := by
  rw [trace_eq_linearMapTrace, Matrix.trace_toLin'_eq]

/-- The trace of the endomorphism of `ℚ²` with matrix `(1 2; 3 4)` is `5`. -/
theorem trace_toLin'_example :
    Projective.trace ℚ (Fin 2 → ℚ) (Matrix.toLin' !![1, 2; 3, 4]) = 5 := by
  rw [trace_toLin', Matrix.trace_fin_two_of]
  norm_num

/-- The trace of the identity of a finitely generated free module is its rank. -/
theorem trace_one_of_free [Module.Free K P] :
    Projective.trace K P 1 = (Module.finrank K P : K) := by
  rw [trace_eq_linearMapTrace, LinearMap.trace_one]

/-- The trace is not multiplicative: on `ℚ²` the identity has trace `2`, and `2 ≠ 2 * 2`. -/
theorem trace_mul_ne :
    Projective.trace ℚ (Fin 2 → ℚ) (1 * 1) ≠
      Projective.trace ℚ (Fin 2 → ℚ) 1 * Projective.trace ℚ (Fin 2 → ℚ) 1 := by
  rw [mul_one, trace_one_of_free, Module.finrank_fin_fun]
  norm_num

/-- For linear maps `i : P → Q` and `g : Q → P` between finitely generated projective modules,
the composites `i ∘ g` and `g ∘ i` have the same trace. -/
theorem trace_comp_comm (i : P →ₗ[K] Q) (g : Q →ₗ[K] P) :
    Projective.trace K Q (i ∘ₗ g) = Projective.trace K P (g ∘ₗ i) := by
  obtain ⟨x, rfl⟩ := (dualTensorHom_bijective (R := K) (M := Q) (N := P)).2 g
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul ψ p =>
    have h1 : i ∘ₗ dualTensorHom K Q P (ψ ⊗ₜ p) = dualTensorHom K Q Q (ψ ⊗ₜ i p) := by
      ext x
      simp [dualTensorHom_apply]
    have h2 : dualTensorHom K Q P (ψ ⊗ₜ p) ∘ₗ i = dualTensorHom K P P ((ψ ∘ₗ i) ⊗ₜ p) := by
      ext x
      simp [dualTensorHom_apply]
    rw [h1, h2, trace_dualTensorHom, trace_dualTensorHom, LinearMap.comp_apply]
  | add x y hx hy =>
    rw [map_add, LinearMap.comp_add, LinearMap.add_comp, map_add, map_add, hx, hy]

/-- The trace of a product of two endomorphisms does not depend on the order of the factors. -/
theorem trace_mul_comm (f g : P →ₗ[K] P) :
    Projective.trace K P (f * g) = Projective.trace K P (g * f) :=
  trace_comp_comm f g

/-- The trace is invariant under conjugation by a linear isomorphism. -/
theorem trace_conj (e : P ≃ₗ[K] Q) (f : P →ₗ[K] P) :
    Projective.trace K Q (e.conj f) = Projective.trace K P f := by
  have h := trace_comp_comm (e.toLinearMap ∘ₗ f) e.symm.toLinearMap
  rw [LinearEquiv.conj_apply]
  rw [h]
  congr 1
  ext x
  simp

/-- If `P` is a direct summand of `Q`, with inclusion `i` and projection `s`, the trace of an
endomorphism `f` of `P` is the trace of the endomorphism `i ∘ f ∘ s` of `Q`. -/
theorem trace_eq_trace_of_comp_eq_id (i : P →ₗ[K] Q) (s : Q →ₗ[K] P) (h : s ∘ₗ i = LinearMap.id)
    (f : P →ₗ[K] P) : Projective.trace K P f = Projective.trace K Q (i ∘ₗ f ∘ₗ s) := by
  rw [trace_comp_comm, LinearMap.comp_assoc, h, LinearMap.comp_id]

/-! ### A projective module that is not free -/

/-- The trace of the identity of the ideal generated by an idempotent `e` of `K` is `e`. -/
theorem trace_one_span_singleton {e : K} (he : IsIdempotentElem e)
    [Module.Finite K (Ideal.span {e} : Ideal K)]
    [Module.Projective K (Ideal.span {e} : Ideal K)] :
    Projective.trace K (Ideal.span {e} : Ideal K) 1 = e := by
  have h1 : Ideal.mulSpanSingleton e ∘ₗ (Submodule.subtype (Ideal.span {e} : Ideal K)) =
      LinearMap.id := LinearMap.ext fun x => Ideal.mulSpanSingleton_coe he x
  have h2 : Submodule.subtype (Ideal.span {e} : Ideal K) ∘ₗ (1 : _ →ₗ[K] _) ∘ₗ
      Ideal.mulSpanSingleton e = dualTensorHom K K K ((LinearMap.id : K →ₗ[K] K) ⊗ₜ e) := by
    ext
    simp [dualTensorHom_apply, Ideal.coe_mulSpanSingleton]
  rw [trace_eq_trace_of_comp_eq_id _ _ h1, h2, trace_dualTensorHom, LinearMap.id_apply]

/-- In `ℤ / 6` the ideal generated by the idempotent `3` is `{0, 3}`, a projective module with
two elements; the trace of its identity is `3`. -/
theorem trace_one_span_three :
    @Projective.trace (ZMod 6) (Ideal.span {3} : Ideal (ZMod 6)) _ _ _ _
      Ideal.projective_span_three_zmod_six 1 = 3 :=
  @trace_one_span_singleton (ZMod 6) _ 3 Ideal.isIdempotentElem_three_zmod_six _
    Ideal.projective_span_three_zmod_six

/-- On the ideal `{0, 3}` of `ℤ / 6`, which has no finite basis, Mathlib's `LinearMap.trace` is
zero, and the trace is a different map: the two agree only on free modules. -/
theorem trace_span_three_ne_linearMapTrace :
    @Projective.trace (ZMod 6) (Ideal.span {3} : Ideal (ZMod 6)) _ _ _ _
      Ideal.projective_span_three_zmod_six ≠
      LinearMap.trace (ZMod 6) (Ideal.span {3} : Ideal (ZMod 6)) := by
  intro h
  have h1 := congrArg (fun t => t 1) h
  simp only [trace_one_span_three, Ideal.linearMapTrace_span_three_zmod_six] at h1
  revert h1
  decide

end Module.Projective
