import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Contraction

/-!
# The square of a trace

Let `C` be a finite-dimensional algebra and `r` a linear map of a space `H` to its endomorphisms,
for which `c ⊗ d ↦ (h ↦ c * r h d)` is an isomorphism of `C ⊗ C` to the maps of `H` to `C`.  Then
the square of the trace of an endomorphism of the algebra is the product of this trace with that of
a compatible endomorphism of `H`.

## Main result

* `StatementNotions.TwistedTrace.trace_sq_eq`
-/

open TensorProduct

namespace StatementNotions.TwistedTrace

variable {k C H : Type*} [Field k] [Ring C] [Algebra k C] [FiniteDimensional k C]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]

/-- The trace of composition with an endomorphism before and one after maps. -/
theorem trace_comp_comp (f : C →ₗ[k] C) (φ : Module.End k H) (T : Module.End k (H →ₗ[k] C))
    (hT : ∀ F, T F = f ∘ₗ F ∘ₗ φ) :
    LinearMap.trace k _ T = LinearMap.trace k H φ * LinearMap.trace k C f := by
  have h : T = (dualTensorHomEquiv k H C).conj (TensorProduct.map φ.dualMap f) := by
    refine LinearMap.ext fun F => ?_
    obtain ⟨x, rfl⟩ := (dualTensorHomEquiv k H C).surjective F
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, hT]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul l c => ext h; simp
    | add x y hx hy => rw [map_add, map_add, map_add, ← hx, ← hy]; ext h; simp
  rw [h]
  exact (LinearMap.trace_conj' _ _).trans ((LinearMap.trace_tensorProduct' _ _).trans
    (congrArg (· * _) (LinearMap.trace_transpose' φ)))

/-- If `C ⊗ C` is the space of maps of `H` to `C`, the square of the trace of an endomorphism of the
algebra is its product with the trace of a compatible endomorphism of `H`. -/
theorem trace_sq_eq (r : H →ₗ[k] Module.End k C) {ι : Type*} (s : Finset ι) (e : ι → H)
    (a b : ι → C)
    (h1 : ∀ d : C, ∑ i ∈ s, (r (e i) d * a i) ⊗ₜ[k] b i = 1 ⊗ₜ[k] d)
    (h2 : ∀ h : H, ∑ i ∈ s, e i ⊗ₜ[k] (a i * r h (b i)) = h ⊗ₜ[k] 1)
    (Θ : C →ₐ[k] C) (φ : Module.End k H) (hΘ : ∀ h c, r h (Θ c) = Θ (r (φ h) c)) :
    LinearMap.trace k C Θ.toLinearMap ^ 2 =
      LinearMap.trace k C Θ.toLinearMap * LinearMap.trace k H φ := by
  let β : C ⊗[k] C →ₗ[k] (H →ₗ[k] C) :=
    TensorProduct.lift ((LinearMap.llcomp k H C C ∘ₗ LinearMap.mul k C).compl₂ r.flip)
  let γ : (H →ₗ[k] C) →ₗ[k] C ⊗[k] C :=
    ∑ i ∈ s, (TensorProduct.mk k C C).flip (b i) ∘ₗ LinearMap.mulRight k (a i) ∘ₗ
      LinearMap.applyₗ (e i)
  have hβ : ∀ c d h, β (c ⊗ₜ d) h = c * r h d := fun _ _ _ => rfl
  have hγ : ∀ F, γ F = ∑ i ∈ s, (F (e i) * a i) ⊗ₜ b i := fun F => by simp [γ]
  let E : C ⊗[k] C ≃ₗ[k] (H →ₗ[k] C) := LinearEquiv.ofLinearMap β γ
    (LinearMap.ext fun F => LinearMap.ext fun h => by
      have key := congrArg (LinearMap.mul' k C ∘ₗ TensorProduct.map F LinearMap.id) (h2 h)
      simp only [map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
        LinearMap.id_apply, mul_one] at key
      simp only [LinearMap.comp_apply, hγ, map_sum, LinearMap.sum_apply, hβ, mul_assoc,
        LinearMap.id_apply]
      exact key)
    (TensorProduct.ext' fun c d => by
      have key := congrArg ((c ⊗ₜ[k] (1 : C)) * ·) (h1 d)
      simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at key
      simp only [LinearMap.comp_apply, hγ, hβ, LinearMap.id_apply, mul_assoc]
      exact key)
  rw [sq, ← LinearMap.trace_tensorProduct', ← LinearMap.trace_conj' _ E, mul_comm]
  refine trace_comp_comp _ _ _ fun F => ?_
  obtain ⟨x, rfl⟩ := E.surjective F
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c d =>
    ext h
    change Θ c * r h (Θ d) = Θ (c * r (φ h) d)
    rw [hΘ, map_mul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; ext h; simp

end StatementNotions.TwistedTrace
