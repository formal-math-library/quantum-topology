import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.Tensor
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The trace projection onto the span of the permutations of tensor factors

The trace form is non-degenerate on `permSpan n`, this being closed under conjugate transpose. So
every matrix has a unique projection in `permSpan n` with the same trace against each permutation.
-/

open Matrix
open scoped ComplexOrder

namespace Canon.CharacterVariety.GroupSkein

variable {n : ℕ}

/-- The span of the permutations is closed under conjugate transpose. -/
theorem conjTranspose_mem_permSpan {b : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hb : b ∈ permSpan n) : bᴴ ∈ permSpan n := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, rfl⟩ := hx
    rw [conjTranspose_permMatrix]
    exact permMatrix_mem_permSpan _
  | zero => simp
  | add x y _ _ hx hy => rw [conjTranspose_add]; exact add_mem hx hy
  | smul c x _ hx => rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ hx

/-- Permutations multiply the span into itself from the left. -/
theorem permMatrix_mul_mem_permSpan (σ : Equiv.Perm (Fin n))
    {b : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hb : b ∈ permSpan n) :
    permMatrix σ * b ∈ permSpan n := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨τ, rfl⟩ := hx
    rw [permMatrix_mul]
    exact permMatrix_mem_permSpan _
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

variable (n) in
/-- A matrix as a functional on the span of the permutations, by the trace form. -/
noncomputable def traceFunctional :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℂ] Module.Dual ℂ (permSpan n) :=
  LinearMap.mk₂ ℂ
    (fun Z (c : permSpan n) => (Z * (c : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).trace)
    (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp [mul_add]) fun _ _ _ => by simp

theorem traceFunctional_apply (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (c : permSpan n) :
    traceFunctional n Z c = (Z * (c : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).trace :=
  rfl

theorem traceFunctional_injective_on_permSpan :
    Function.Injective ((traceFunctional n).comp (permSpan n).subtype) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  have := LinearMap.congr_fun hb ⟨_, conjTranspose_mem_permSpan b.2⟩
  rw [LinearMap.comp_apply, traceFunctional_apply] at this
  exact Subtype.ext (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 this)

variable (n) in
/-- The element of the span of the permutations with the same trace against every permutation. -/
noncomputable def projection :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℂ] permSpan n :=
  (LinearMap.linearEquivOfInjective ((traceFunctional n).comp (permSpan n).subtype)
    traceFunctional_injective_on_permSpan Subspace.dual_finrank_eq.symm).symm.toLinearMap.comp
      (traceFunctional n)

theorem trace_projection_mul (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (c : permSpan n) :
    ((projection n Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) *
      (c : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).trace =
      (Z * (c : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).trace :=
  LinearMap.congr_fun ((LinearMap.linearEquivOfInjective
    ((traceFunctional n).comp (permSpan n).subtype)
    traceFunctional_injective_on_permSpan Subspace.dual_finrank_eq.symm).apply_symm_apply
      (traceFunctional n Z)) c

theorem trace_projection_mul_permMatrix (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (σ : Equiv.Perm (Fin n)) :
    ((projection n Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) * permMatrix σ).trace =
      (Z * permMatrix σ).trace :=
  trace_projection_mul Z ⟨_, permMatrix_mem_permSpan σ⟩

theorem projection_eq {Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} {b : permSpan n}
    (h : ∀ σ, ((b : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) * permMatrix σ).trace =
      (Z * permMatrix σ).trace) :
    projection n Z = b := by
  refine traceFunctional_injective_on_permSpan (LinearMap.ext fun c => ?_)
  obtain ⟨c, hc⟩ := c
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, traceFunctional_apply]
  rw [trace_projection_mul Z ⟨c, hc⟩]
  induction hc using Submodule.span_induction with
  | mem x hx => obtain ⟨σ, rfl⟩ := hx; exact (h σ).symm
  | zero => simp
  | add x y _ _ hx hy => simp only [mul_add, trace_add, hx, hy]
  | smul a x _ hx => simp only [mul_smul_comm, trace_smul, hx]

/-- The projection fixes the span of the permutations. -/
theorem projection_apply_of_mem (b : permSpan n) :
    projection n (b : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) = b :=
  projection_eq fun _ => rfl

/-- The projection commutes with multiplication by a permutation from the left. -/
theorem projection_permMatrix_mul (σ : Equiv.Perm (Fin n))
    (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    (projection n (permMatrix σ * Z) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) =
      permMatrix σ * (projection n Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
  rw [projection_eq (b := ⟨_, permMatrix_mul_mem_permSpan σ (projection n Z).2⟩) fun τ => ?_]
  rw [trace_mul_cycle, trace_mul_cycle (permMatrix σ), permMatrix_mul, trace_mul_comm,
    trace_projection_mul_permMatrix, trace_mul_comm]

end Canon.CharacterVariety.GroupSkein
