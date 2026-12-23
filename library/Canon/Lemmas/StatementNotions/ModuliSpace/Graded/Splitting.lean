/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection

/-!
# Row vectors split by an idempotent matrix

Let `P` be the idempotent matrix of a subspace of a space with coordinates.  Then the row vectors
are the sums of a vector of the subspace and one of the quotient.  If a matrix `G` carries the row
space of `P` to that of `P'`, then the matrix `P G P' + (1 - P) G (1 - P')` carries the vectors of
both parts as `G` does.

## Main results

* `StatementNotions.exists_linearEquiv_prod_quotient`: the sum of a subspace and the quotient.
* `StatementNotions.forall_vecMul_mem_iff`: the row vectors whose image has entries in a subring.
-/

open Matrix

namespace StatementNotions

variable {F ι V V' : Type*} [Field F] [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module F V]
  [AddCommGroup V'] [Module F V']

omit [DecidableEq ι] in
/-- **A space with coordinates is the sum of a subspace and its quotient.** -/
theorem exists_linearEquiv_prod_quotient (e : V ≃ₗ[F] ι → F) (e' : V' ≃ₗ[F] ι → F)
    {W : Submodule F V} {P : Matrix ι ι F} (hP : IsIdempotentElem P)
    (hW : ∀ v, v ∈ W ↔ e v ᵥ* P = e v) :
    ∃ Φ : V' ≃ₗ[F] W × (V ⧸ W), ∀ v, e (Φ v).1 = e' v ᵥ* P ∧ (Φ v).2 = W.mkQ (e.symm (e' v)) := by
  let π : V →ₗ[F] V := e.symm.toLinearMap ∘ₗ P.vecMulLinear ∘ₗ e.toLinearMap
  have hπ (v : V) : e (π v) = e v ᵥ* P := e.apply_symm_apply _
  have hW' (v : V) : π v ∈ W := (hW _).2 (by rw [hπ, vecMul_vecMul, hP.eq])
  have h : LinearMap.IsProj W π := ⟨hW', fun v hv ↦ e.injective ((hπ v).trans ((hW v).1 hv))⟩
  let Ψ : V ≃ₗ[F] W × (V ⧸ W) := LinearMap.equivProdOfSurjectiveOfIsCompl (π.codRestrict W hW')
    W.mkQ (LinearMap.range_eq_top.2 fun w ↦ ⟨w, Subtype.ext (h.map_id w w.2)⟩) W.range_mkQ (by
      rw [LinearMap.ker_codRestrict, W.ker_mkQ]
      exact h.isCompl.symm)
  exact ⟨e' ≪≫ₗ e.symm ≪≫ₗ Ψ, fun v ↦
    ⟨(hπ _).trans (congrArg (· ᵥ* P) (e.apply_symm_apply _)), rfl⟩⟩

omit [DecidableEq ι] in
/-- Matrices with entries in a subring. -/
theorem vecMul_mem {σ : Type*} [SetLike σ F] [SubringClass σ F] {S : σ} {P : Matrix ι ι F}
    {u : ι → F} (hu : ∀ i, u i ∈ S) (hP : ∀ i j, P i j ∈ S) (j : ι) : (u ᵥ* P) j ∈ S :=
  sum_mem fun i _ ↦ mul_mem (hu i) (hP i j)

/-- **The row vectors whose image has entries in a subring**, for the diagonal part of a matrix that
keeps a subspace. -/
theorem forall_vecMul_mem_iff {σ : Type*} [SetLike σ F] [SubringClass σ F] {S : σ}
    {P P' G : Matrix ι ι F} (hP : IsIdempotentElem P) (hP' : IsIdempotentElem P')
    (hG : IsUnit G.det) (h : ∀ w, w ᵥ* P = w ↔ w ᵥ* G ᵥ* P' = w ᵥ* G) (hS : ∀ i j, P' i j ∈ S)
    (u : ι → F) : (∀ j, (u ᵥ* (P * G * P' + (1 - P) * G * (1 - P'))) j ∈ S) ↔
      (∀ j, (u ᵥ* P ᵥ* G) j ∈ S) ∧ ∃ z, (∀ j, (z ᵥ* G) j ∈ S) ∧ (z - u) ᵥ* P = z - u := by
  have h1 : P * G * P' = P * G := ext_iff_vecMul.2 fun w ↦ by
    rw [← vecMul_vecMul, ← vecMul_vecMul]
    exact (h _).1 (by rw [vecMul_vecMul, hP.eq])
  have h2 : (1 - P') * P' = 0 := by rw [sub_mul, one_mul, hP'.eq, sub_self]
  have h3 : P' * (1 - P') = 0 := by rw [mul_sub, mul_one, hP'.eq, sub_self]
  have hS' (i j) : (1 - P') i j ∈ S := sub_mem (by
    rw [one_apply]
    split_ifs
    exacts [one_mem S, zero_mem S]) (hS i j)
  have h4 : P * G * P' + (1 - P) * G * (1 - P') = P * G + G * (1 - P') := by
    rw [h1, sub_mul, sub_mul, one_mul, ← h1, mul_assoc _ P', h3, mul_zero, sub_zero, h1]
  rw [h4]
  refine ⟨fun hu ↦ ⟨?_, u ᵥ* (G * (1 - P') * G⁻¹), ?_, (h _).2 ?_⟩, fun ⟨hu, z, hz, hzu⟩ j ↦ ?_⟩
  · have h5 := vecMul_mem hu hS
    rwa [vecMul_vecMul, add_mul, h1, mul_assoc G, h2, mul_zero, add_zero, ← vecMul_vecMul] at h5
  · have h5 := vecMul_mem hu hS'
    rw [vecMul_vecMul, add_mul, ← h1, mul_assoc _ P', h3, mul_zero, zero_add, mul_assoc,
      hP'.one_sub.eq] at h5
    rwa [vecMul_vecMul, nonsing_inv_mul_cancel_right _ _ hG]
  · rw [sub_vecMul, vecMul_vecMul, nonsing_inv_mul_cancel_right _ _ hG, ← vecMul_sub, mul_sub,
      mul_one, sub_sub_cancel_left, vecMul_vecMul, neg_mul, mul_assoc, hP'.eq]
  · have h5 : (z - u) ᵥ* (G * (1 - P')) = 0 := by
      rw [← vecMul_vecMul, vecMul_sub, vecMul_one, (h _).1 hzu, sub_self]
    rw [sub_vecMul, sub_eq_zero] at h5
    rw [vecMul_add, ← h5, ← vecMul_vecMul, ← vecMul_vecMul]
    exact add_mem (hu j) (vecMul_mem hz hS' j)

end StatementNotions
