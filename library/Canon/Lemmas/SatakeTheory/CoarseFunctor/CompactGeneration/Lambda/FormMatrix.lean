/-
The derivative of a multilinear form along a matrix.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.InvariantForms
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Derivatives of forms along matrices

The derivative of a multilinear form along a matrix is the action of the matrix on the arguments of
the form.  For finitely many forms there are universal coefficients that correct a matrix, with
entries in any module, to one that kills the forms.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.sum_update_vecMul`
* `SatakeTheory.CoarseFunctor.Lambda.exists_formDeriv_eq`
-/

open Function Matrix

namespace SatakeTheory.CoarseFunctor.Lambda

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] {n : ℕ}

/-- The derivative of a form along a matrix is the action of the matrix on its arguments. -/
theorem sum_update_vecMul {p : ℕ} (β : (Fin p → Fin n) → k) (M : Matrix (Fin n) (Fin n) R)
    (w : Fin p → Fin n → R) :
    ∑ s, ∑ I, β I • ∏ l, update w s (w s ᵥ* M) l (I l) =
      ∑ J, formDeriv (fun i j ↦ M i j) β J * ∏ l, w l (J l) := by
  simp only [formDeriv, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let e : (Fin p → Fin n) × Fin n ≃ (Fin p → Fin n) × Fin n :=
    { toFun q := (update q.1 s q.2, q.1 s)
      invFun q := (update q.1 s q.2, q.1 s)
      left_inv q := by simp
      right_inv q := by simp }
  have h1 (I : Fin p → Fin n) (x : Fin n → R) :
      ∏ l, update w s x l (I l) = x (I s) * ∏ l ∈ Finset.univ.erase s, w l (I l) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), update_self]
    exact congrArg _ (Finset.prod_congr rfl fun l hl ↦ by
      rw [update_of_ne (Finset.ne_of_mem_erase hl)])
  simp only [h1, Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.smul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← e.sum_comp]
  refine Fintype.sum_congr _ _ fun q ↦ ?_
  have h2 : ∏ l ∈ Finset.univ.erase s, w l (update q.1 s q.2 l) =
      ∏ l ∈ Finset.univ.erase s, w l (q.1 l) := Finset.prod_congr rfl fun l hl ↦ by
    rw [update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  simp only [e, Equiv.coe_fn_mk, update_self, h2, smul_mul_assoc]
  congr 1
  ring

/-- A linear map over a field has a generalised inverse. -/
theorem exists_generalisedInverse {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (φ : V →ₗ[k] W) : ∃ ψ : W →ₗ[k] V, ∀ v, φ (ψ (φ v)) = φ v := by
  obtain ⟨s, hs⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
  obtain ⟨ψ, hψ⟩ := s.exists_extend
  refine ⟨ψ, fun v ↦ ?_⟩
  have h1 := LinearMap.congr_fun hψ (φ.rangeRestrict v)
  have h2 := LinearMap.congr_fun hs (φ.rangeRestrict v)
  exact (congrArg φ h1).trans (congrArg Subtype.val h2)

/-- **Corrections of matrices by their action on forms**, with coefficients that are the same for
matrices with entries in any module. -/
theorem exists_formDeriv_eq {α : Type*} [Fintype α] {p : α → ℕ} (β : ∀ l, (Fin (p l) → Fin n) → k) :
    ∃ y : ∀ l, (Fin (p l) → Fin n) → Fin n → Fin n → k,
      ∀ {M : Type*} [AddCommGroup M] [Module k M] (X : Fin n → Fin n → M) (l : α),
        formDeriv (fun i j ↦ ∑ m, ∑ I, y m I i j • formDeriv X (β m) I) (β l) =
          formDeriv X (β l) := by
  classical
  let φ : (Fin n → Fin n → k) →ₗ[k] ∀ l, (Fin (p l) → Fin n) → k :=
    { toFun X l := formDeriv X (β l)
      map_add' X Y := by
        ext l J
        simp [formDeriv, mul_add, Finset.sum_add_distrib]
      map_smul' r X := by
        ext l J
        simp [formDeriv, Finset.mul_sum, mul_left_comm] }
  obtain ⟨ψ, hψ⟩ := exists_generalisedInverse φ
  have h1 (t : ∀ l, (Fin (p l) → Fin n) → k) :
      ψ t = ∑ l, ∑ I, t l I • ψ (Pi.single l (Pi.single I 1)) := by
    conv_lhs => rw [← Finset.univ_sum_single t]
    simp only [map_sum, ← map_smul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← map_sum]
    refine congrArg ψ (funext fun m ↦ funext fun I ↦ ?_)
    by_cases h : m = l
    · subst h
      simp [Finset.sum_apply, Pi.single_apply]
    · simp [h]
  refine ⟨fun l I ↦ ψ (Pi.single l (Pi.single I 1)), fun {M} _ _ X l ↦ funext fun J ↦
    sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun f ↦ ?_)⟩
  have h2 (X : Fin n → Fin n → M) l J :
      f (formDeriv X (β l) J) = φ (fun i j ↦ f (X i j)) l J := by
    simp [φ, formDeriv]
  rw [map_sub, sub_eq_zero, h2, h2, ← hψ fun i j ↦ f (X i j), h1]
  refine congrFun (congrFun (congrArg φ (funext fun i ↦ funext fun j ↦ ?_)) l) J
  simp [h2, mul_comm]

end SatakeTheory.CoarseFunctor.Lambda
