/-
The cup product on the chain of the relator in orthonormal coordinates.
-/
import Canon.Lemmas.Goldman.Symplectic.HandleDuality
import Canon.Lemmas.SymplecticVolume.CupMatrix
import Mathlib.Tactic.LinearCombination

/-!
# The cup product on the chain of the relator

For cocycles with values in coordinates on which the group acts by orthogonal matrices, the cup
product on the chain of the relator is the cup product matrix of the matrices of the generators,
evaluated on the values of the cocycles at the generators.

## Main statements

* `WittenVolume.dotProduct_cupMatrix_mulVec`: the matrix as a sum over the handles.
* `WittenVolume.sum_handle_dot_eq_cupMatrix`, `WittenVolume.handleSum_dot_eq_cupMatrix`: the
  identity, for the four terms of a handle and for the chain of the relator.
-/

open Matrix SymplecticVolume Goldman

noncomputable section

namespace WittenVolume

variable {g : ℕ} {ν : Type*} [Fintype ν] [DecidableEq ν]

omit [DecidableEq ν] in
/-- The pairing of two images. -/
theorem mulVec_dotProduct_mulVec (M N : Matrix ν ν ℝ) (v w : ν → ℝ) :
    (M *ᵥ v) ⬝ᵥ (N *ᵥ w) = v ⬝ᵥ (Mᵀ * N) *ᵥ w := by
  rw [← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]

/-- The cup product matrix as a sum over the handles. -/
theorem dotProduct_cupMatrix_mulVec (a : Fin g × Fin 2 → Matrix ν ν ℝ)
    (U V : (Fin g × Fin 2) × ν → ℝ) :
    U ⬝ᵥ cupMatrix a *ᵥ V = ∑ i : Fin g,
      ((∑ j, if j < i then ∑ x, (prefixProd a j * handleDeriv a j x) *ᵥ (fun c => U ((j, x), c))
          else 0) ⬝ᵥ
        (∑ y, (prefixProd a i * handleDeriv a i y) *ᵥ fun c => V ((i, y), c)) +
      ∑ x, ∑ y, (fun c => U ((i, x), c)) ⬝ᵥ handleCup a i x y *ᵥ fun c => V ((i, y), c)) := by
  have h1 : U ⬝ᵥ cupMatrix a *ᵥ V = ∑ p : Fin g × Fin 2, ∑ q : Fin g × Fin 2,
      (fun c => U (p, c)) ⬝ᵥ cupBlock a p q *ᵥ fun c => V (q, c) := by
    simp only [dotProduct, mulVec, cupMatrix, of_apply, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    conv_rhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [h1, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ∀ y, ∑ p : Fin g × Fin 2,
      (fun c => U (p, c)) ⬝ᵥ cupBlock a p (i, y) *ᵥ (fun c => V ((i, y), c)) =
      (∑ j, if j < i then ∑ x, (prefixProd a j * handleDeriv a j x) *ᵥ (fun c => U ((j, x), c))
        else 0) ⬝ᵥ ((prefixProd a i * handleDeriv a i y) *ᵥ fun c => V ((i, y), c)) +
      ∑ x, (fun c => U ((i, x), c)) ⬝ᵥ handleCup a i x y *ᵥ fun c => V ((i, y), c) := fun y => by
    have h3 : ∀ j, ∑ x, (fun c => U ((j, x), c)) ⬝ᵥ cupBlock a (j, x) (i, y) *ᵥ
        (fun c => V ((i, y), c)) =
        ((if j < i then ∑ x, (prefixProd a j * handleDeriv a j x) *ᵥ (fun c => U ((j, x), c))
          else 0) ⬝ᵥ ((prefixProd a i * handleDeriv a i y) *ᵥ fun c => V ((i, y), c))) +
        if j = i then
          ∑ x, (fun c => U ((i, x), c)) ⬝ᵥ handleCup a i x y *ᵥ (fun c => V ((i, y), c))
        else 0 := fun j => by
      rcases lt_trichotomy j i with h | h | h
      · simp only [cupBlock, h, if_true, h.ne, if_false, add_zero, sum_dotProduct,
          mulVec_dotProduct_mulVec]
      · subst h
        simp [cupBlock]
      · simp [cupBlock, not_lt.2 h.le, h.ne']
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun j _ => h3 j, Finset.sum_add_distrib,
      Finset.sum_ite_eq', ← sum_dotProduct]
    simp
  rw [Finset.sum_congr rfl fun y _ => h2 y, Finset.sum_add_distrib, ← dotProduct_sum,
    Finset.sum_comm (γ := Fin 2)]

variable {Γ : Type*} [Group Γ] (a b : Fin g → Γ) (R : Γ → Matrix ν ν ℝ)
  (hRmul : ∀ x y, R (x * y) = R x * R y) (hRO : ∀ x, R x * (R x)ᵀ = 1)
include hRmul hRO

/-- The matrix of the identity is `1`. -/
theorem matrix_one_of_mul : R 1 = 1 := by
  have h := hRmul 1 1
  rw [mul_one] at h
  have h' := congrArg (fun M => (R 1)ᵀ * M) h
  rwa [← Matrix.mul_assoc, mul_eq_one_comm.1 (hRO 1), Matrix.one_mul, eq_comm] at h'

/-- The matrix of an inverse is the transpose. -/
theorem matrix_inv_of_mul (x : Γ) : R x⁻¹ = (R x)ᵀ := by
  have h := hRmul x⁻¹ x
  rw [inv_mul_cancel, matrix_one_of_mul R hRmul hRO] at h
  have h' := congrArg (· * (R x)ᵀ) h
  simp only [Matrix.one_mul, Matrix.mul_assoc, hRO, Matrix.mul_one] at h'
  exact h'.symm

/-- **The cup product in coordinates**, written with the four terms of each handle. -/
theorem sum_handle_dot_eq_cupMatrix (cu : Γ → ν → ℝ)
    (hmul : ∀ x y, cu (x * y) = cu x + R x *ᵥ cu y) (U V : (Fin g × Fin 2) × ν → ℝ)
    (hUa : ∀ i, cu (a i) = fun c => U ((i, 0), c))
    (hUb : ∀ i, cu (b i) = fun c => U ((i, 1), c)) :
    (∑ i : Fin g,
      (cu (commutatorPrefix a b i) ⬝ᵥ (R (commutatorPrefix a b i) *ᵥ fun c => V ((i, 0), c))
        - cu (commutatorPrefix a b i * a i * b i * (a i)⁻¹) ⬝ᵥ
            (R (commutatorPrefix a b i * a i * b i * (a i)⁻¹) *ᵥ fun c => V ((i, 0), c))
        + cu (commutatorPrefix a b i * a i) ⬝ᵥ
            (R (commutatorPrefix a b i * a i) *ᵥ fun c => V ((i, 1), c))
        - cu (commutatorPrefix a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹)) ⬝ᵥ
            (R (commutatorPrefix a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹)) *ᵥ
              fun c => V ((i, 1), c)))) =
      U ⬝ᵥ cupMatrix (fun p : Fin g × Fin 2 => R (![a p.1, b p.1] p.2)) *ᵥ V := by
  have hR1 := matrix_one_of_mul R hRmul hRO
  have hRinv := matrix_inv_of_mul R hRmul hRO
  have hRO' : ∀ x, (R x)ᵀ * R x = 1 := fun x => mul_eq_one_comm.1 (hRO x)
  have hone : cu 1 = 0 := by
    have h := hmul 1 1
    rw [mul_one, hR1, one_mulVec] at h
    exact left_eq_add.1 h
  have hinv : ∀ x, cu x⁻¹ = -((R x)ᵀ *ᵥ cu x) := fun x => by
    have h := hmul x⁻¹ x
    rw [inv_mul_cancel, hone, hRinv] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  set A : Fin g × Fin 2 → Matrix ν ν ℝ := fun p => R (![a p.1, b p.1] p.2) with hA
  have hC : ∀ k ≤ g, R (commutatorPrefix a b k) = prefixProd A k ∧
      cu (commutatorPrefix a b k) = ∑ j : Fin g, if (j : ℕ) < k then
        ∑ x, (prefixProd A j * handleDeriv A j x) *ᵥ (fun c => U ((j, x), c)) else 0 := by
    intro k hk
    induction k with
    | zero =>
      have h1 : commutatorPrefix a b 0 = 1 := by simp
      refine ⟨?_, by simp [h1, hone]⟩
      rw [h1, prefixProd_zero]
      exact hR1
    | succ k IH =>
      obtain ⟨IH1, IH2⟩ := IH (Nat.le_of_succ_le hk)
      have hrec := commutatorPrefix_succ a b ⟨k, hk⟩
      simp only [commutatorElement_def] at hrec
      set i : Fin g := ⟨k, hk⟩
      have hRh : R (a i * b i * (a i)⁻¹ * (b i)⁻¹) = handleComm A i := by
        simp only [hRmul, hRinv, handleComm, handleConj]
        rfl
      have hsplit : ∀ j : Fin g, (if (j : ℕ) < k + 1 then
          ∑ x, (prefixProd A j * handleDeriv A j x) *ᵥ (fun c => U ((j, x), c)) else 0) =
          (if (j : ℕ) < k then
          ∑ x, (prefixProd A j * handleDeriv A j x) *ᵥ (fun c => U ((j, x), c)) else 0) +
          if j = i then ∑ x, (prefixProd A j * handleDeriv A j x) *ᵥ (fun c => U ((j, x), c))
          else 0 := fun j => by
        by_cases h1 : (j : ℕ) < k
        · simp [h1, Nat.lt_succ_of_lt h1, Fin.ext_iff, h1.ne, i]
        · by_cases h2 : j = i
          · simp [h2, i]
          · have h3 : ¬ (j : ℕ) < k + 1 := fun h => h2 (Fin.ext (by simp [i]; omega))
            simp [h1, h2, h3]
      refine ⟨?_, ?_⟩
      · rw [hrec, hRmul, IH1, hRh]
        exact (prefixProd_succ i).symm
      · rw [hrec, hmul, IH2, IH1, Finset.sum_congr rfl fun j _ => hsplit j,
          Finset.sum_add_distrib, Finset.sum_ite_eq']
        congr 1
        simp only [hmul, hinv, hRmul, hRinv, hUa, hUb, Finset.mem_univ, if_true,
          Fin.sum_univ_two, handleDeriv, handleComm, handleConj, hA,
          Matrix.cons_val_zero, Matrix.cons_val_one, mulVec_add, mulVec_neg, mulVec_mulVec,
          Matrix.mul_sub, sub_mulVec, Matrix.mul_one, Matrix.mul_assoc, i]
        abel
  rw [dotProduct_cupMatrix_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hP, hUc⟩ := hC i i.2.le
  simp only [← Fin.lt_def] at hUc
  rw [← hUc]
  have hPO : (prefixProd A i)ᵀ * prefixProd A i = 1 := transpose_prefixProd_mul (fun p => hRO _) i
  have e₁ : ∀ W, (prefixProd A i)ᵀ * (prefixProd A i * W) = W := fun W => by
    rw [← Matrix.mul_assoc, hPO, Matrix.one_mul]
  have e₂ : ∀ x W, (R x)ᵀ * (R x * W) = W := fun x W => by
    rw [← Matrix.mul_assoc, hRO', Matrix.one_mul]
  have e₃ : ∀ x W, R x * ((R x)ᵀ * W) = W := fun x W => by
    rw [← Matrix.mul_assoc, hRO, Matrix.one_mul]
  set c₀ := cu (commutatorPrefix a b i) with hc₀
  have hA0 : A (i, 0) = R (a i) := rfl
  have hA1 : A (i, 1) = R (b i) := rfl
  simp only [hmul, hinv, hRmul, hRinv, hUa, hUb, hP, Fin.sum_univ_two, handleDeriv, handleCup,
    handleComm, handleConj, hA0, hA1, ← hc₀, Matrix.cons_val_zero, Matrix.cons_val_one,
    mulVec_add, mulVec_neg, mulVec_mulVec, add_dotProduct, dotProduct_add, neg_dotProduct,
    dotProduct_neg, mulVec_dotProduct_mulVec, transpose_mul, transpose_transpose, Matrix.mul_sub,
    sub_mulVec, dotProduct_sub, neg_mulVec, Matrix.mul_assoc, Matrix.mul_one, add_mulVec, e₁, e₂,
    e₃, hRO, one_mulVec]
  ring


/-- **The cup product on the chain of the relator in coordinates.** -/
theorem handleSum_dot_eq_cupMatrix (cu cv : Γ → ν → ℝ)
    (hu : ∀ x y, cu (x * y) = cu x + R x *ᵥ cu y) (hv : ∀ x y, cv (x * y) = cv x + R x *ᵥ cv y)
    (U V : (Fin g × Fin 2) × ν → ℝ) (hUa : ∀ i, cu (a i) = fun c => U ((i, 0), c))
    (hUb : ∀ i, cu (b i) = fun c => U ((i, 1), c))
    (hVa : ∀ i, cv (a i) = fun c => V ((i, 0), c))
    (hVb : ∀ i, cv (b i) = fun c => V ((i, 1), c)) :
    handleSum a b (fun x y => cu x ⬝ᵥ (R x *ᵥ cv y)) =
      U ⬝ᵥ cupMatrix (fun p : Fin g × Fin 2 => R (![a p.1, b p.1] p.2)) *ᵥ V := by
  rw [← sum_handle_dot_eq_cupMatrix a b R hRmul hRO cu hu U V hUa hUb, handleSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hVa i, ← hVb i]
  have hR1 := matrix_one_of_mul R hRmul hRO
  have key : ∀ x y, cu x ⬝ᵥ (R x *ᵥ cv y⁻¹) - cu y ⬝ᵥ (R y *ᵥ cv y⁻¹) =
      -(cu (x * y⁻¹) ⬝ᵥ (R (x * y⁻¹) *ᵥ cv y)) := fun x y => by
    have h := hv y⁻¹ y
    have hv1 : cv 1 = 0 := by
      have h := hv 1 1
      rw [mul_one, hR1, one_mulVec] at h
      exact left_eq_add.1 h
    rw [inv_mul_cancel, hv1] at h
    have hcv : cv y⁻¹ = -(R y⁻¹ *ᵥ cv y) := eq_neg_of_add_eq_zero_left h.symm
    have hu1 : cu (x * y⁻¹) = cu x - R (x * y⁻¹) *ᵥ cu y := by
      have h := hu (x * y⁻¹) y
      rw [inv_mul_cancel_right] at h
      exact eq_sub_of_add_eq h.symm
    have hO : (R (x * y⁻¹))ᵀ * R (x * y⁻¹) = 1 := mul_eq_one_comm.1 (hRO _)
    rw [hcv, hu1, mulVec_neg, mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← hRmul, ← hRmul,
      mul_inv_cancel, hR1, one_mulVec, sub_dotProduct, mulVec_dotProduct_mulVec, hO, one_mulVec]
    simp only [dotProduct_neg]
    ring
  have ea := key (commutatorPrefix a b i * a i * b i) (a i)
  have eb := key (commutatorPrefix a b i * a i * b i * (a i)⁻¹) (b i)
  rw [show commutatorPrefix a b i * a i * b i * (a i)⁻¹ * (b i)⁻¹ =
    commutatorPrefix a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹) by simp only [mul_assoc]] at eb
  linear_combination ea + eb

end WittenVolume
