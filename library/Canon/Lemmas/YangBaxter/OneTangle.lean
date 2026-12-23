import Canon.YangBaxter.BraidWord
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Lemmas on the operator of a braid word and on its open closure

Generic facts about `YangBaxter.wordMatrix`, `YangBaxter.wordExponent` and
`YangBaxter.oneTangle`: words are multiplicative, the constructions commute with ring
homomorphisms, a scalar factor of the closing operator comes out as a power, and on two strands
the operator of a word is the product of the matrices of its letters.
-/

namespace YangBaxter

section Semiring

variable {k k' : Type*} [Semiring k] [Semiring k'] {N : ℕ}

theorem wordMatrix_nil (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (m : ℕ) :
    wordMatrix R R' m [] = 1 := by
  simp [wordMatrix]

theorem wordMatrix_cons (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (m : ℕ)
    (x : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool)) :
    wordMatrix R R' m (x :: w) = letterMatrix R R' m x * wordMatrix R R' m w := by
  simp [wordMatrix]

theorem wordMatrix_append (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (m : ℕ)
    (v w : List (Fin (m - 1) × Bool)) :
    wordMatrix R R' m (v ++ w) = wordMatrix R R' m v * wordMatrix R R' m w := by
  simp [wordMatrix]

theorem letterMatrix_map (φ : k →+* k') (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (m : ℕ) (x : Fin (m - 1) × Bool) :
    letterMatrix (R.map φ) (R'.map φ) m x = (letterMatrix R R' m x).map φ := by
  ext b a
  simp only [letterMatrix, Matrix.map_apply]
  split_ifs with h
  · cases x.2 <;> rfl
  · simp

theorem wordMatrix_map (φ : k →+* k') (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    wordMatrix (R.map φ) (R'.map φ) m w = (wordMatrix R R' m w).map φ := by
  induction w with
  | nil => simp [wordMatrix_nil]
  | cons x w ih => rw [wordMatrix_cons, wordMatrix_cons, ih, letterMatrix_map, Matrix.map_mul]

theorem wordExponent_nil {m : ℕ} : wordExponent ([] : List (Fin (m - 1) × Bool)) = 0 := rfl

theorem wordExponent_cons {m : ℕ} (x : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool)) :
    wordExponent (x :: w) = (bif x.2 then 1 else -1) + wordExponent w := by
  simp [wordExponent]

theorem wordExponent_append {m : ℕ} (v w : List (Fin (m - 1) × Bool)) :
    wordExponent (v ++ w) = wordExponent v + wordExponent w := by
  simp [wordExponent]

/-- The matrix of a letter on two strands is the matrix `R` or `R'`, up to the identification
of the labellings of two strands with pairs of indices. -/
theorem letterMatrix_two (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (x : Fin (2 - 1) × Bool) :
    letterMatrix R R' 2 x =
      (bif x.2 then R else R').submatrix (piFinTwoEquiv fun _ => Fin N)
        (piFinTwoEquiv fun _ => Fin N) := by
  ext b a
  obtain ⟨i, ε⟩ := x
  have hi : i.val = 0 := by omega
  have h : ∀ j : Fin 2, j.val ≠ i.val → j.val ≠ i.val + 1 → b j = a j := by
    intro j h0 h1
    exfalso
    omega
  have e0 : (⟨i.val, by omega⟩ : Fin 2) = 0 := Fin.ext hi
  have e1 : (⟨i.val + 1, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp)
  rw [letterMatrix, if_pos h]
  simp only [Matrix.submatrix_apply, piFinTwoEquiv_apply, e0, e1]

/-- The matrix of a word on two strands is the product of the matrices `R` and `R'` of its
letters. -/
theorem wordMatrix_two (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (w : List (Fin (2 - 1) × Bool)) :
    wordMatrix R R' 2 w =
      ((w.map fun x => bif x.2 then R else R').prod).submatrix (piFinTwoEquiv fun _ => Fin N)
        (piFinTwoEquiv fun _ => Fin N) := by
  induction w with
  | nil =>
    rw [List.map_nil, List.prod_nil, Matrix.submatrix_one_equiv]
    exact wordMatrix_nil R R' 2
  | cons x w ih =>
    rw [wordMatrix_cons, ih, letterMatrix_two, List.map_cons, List.prod_cons,
      Matrix.submatrix_mul_equiv]

end Semiring

section CommSemiring

variable {k k' : Type*} [CommSemiring k] [CommSemiring k'] {N : ℕ}

theorem oneTangle_map (φ : k →+* k') (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (μ : Matrix (Fin N) (Fin N) k) (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    oneTangle (R.map φ) (R'.map φ) (μ.map φ) m w = (oneTangle R R' μ m w).map φ := by
  ext i l
  simp only [oneTangle, Matrix.map_apply, map_sum, wordMatrix_map]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · simp

theorem oneTangle_smul (c : k) (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (μ : Matrix (Fin N) (Fin N) k) (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    oneTangle R R' (c • μ) m w = c ^ (m - 1) • oneTangle R R' μ m w := by
  have key : ∀ b a : Fin m → Fin N,
      (∏ j : Fin m, if j.val = 0 then (1 : k) else (c • μ) (a j) (b j)) =
        c ^ (m - 1) * ∏ j : Fin m, if j.val = 0 then (1 : k) else μ (a j) (b j) := by
    intro b a
    have h1 : ∀ j : Fin m, (if j.val = 0 then (1 : k) else (c • μ) (a j) (b j)) =
        (if j.val = 0 then 1 else c) * (if j.val = 0 then 1 else μ (a j) (b j)) := by
      intro j
      split_ifs <;> simp
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    rcases m with _ | m
    · simp
    · have : (Finset.univ.filter fun j : Fin (m + 1) => ¬ j.val = 0) = Finset.univ.erase 0 := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          and_true]
        exact not_congr (by rw [Fin.ext_iff]; rfl)
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  ext i l
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [oneTangle, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · ring
  · simp

/-- The open closure of the empty word on one strand is the identity. -/
theorem oneTangle_one_nil (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (μ : Matrix (Fin N) (Fin N) k) : oneTangle R R' μ 1 [] = 1 := by
  ext i l
  simp only [oneTangle, wordMatrix_nil]
  have h1 : ∀ b a : Fin 1 → Fin N,
      (∀ j : Fin 1, j.val = 0 → b j = i ∧ a j = l) ↔ b 0 = i ∧ a 0 = l := by
    intro b a
    constructor
    · intro h
      exact h 0 rfl
    · intro h j _
      have : j = 0 := Subsingleton.elim _ _
      subst this
      exact h
  simp only [h1, Fin.prod_univ_one, Fin.val_zero, if_true, mul_one]
  rw [Fintype.sum_eq_single (fun _ => i), Fintype.sum_eq_single (fun _ => l)]
  · by_cases h : i = l
    · subst h
      simp
    · have : (fun _ : Fin 1 => i) ≠ fun _ => l := fun h' => h (congrFun h' 0)
      simp [h, this]
  · intro a ha
    have : a 0 ≠ l := fun h => ha (funext fun j => by rw [Subsingleton.elim j 0, h])
    simp [this]
  · intro b hb
    have : b 0 ≠ i := fun h => hb (funext fun j => by rw [Subsingleton.elim j 0, h])
    simp [this]

/-- The open closure of a word on two strands: the partial trace over the second factor of the
product of the matrices of the letters, composed with `1 ⊗ μ`. -/
theorem oneTangle_two (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (μ : Matrix (Fin N) (Fin N) k) (w : List (Fin (2 - 1) × Bool)) (i l : Fin N) :
    oneTangle R R' μ 2 w i l =
      ∑ j, ∑ j', ((w.map fun x => bif x.2 then R else R').prod) (i, j) (l, j') * μ j' j := by
  have h1 : ∀ b a : Fin 2 → Fin N,
      (∀ j : Fin 2, j.val = 0 → b j = i ∧ a j = l) ↔ b 0 = i ∧ a 0 = l := by
    intro b a
    constructor
    · intro h
      exact h 0 rfl
    · intro h j hj
      have : j = 0 := Fin.ext hj
      subst this
      exact h
  simp only [oneTangle, wordMatrix_two, h1, Fin.prod_univ_two, Matrix.submatrix_apply,
    piFinTwoEquiv_apply]
  simp only [Fin.val_zero, if_true, Fin.val_one, one_ne_zero, if_false, one_mul]
  set P := (w.map fun x => bif x.2 then R else R').prod
  rw [← (piFinTwoEquiv fun _ => Fin N).symm.sum_comp]
  simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
  rw [Fintype.sum_prod_type]
  have h2 : ∀ x y : Fin N, (∑ a : Fin 2 → Fin N,
      if x = i ∧ a 0 = l then P (x, y) (a 0, a 1) * μ (a 1) y else 0) =
      ∑ x' : Fin N, ∑ y' : Fin N, if x = i ∧ x' = l then P (x, y) (x', y') * μ y' y else 0 := by
    intro x y
    rw [← (piFinTwoEquiv fun _ => Fin N).symm.sum_comp]
    simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
    rw [Fintype.sum_prod_type]
  simp only [h2]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single l]
    · simp
    · intro x' _ hx'
      simp [hx']
    · simp
  · intro x _ hx
    simp [hx]
  · simp

end CommSemiring

end YangBaxter
