/-
Matrices on a tensor product of two spaces with bases, evaluated on the basis `e_a ⊗ e_b`.
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.MatrixAlgebra

/-!
# Matrices on a tensor product, on the basis `e_a ⊗ e_b`

A matrix indexed by pairs acts on the functions on pairs; the function `Pi.single (a, b) 1` is the
basis vector `e_a ⊗ e_b` of the tensor product of two spaces with bases.  The lemmas of this file
evaluate Kronecker products, diagonal matrices and a matrix with its columns exchanged on these
basis vectors.  They serve to compute the braiding of small modules of a quantum group, which is a
product of such matrices, one basis vector at a time.

* `QuantumGroup.kronecker_mulVec_single`:
  `(X ⊗ Y) (e_a ⊗ e_b) = ∑ i j, (X i a * Y j b) • e_i ⊗ e_j`.
* `QuantumGroup.single_kronecker_one_mulVec_single`, `one_kronecker_single_mulVec_single`,
  `diagonal_kronecker_single_mulVec_single`, `single_kronecker_diagonal_mulVec_single`: the
  Kronecker products of a matrix unit with the identity or a diagonal matrix, on `e_a ⊗ e_b`.
* `QuantumGroup.sum_smul_kronecker_single`: `∑ a b, χ a b • e_(a a) ⊗ e_(b b)` is the diagonal
  matrix with the entries `χ a b`.
* `QuantumGroup.kroneckerAlgEquiv_finsum_smul_tmul_diagonal_pair`: the two-tensor
  `∑ χ μ ν • P μ ⊗ P' ν` built on two families of coordinate projections, onto the basis vectors
  of given labels, is the diagonal matrix with the entries `χ (wt a) (wt' b)`.
* `QuantumGroup.diagonal_mulVec_single_one`: a diagonal matrix on a basis vector.
* `QuantumGroup.submatrix_swap_mulVec_single`: the matrix with its columns exchanged sends
  `e_a ⊗ e_b` where the matrix sends `e_b ⊗ e_a`.
-/

open scoped Kronecker TensorProduct

namespace QuantumGroup

variable {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- A Kronecker product on a basis vector of the tensor product:
`(X ⊗ Y) (e_a ⊗ e_b) = ∑ i j, (X i a * Y j b) • e_i ⊗ e_j`. -/
theorem kronecker_mulVec_single (X : Matrix ι ι K) (Y : Matrix κ κ K) (a : ι) (b : κ) :
    (X ⊗ₖ Y).mulVec (Pi.single (a, b) 1) =
      ∑ i, ∑ j, (X i a * Y j b) • (Pi.single (i, j) 1 : ι × κ → K) := by
  rw [Matrix.mulVec_single_one]
  funext p
  rw [Finset.sum_apply, Finset.sum_eq_single p.1]
  · rw [Finset.sum_apply, Finset.sum_eq_single p.2]
    · simp [Matrix.kroneckerMap_apply]
    · intro j _ hj
      have hne : (p.1, j) ≠ p := fun h => hj (congrArg Prod.snd h)
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : (i, j) ≠ p := fun h => hi (congrArg Prod.fst h)
    simp [Ne.symm hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A matrix unit in the first factor: `(e_(i j) ⊗ 1) (e_a ⊗ e_b)` is `e_i ⊗ e_b` if `j = a`
and `0` otherwise. -/
theorem single_kronecker_one_mulVec_single (i j a : ι) (b : κ) :
    (Matrix.single i j (1 : K) ⊗ₖ (1 : Matrix κ κ K)).mulVec (Pi.single (a, b) 1) =
      if j = a then (Pi.single (i, b) 1 : ι × κ → K) else 0 := by
  rw [kronecker_mulVec_single, Finset.sum_eq_single i, Finset.sum_eq_single b]
  · by_cases h : j = a <;> simp [h]
  · intro l _ hl
    simp [Matrix.one_apply_ne hl]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro l _ hl
    simp [Matrix.single_apply_of_row_ne (Ne.symm hl)]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A matrix unit in the second factor: `(1 ⊗ e_(k l)) (e_a ⊗ e_b)` is `e_a ⊗ e_k` if `l = b`
and `0` otherwise. -/
theorem one_kronecker_single_mulVec_single (a : ι) (k l b : κ) :
    ((1 : Matrix ι ι K) ⊗ₖ Matrix.single k l (1 : K)).mulVec (Pi.single (a, b) 1) =
      if l = b then (Pi.single (a, k) 1 : ι × κ → K) else 0 := by
  rw [kronecker_mulVec_single, Finset.sum_eq_single a, Finset.sum_eq_single k]
  · by_cases h : l = b <;> simp [h]
  · intro m _ hm
    simp [Matrix.single_apply_of_row_ne (Ne.symm hm)]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro m _ hm
    simp [Matrix.one_apply_ne hm]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A diagonal matrix in the first factor and a matrix unit in the second:
`(D ⊗ e_(k l)) (e_a ⊗ e_b)` is `d a • e_a ⊗ e_k` if `l = b` and `0` otherwise. -/
theorem diagonal_kronecker_single_mulVec_single (d : ι → K) (a : ι) (k l b : κ) :
    (Matrix.diagonal d ⊗ₖ Matrix.single k l (1 : K)).mulVec (Pi.single (a, b) 1) =
      if l = b then d a • (Pi.single (a, k) 1 : ι × κ → K) else 0 := by
  rw [kronecker_mulVec_single, Finset.sum_eq_single a, Finset.sum_eq_single k]
  · by_cases h : l = b <;> simp [h]
  · intro m _ hm
    simp [Matrix.single_apply_of_row_ne (Ne.symm hm)]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro m _ hm
    simp [Matrix.diagonal_apply_ne _ hm]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A matrix unit in the first factor and a diagonal matrix in the second:
`(e_(i j) ⊗ D) (e_a ⊗ e_b)` is `d b • e_i ⊗ e_b` if `j = a` and `0` otherwise. -/
theorem single_kronecker_diagonal_mulVec_single (d : κ → K) (i j a : ι) (b : κ) :
    (Matrix.single i j (1 : K) ⊗ₖ Matrix.diagonal d).mulVec (Pi.single (a, b) 1) =
      if j = a then d b • (Pi.single (i, b) 1 : ι × κ → K) else 0 := by
  rw [kronecker_mulVec_single, Finset.sum_eq_single i, Finset.sum_eq_single b]
  · by_cases h : j = a <;> simp [h]
  · intro l _ hl
    simp [Matrix.diagonal_apply_ne _ hl]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro l _ hl
    simp [Matrix.single_apply_of_row_ne (Ne.symm hl)]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The sum of the multiples `χ a b • e_(a a) ⊗ e_(b b)` of the Kronecker products of diagonal
matrix units is the diagonal matrix with the entries `χ a b`. -/
theorem sum_smul_kronecker_single (χ : ι → κ → K) :
    ∑ a, ∑ b, χ a b • (Matrix.single a a (1 : K) ⊗ₖ Matrix.single b b (1 : K)) =
      Matrix.diagonal fun p : ι × κ => χ p.1 p.2 := by
  ext p q
  rw [Matrix.sum_apply, Finset.sum_eq_single p.1]
  · rw [Matrix.sum_apply, Finset.sum_eq_single p.2]
    · by_cases h : p = q
      · subst h
        simp [Matrix.kroneckerMap_apply]
      · have h' : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun h' => h (Prod.ext h'.1 h'.2)
        rw [Matrix.diagonal_apply_ne _ h]
        by_cases h1 : p.1 = q.1
        · have h2 : p.2 ≠ q.2 := fun h2 => h' ⟨h1, h2⟩
          simp [Matrix.kroneckerMap_apply, Matrix.single_apply, h2]
        · simp [Matrix.kroneckerMap_apply, Matrix.single_apply, h1]
    · intro b _ hb
      simp [Matrix.kroneckerMap_apply, Matrix.single_apply, hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Matrix.kroneckerMap_apply, Matrix.single_apply, ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The diagonal part of an R-matrix on the tensor product of two modules, each in a basis of
weight vectors: if the weight projections `P μ` and `P' μ` are the coordinate projections onto
the basis vectors `e_a` with `wt a = μ` and `e'_b` with `wt' b = μ`, then
`∑ χ μ ν • P μ ⊗ P' ν` acts on `e_a ⊗ e'_b` by the scalar `χ (wt a) (wt' b)`. -/
theorem kroneckerAlgEquiv_finsum_smul_tmul_diagonal_pair {J : Type*} [DecidableEq J]
    (χ : J → J → K) (wt : ι → J) (wt' : κ → J) (P : J → Matrix ι ι K) (P' : J → Matrix κ κ K)
    (hP : ∀ μ, P μ = Matrix.diagonal fun a => if wt a = μ then (1 : K) else 0)
    (hP' : ∀ μ, P' μ = Matrix.diagonal fun a => if wt' a = μ then (1 : K) else 0) :
    Matrix.kroneckerAlgEquiv ι κ K (∑ᶠ x : J × J, χ x.1 x.2 • (P x.1 ⊗ₜ[K] P' x.2)) =
      Matrix.diagonal fun p : ι × κ => χ (wt p.1) (wt' p.2) := by
  have hzero : ∀ μ, (∀ a, wt a ≠ μ) → P μ = 0 := by
    intro μ hμ
    rw [hP]
    ext a b
    simp [Matrix.diagonal_apply, hμ a]
  have hzero' : ∀ μ, (∀ a, wt' a ≠ μ) → P' μ = 0 := by
    intro μ hμ
    rw [hP']
    ext a b
    simp [Matrix.diagonal_apply, hμ a]
  rw [finsum_eq_sum_of_support_subset
    (s := Finset.univ.image fun p : ι × κ => (wt p.1, wt' p.2))]
  · rw [map_sum]
    ext p q
    rw [Matrix.sum_apply]
    simp only [map_smul, Matrix.kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul, hP, hP',
      Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      rw [Finset.sum_eq_single (wt p.1, wt' p.2)]
      · simp
      · intro x _ hx
        by_cases h1 : wt p.1 = x.1
        · by_cases h2 : wt' p.2 = x.2
          · exact absurd (Prod.ext h1.symm h2.symm) hx
          · simp [h2]
        · simp [h1]
      · intro h
        exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ p)) h
    · rw [if_neg hpq]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
        simp [h2]
      · simp [h1]
  · intro x hx
    rw [Function.mem_support] at hx
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    by_contra hmem
    apply hx
    have : P x.1 = 0 ∨ P' x.2 = 0 := by
      by_contra hne
      rw [not_or] at hne
      apply hmem
      have h1 : ∃ a, wt a = x.1 := by
        by_contra h
        exact hne.1 (hzero _ fun a ha => h ⟨a, ha⟩)
      have h2 : ∃ a, wt' a = x.2 := by
        by_contra h
        exact hne.2 (hzero' _ fun a ha => h ⟨a, ha⟩)
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      exact ⟨(a, b), Prod.ext ha hb⟩
    rcases this with h | h
    · rw [h, TensorProduct.zero_tmul, smul_zero]
    · rw [h, TensorProduct.tmul_zero, smul_zero]

/-- A diagonal matrix multiplies the basis vector `e_p` by its entry at `p`. -/
theorem diagonal_mulVec_single_one (d : κ → K) (p : κ) :
    (Matrix.diagonal d).mulVec (Pi.single p 1) = d p • (Pi.single p 1 : κ → K) := by
  rw [Matrix.diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- The matrix with its columns exchanged sends `e_a ⊗ e_b` where the matrix sends
`e_b ⊗ e_a`. -/
theorem submatrix_swap_mulVec_single (M : Matrix (ι × κ) (ι × κ) K) (a : κ) (b : ι) :
    (M.submatrix id Prod.swap).mulVec (Pi.single (a, b) 1) = M.mulVec (Pi.single (b, a) 1) := by
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  rfl

end QuantumGroup
