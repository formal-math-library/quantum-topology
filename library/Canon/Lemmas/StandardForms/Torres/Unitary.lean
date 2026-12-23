/-
The unitarity of the coloured Burau matrices.
-/
import Canon.Lemmas.Burau.Coloured
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The unitarity of the coloured Burau matrices

Let the strands of a braid word carry colours `c k`, units of a commutative ring.  The coloured
Burau matrix `B` for the colours and the matrix `B'` for the inverse colours preserve the lower
triangular form `StandardForms.Torres.colForm`: `B' * J(c') * Bᵀ = J(c)`, with `c'` the colours
behind the word (`StandardForms.Torres.colBurau_inv_mul_colForm_mul_transpose`).  The form sends
the vector of the products of the colours to that of the `1 - c k⁻¹`.
-/

namespace StandardForms.Torres

open Matrix Burau Braid

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The form preserved by the coloured Burau matrices: the matrix with diagonal entries
`1 - (c k)⁻¹`, entries `((c k)⁻¹ - 1) * (c j - 1)` below the diagonal and `0` above it. -/
def colForm (c : Fin m → Rˣ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun k j => if j < k then ((((c k)⁻¹ : Rˣ) : R) - 1) * ((c j : R) - 1)
    else if j = k then 1 - (((c k)⁻¹ : Rˣ) : R) else 0

/-- **The invariance under a letter.**  The block of a letter, with the colours and with their
inverses, carries the form behind the letter to the form before it. -/
theorem blockMat_inv_mul_colForm_mul_transpose (c : Fin m → Rˣ) (i : Fin (m - 1)) (b : Bool) :
    blockMat (colBlock b (c (lo i))⁻¹ (c (hi i))⁻¹) i * colForm (c ∘ BraidGroup.adjSwap m i) *
      (blockMat (colBlock b (c (lo i)) (c (hi i))) i).transpose = colForm c := by
  have hx := Units.mul_inv (c (lo i))
  have hy := Units.mul_inv (c (hi i))
  have hr : ∀ k : Fin m, k ≠ lo i → k ≠ hi i → BraidGroup.adjSwap m i k = k := fun k h1 h2 =>
    Equiv.swap_apply_of_ne_of_ne h1 h2
  have hlt : lo i < hi i := by simp [Fin.lt_def, lo_val, hi_val]
  have hnlt : ¬ hi i < lo i := not_lt.2 hlt.le
  have hkl : ∀ k : Fin m, k ≠ lo i → k ≠ hi i → ((lo i < k ↔ hi i < k) ∧ (k < lo i ↔ k < hi i)) :=
    fun k h1 h2 => by
      simp only [Fin.lt_def, Fin.ext_iff, ne_eq, lo_val, hi_val] at h1 h2 ⊢
      omega
  refine Matrix.ext fun k l => ?_
  have key : ∀ (M N : Matrix (Fin 2) (Fin 2) R) (X : Matrix (Fin m) (Fin m) R),
      (blockMat M i * X * (blockMat N i).transpose) k l =
        blockFun N i (fun r => blockFun M i (fun s => X s r) k) l := fun M N X => by
    have h : (blockMat N i * (blockMat M i * X).transpose) l k =
        blockFun N i (fun r => (blockMat M i * X) k r) l := by
      rw [← blockMat_mulVec]
      rfl
    rw [← Matrix.transpose_apply (blockMat M i * X * _) l k, Matrix.transpose_mul,
      Matrix.transpose_transpose, h]
    congr 1
    funext r
    rw [← blockMat_mulVec]
    rfl
  rw [key]
  simp only [colForm, Matrix.of_apply, Function.comp_apply]
  by_cases hk1 : k = lo i
  · subst hk1
    by_cases hl1 : l = lo i
    · subst hl1
      cases b <;>
        simp [blockFun_lo, colBlock, adjSwap_lo, adjSwap_hi, hlt, hnlt,
          hlt.ne'] <;> grind
    · by_cases hl2 : l = hi i
      · subst hl2
        cases b <;>
          simp [blockFun_lo, blockFun_hi, colBlock, adjSwap_lo, adjSwap_hi, hlt, hnlt,
            hlt.ne'] <;> grind
      · have h := hkl l hl1 hl2
        rw [blockFun_of_ne _ _ _ hl1 hl2]
        simp only [blockFun_lo, adjSwap_lo, adjSwap_hi, hr l hl1 hl2]
        cases b <;> simp [colBlock, hl1, hl2, ← h.2] <;> grind
  · by_cases hk2 : k = hi i
    · subst hk2
      by_cases hl1 : l = lo i
      · subst hl1
        cases b <;>
          simp [blockFun_lo, blockFun_hi, colBlock, adjSwap_lo, adjSwap_hi, hlt, hnlt,
            hlt.ne'] <;> grind
      · by_cases hl2 : l = hi i
        · subst hl2
          cases b <;>
            simp [blockFun_hi, colBlock, adjSwap_lo, adjSwap_hi, hlt, hnlt,
              hlt.ne'] <;> grind
        · have h := hkl l hl1 hl2
          rw [blockFun_of_ne _ _ _ hl1 hl2]
          simp only [blockFun_hi, adjSwap_lo, adjSwap_hi, hr l hl1 hl2]
          cases b <;> simp [colBlock, hl1, hl2, ← h.2] <;> grind
    · have h := hkl k hk1 hk2
      have hstep : ∀ r, blockFun (colBlock b (c (lo i))⁻¹ (c (hi i))⁻¹) i
          (fun s => colForm (c ∘ BraidGroup.adjSwap m i) s r) k =
            colForm (c ∘ BraidGroup.adjSwap m i) k r := fun r => blockFun_of_ne _ _ _ hk1 hk2
      simp only [colForm, Matrix.of_apply, Function.comp_apply] at hstep
      simp only [hstep, hr k hk1 hk2]
      by_cases hl1 : l = lo i
      · subst hl1
        simp only [blockFun_lo, adjSwap_lo, adjSwap_hi]
        cases b <;> simp [colBlock, Ne.symm hk1, Ne.symm hk2, ← h.1] <;> grind
      · by_cases hl2 : l = hi i
        · subst hl2
          simp only [blockFun_hi, adjSwap_lo, adjSwap_hi]
          cases b <;> simp [colBlock, Ne.symm hk1, Ne.symm hk2, ← h.1] <;> grind
        · rw [blockFun_of_ne _ _ _ hl1 hl2]
          simp only [hr l hl1 hl2]

/-- **The coloured Burau matrices are unitary.**  The matrix for the inverse colours, the form
behind the word and the transposed matrix multiply to the form before the word. -/
theorem colBurau_inv_mul_colForm_mul_transpose (w : List (Fin (m - 1) × Bool))
    (c : Fin m → Rˣ) :
    colBurau w (fun k => (c k)⁻¹) * colForm (c ∘ ⇑(strandPerm w)⁻¹) * (colBurau w c).transpose =
      colForm c := by
  induction w generalizing c with
  | nil => simp
  | cons l w ih =>
    rw [colBurau_cons, colBurau_cons, comp_strandPerm_cons_inv, Matrix.transpose_mul]
    have h : (fun k => (c k)⁻¹) ∘ BraidGroup.adjSwap m l.1 =
        fun k => ((c ∘ BraidGroup.adjSwap m l.1) k)⁻¹ := rfl
    have := ih (c ∘ BraidGroup.adjSwap m l.1)
    rw [h, ← blockMat_inv_mul_colForm_mul_transpose c l.1 l.2, ← this]
    simp only [Matrix.mul_assoc]

/-- The product of the colours below a position, written with the partial sums. -/
theorem sum_filter_lt_sub_one_mul_colFixedVec (c : Fin m → Rˣ) (k : Fin m) :
    ∑ j ∈ Finset.univ.filter (· < k), ((c j : R) - 1) * colFixedVec c j =
      colFixedVec c k - 1 := by
  have h := Finset.prod_one_add_ordered (Finset.univ.filter (· < k)) fun j => (c j : R) - 1
  simp only [add_sub_cancel] at h
  rw [colFixedVec, h, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_filter] at hj
  rw [colFixedVec]
  congr 1
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h.trans hj.2, h⟩, fun h => h.2⟩

/-- The weighted sum of all the partial products. -/
theorem sum_sub_one_mul_colFixedVec (c : Fin m → Rˣ) :
    ∑ j, ((c j : R) - 1) * colFixedVec c j = ∏ j, (c j : R) - 1 := by
  have h := Finset.prod_one_add_ordered (Finset.univ : Finset (Fin m)) fun j => (c j : R) - 1
  simp only [add_sub_cancel] at h
  rw [h, add_sub_cancel_left]
  rfl

/-- The form carries the vector of the products of the colours to that of the `1 - (c k)⁻¹`. -/
theorem colForm_mulVec_colFixedVec (c : Fin m → Rˣ) :
    colForm c *ᵥ colFixedVec c = fun k => 1 - (((c k)⁻¹ : Rˣ) : R) := by
  funext k
  rw [Matrix.mulVec, dotProduct]
  have h : ∀ j, colForm c k j * colFixedVec c j =
      (if j < k then ((((c k)⁻¹ : Rˣ) : R) - 1) * (((c j : R) - 1) * colFixedVec c j) else 0) +
        if j = k then (1 - (((c k)⁻¹ : Rˣ) : R)) * colFixedVec c k else 0 := by
    intro j
    rcases lt_trichotomy j k with hj | hj | hj
    · simp [colForm, hj, hj.ne, mul_assoc]
    · simp [colForm, hj]
    · simp [colForm, not_lt.2 hj.le, hj.ne']
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.mul_sum, sum_filter_lt_sub_one_mul_colFixedVec, Finset.sum_ite_eq' Finset.univ k,
    if_pos (Finset.mem_univ k)]
  ring

/-- The form carries, from the left, the vector of the products of the inverse colours to the
product of all inverse colours times the vector of the `c k - 1`. -/
theorem colFixedVec_inv_vecMul_colForm (c : Fin m → Rˣ) :
    colFixedVec (fun k => (c k)⁻¹) ᵥ* colForm c =
      fun j => (∏ k, (((c k)⁻¹ : Rˣ) : R)) * ((c j : R) - 1) := by
  funext j
  set P : Fin m → R := colFixedVec fun k => (c k)⁻¹ with hP
  rw [Matrix.vecMul, dotProduct]
  have h : ∀ k, P k * colForm c k j =
      (if j < k then ((c j : R) - 1) * (((((c k)⁻¹ : Rˣ) : R) - 1) * P k) else 0) +
        if k = j then (1 - (((c j)⁻¹ : Rˣ) : R)) * P j else 0 := by
    intro k
    rcases lt_trichotomy j k with hj | hj | hj
    · simp [colForm, hj, hj.ne']
      ring
    · simp [colForm, hj, mul_comm]
    · simp [colForm, not_lt.2 hj.le, hj.ne, hj.ne']
  have hall := sum_sub_one_mul_colFixedVec fun k => (c k)⁻¹
  have hbelow := sum_filter_lt_sub_one_mul_colFixedVec (fun k => (c k)⁻¹) j
  have hsplit : ∀ k, ((((c k)⁻¹ : Rˣ) : R) - 1) * P k =
      (if k < j then ((((c k)⁻¹ : Rˣ) : R) - 1) * P k else 0) +
      (if k = j then ((((c j)⁻¹ : Rˣ) : R) - 1) * P j else 0) +
      (if j < k then ((((c k)⁻¹ : Rˣ) : R) - 1) * P k else 0) := by
    intro k
    rcases lt_trichotomy j k with hj | hj | hj
    · simp [hj, hj.ne', not_lt.2 hj.le]
    · simp [hj]
    · simp [hj, hj.ne, not_lt.2 hj.le]
  rw [← hP, Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_ite_eq' Finset.univ j,
    if_pos (Finset.mem_univ j)] at hall
  rw [← hP] at hbelow
  rw [hbelow] at hall
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j),
    Finset.sum_filter]
  linear_combination ((c j : R) - 1) * hall - P j * Units.mul_inv (c j)

/-- The form is lower triangular, with the determinant the product of the `1 - (c k)⁻¹`. -/
theorem det_colForm (c : Fin m → Rˣ) :
    (colForm c).det = ∏ k, (1 - (((c k)⁻¹ : Rˣ) : R)) := by
  rw [Matrix.det_of_isLowerTriangular _ fun k j hkj => ?_]
  · simp [colForm]
  · have hkj' : k < j := hkj
    simp [colForm, not_lt.2 hkj'.le, hkj'.ne']

/-- The determinant of a block matrix is that of its block. -/
theorem det_blockMat (M : Matrix (Fin 2) (Fin 2) R) (i : Fin (m - 1)) :
    (blockMat M i).det = M.det := by
  classical
  set p : Fin m → Prop := fun k => k = lo i ∨ k = hi i with hp
  rw [Matrix.twoBlockTriangular_det (blockMat M i) p fun k hk j hj => by
    simp only [hp, not_or] at hk
    simp only [blockMat, Matrix.of_apply, if_neg hk.1, if_neg hk.2]
    rw [if_neg]
    rintro rfl
    exact hj.elim hk.1 hk.2]
  have h1 : ((blockMat M i).toSquareBlockProp fun k => ¬ p k) = 1 := by
    refine Matrix.ext fun k l => ?_
    have hk := k.2
    simp only [hp, not_or] at hk
    rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.one_apply]
    simp only [blockMat, Matrix.of_apply, if_neg hk.1, if_neg hk.2, Subtype.ext_iff]
  let e : Fin 2 ≃ {k : Fin m // p k} := Equiv.ofBijective
    (fun a => if a = 0 then ⟨lo i, Or.inl rfl⟩ else ⟨hi i, Or.inr rfl⟩) ⟨fun a b h => by
      fin_cases a <;> fin_cases b <;> simp_all [lo_ne_hi, (lo_ne_hi i).symm],
    fun k => by
      rcases k.2 with h | h
      · exact ⟨0, Subtype.ext (by simp [h])⟩
      · exact ⟨1, Subtype.ext (by simp [h])⟩⟩
  rw [h1, Matrix.det_one, mul_one, ← Matrix.det_submatrix_equiv_self e]
  congr 1
  have he0 : (e 0 : Fin m) = lo i := rfl
  have he1 : (e 1 : Fin m) = hi i := rfl
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [he0, he1, Matrix.toSquareBlockProp_def, blockMat, (lo_ne_hi i).symm]

/-- A letter carries the vector of the `c k - 1` behind it to the one before it. -/
theorem blockMat_mulVec_sub_one (c : Fin m → Rˣ) (i : Fin (m - 1)) (b : Bool) :
    blockMat (colBlock b (c (lo i)) (c (hi i))) i *ᵥ
        (fun k => (c (BraidGroup.adjSwap m i k) : R) - 1) = fun k => (c k : R) - 1 := by
  have hx := Units.mul_inv (c (lo i))
  funext k
  rw [blockMat_mulVec]
  by_cases h1 : k = lo i
  · subst h1
    cases b <;> simp [blockFun_lo, colBlock, adjSwap_lo, adjSwap_hi] <;> grind
  · by_cases h2 : k = hi i
    · subst h2
      cases b <;> simp [blockFun_hi, colBlock, adjSwap_lo, adjSwap_hi] <;> grind
    · rw [blockFun_of_ne _ _ _ h1 h2]
      congr 2
      exact congrArg c (Equiv.swap_apply_of_ne_of_ne h1 h2)

/-- A coloured Burau matrix carries the vector of the `c k - 1` behind the word to the one before
it. -/
theorem colBurau_mulVec_sub_one (w : List (Fin (m - 1) × Bool)) (c : Fin m → Rˣ) :
    colBurau w c *ᵥ (fun k => (c ((strandPerm w)⁻¹ k) : R) - 1) = fun k => (c k : R) - 1 := by
  induction w generalizing c with
  | nil => simp
  | cons l w ih =>
    rw [colBurau_cons, ← Matrix.mulVec_mulVec]
    have h := ih (c ∘ BraidGroup.adjSwap m l.1)
    simp only [Function.comp_apply] at h
    rw [strandPerm_cons_inv]
    simp only [Equiv.Perm.mul_apply]
    rw [h]
    exact blockMat_mulVec_sub_one c l.1 l.2

/-- A coloured Burau matrix carries, from the left, the vector of the products of the colours
before the word to the one behind it. -/
theorem colFixedVec_vecMul_colBurau (w : List (Fin (m - 1) × Bool)) (c : Fin m → Rˣ) :
    colFixedVec c ᵥ* colBurau w c = colFixedVec (c ∘ ⇑(strandPerm w)⁻¹) := by
  induction w generalizing c with
  | nil => simp
  | cons l w ih =>
    rw [colBurau_cons, ← Matrix.vecMul_vecMul]
    have h := colFixedVec_vecMul_blockMat (c ∘ BraidGroup.adjSwap m l.1) l.1 l.2
    have hc : (c ∘ BraidGroup.adjSwap m l.1) ∘ BraidGroup.adjSwap m l.1 = c :=
      funext fun k => congrArg c (adjSwap_adjSwap _ _)
    rw [hc, Function.comp_apply, Function.comp_apply, adjSwap_hi, adjSwap_lo] at h
    rw [h, ih, comp_strandPerm_cons_inv]

end StandardForms.Torres
