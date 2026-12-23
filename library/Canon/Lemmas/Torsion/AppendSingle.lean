/-
Square matrices made of given columns followed by standard basis vectors.
-/
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Maps

/-!
# Columns followed by standard basis vectors

For the torsion of a based complex one takes determinants of sequences of vectors of the form
`∂(b_{i+1}) b_i`, where the `b_i` are sequences of basis vectors.  In coordinates such a sequence
is a square matrix whose first columns are given vectors and whose last columns are standard
basis vectors.

* `Torsion.appendSingleMatrix h u t`: the matrix `[u | E_t]`.
* `Torsion.surjective_mulVec_of_det_submatrix_ne_zero`,
  `Torsion.injective_mulVec_of_det_appendSingleMatrix_ne_zero`: a matrix over a field with a
  non-zero maximal minor of columns is onto, and one whose columns can be completed by standard
  basis vectors to an invertible matrix is one-to-one.
-/

namespace Torsion

/-- The square matrix `[u | E_t]` of size `n = p + q` whose first `p` columns are the vectors
`u a` and whose last `q` columns are the standard basis vectors with the indices `t a`. -/
def appendSingleMatrix {R : Type*} [Zero R] [One R] {n p q : ℕ} (h : p + q = n)
    (u : Fin p → Fin n → R) (t : Fin q → Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    Fin.addCases (fun a => u a i) (fun a => if i = t a then 1 else 0) (Fin.cast h.symm j)

variable {R : Type*} [Zero R] [One R] {n p q : ℕ} (h : p + q = n) (u : Fin p → Fin n → R)
  (t : Fin q → Fin n)

/-- The first columns of `[u | E_t]` are the vectors `u a`. -/
theorem appendSingleMatrix_castAdd (i : Fin n) (a : Fin p) :
    appendSingleMatrix h u t i (Fin.cast h (Fin.castAdd q a)) = u a i := by
  simp [appendSingleMatrix]

/-- The last columns of `[u | E_t]` are the standard basis vectors with the indices `t a`. -/
theorem appendSingleMatrix_natAdd (i : Fin n) (a : Fin q) :
    appendSingleMatrix h u t i (Fin.cast h (Fin.natAdd p a)) = if i = t a then 1 else 0 := by
  simp [appendSingleMatrix]

section Field

variable {F : Type*} [Field F]

/-- A matrix with a non-zero maximal minor made of columns is onto. -/
theorem surjective_mulVec_of_det_submatrix_ne_zero {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n F) (s : m → n)
    (h : (A.submatrix id s).det ≠ 0) : Function.Surjective A.mulVec := by
  intro x
  have hu : IsUnit (A.submatrix id s).det := isUnit_iff_ne_zero.2 h
  set y' := (A.submatrix id s)⁻¹.mulVec x with hy'
  refine ⟨fun j => ∑ a, if s a = j then y' a else 0, ?_⟩
  have h1 : A.mulVec (fun j => ∑ a, if s a = j then y' a else 0) =
      (A.submatrix id s).mulVec y' := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  rw [h1, hy', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

/-- If the columns of a matrix, followed by standard basis vectors, form a square matrix with
non-zero determinant, then the matrix is one-to-one. -/
theorem injective_mulVec_of_det_appendSingleMatrix_ne_zero {n p q : ℕ} (h : p + q = n)
    (A : Matrix (Fin n) (Fin p) F) (t : Fin q → Fin n)
    (hdet : (appendSingleMatrix h (fun a i => A i a) t).det ≠ 0) :
    Function.Injective A.mulVec := by
  have key : ∀ x : Fin p → F, A.mulVec x = 0 → x = 0 := by
    intro x hx
    have h1 : (appendSingleMatrix h (fun a i => A i a) t).mulVec
        (fun j => Fin.addCases x (fun _ => (0 : F)) (Fin.cast h.symm j)) = 0 := by
      funext i
      have h2 : ∑ j : Fin n, appendSingleMatrix h (fun a i => A i a) t i j *
            Fin.addCases (motive := fun _ => F) x (fun _ => (0 : F)) (Fin.cast h.symm j) =
          ∑ j : Fin (p + q), appendSingleMatrix h (fun a i => A i a) t i (Fin.cast h j) *
            Fin.addCases (motive := fun _ => F) x (fun _ => (0 : F)) j :=
        (Fintype.sum_equiv (finCongr h) _ _ fun j => by simp).symm
      have h3 : A.mulVec x i = 0 := congrFun hx i
      simp only [Matrix.mulVec, dotProduct] at h3 ⊢
      rw [h2, Fin.sum_univ_add]
      simp only [appendSingleMatrix_castAdd, appendSingleMatrix_natAdd, Fin.addCases_left,
        Fin.addCases_right, mul_zero, Finset.sum_const_zero, add_zero]
      exact h3
    have h4 := Matrix.eq_zero_of_mulVec_eq_zero hdet h1
    funext a
    have h5 := congrFun h4 (Fin.cast h (Fin.castAdd q a))
    simpa using h5
  intro x y hxy
  have := key (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self])
  exact sub_eq_zero.1 this

end Field

/-- A maximal minor made of columns vanishes when a column is chosen twice. -/
theorem det_submatrix_id_eq_zero_of_not_injective {R : Type*} [CommRing R] {m n : Type*}
    [Fintype m] [DecidableEq m] (A : Matrix m n R) (s : m → n) (hs : ¬ Function.Injective s) :
    (A.submatrix id s).det = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, s i = s j ∧ i ≠ j := by
    by_contra hall
    exact hs fun i j h => by_contra fun hne => hall ⟨i, j, h, hne⟩
  exact Matrix.det_zero_of_column_eq hne fun k => by simp [hij]

/-- A maximal minor made of rows vanishes when a row is chosen twice. -/
theorem det_submatrix_eq_zero_of_not_injective {R : Type*} [CommRing R] {m n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix m n R) (s : n → m) (hs : ¬ Function.Injective s) :
    (A.submatrix s id).det = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, s i = s j ∧ i ≠ j := by
    by_contra hall
    exact hs fun i j h => by_contra fun hne => hall ⟨i, j, h, hne⟩
  exact Matrix.det_zero_of_row_eq hne (by ext k; simp [hij])

/-- A ring homomorphism applied to the matrix `[u | E_t]`. -/
theorem appendSingleMatrix_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n p q : ℕ}
    (h : p + q = n) (u : Fin p → Fin n → R) (t : Fin q → Fin n) :
    (appendSingleMatrix h u t).map φ = appendSingleMatrix h (fun a i => φ (u a i)) t := by
  ext i j
  obtain ⟨j', rfl⟩ : ∃ j' : Fin (p + q), j = Fin.cast h j' := ⟨Fin.cast h.symm j, by simp⟩
  induction j' using Fin.addCases with
  | left a => simp [appendSingleMatrix_castAdd]
  | right a =>
    simp only [Matrix.map_apply, appendSingleMatrix_natAdd]
    split_ifs <;> simp

/-- If a ring homomorphism to a field does not kill an element of the ideal generated by a
family, it does not kill the family. -/
theorem exists_map_ne_zero_of_mem_span {R F : Type*} [CommRing R] [Field F] (φ : R →+* F)
    {ι : Type*} (d : ι → R) {x : R} (hx : x ∈ Ideal.span (Set.range d)) (hφ : φ x ≠ 0) :
    ∃ i, φ (d i) ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  have hle : Ideal.span (Set.range d) ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hall i
  exact hφ (hle hx)

end Torsion
