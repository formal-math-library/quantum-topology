/-
Polynomials in a pair of matrices that see the off-diagonal entries in an eigenbasis.
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Off-diagonal entries in an eigenbasis, polynomially

Let `C` be a matrix with diagonal form `diag μ` in a frame in which `A` has the entries `a i j`.
The trace of `[C, A]²` is `-∑ (μ i - μ j)² a i j a j i`, and the Gram determinant of the iterated
brackets of `C ^ k` with `A` is non-zero exactly when the differences of the `μ i ^ k` are
distinct and all products `a i j a j i` with `i ≠ j` are non-zero.

## Main results

* `LowDimensionalTopology.SUnKernel.commTrace_of_diag`: the trace of the squared bracket.
* `LowDimensionalTopology.SUnKernel.pairDet_ne_zero_iff`: the criterion for the Gram determinant.
-/

open Matrix

namespace LowDimensionalTopology.SUnKernel

variable {κ R S : Type*} [Fintype κ] [DecidableEq κ] [CommRing R] [CommRing S]

/-- The trace of the square of the bracket of `C` and `A`. -/
def commTrace (C A : Matrix κ κ R) : R :=
  Matrix.trace (⁅C, A⁆ * ⁅C, A⁆)

variable (κ) in
/-- The ordered pairs of two different indices. -/
abbrev OffDiag : Type _ := {p : κ × κ // p.1 ≠ p.2}

variable (κ) in
/-- A numbering of the ordered pairs of two different indices. -/
noncomputable def pairNumber : OffDiag κ ≃ Fin (Fintype.card (OffDiag κ)) :=
  Fintype.equivFin _

/-- The Gram matrix of the trace form on the iterated brackets of `C ^ k` with `A`. -/
noncomputable def pairGram (k : ℕ) (C A : Matrix κ κ R) :
    Matrix (Fin (Fintype.card (OffDiag κ))) (Fin (Fintype.card (OffDiag κ))) R :=
  Matrix.of fun p q =>
    Matrix.trace ((⁅C ^ k, ·⁆)^[p + 1] A * (⁅C ^ k, ·⁆)^[q + 1] A)

/-- The Gram determinant of the iterated brackets of `C ^ k` with `A`. -/
noncomputable def pairDet (k : ℕ) (C A : Matrix κ κ R) : R :=
  (pairGram k C A).det

omit [DecidableEq κ] in
/-- Brackets commute with maps of rings. -/
theorem map_lie_matrix (f : R →+* S) (C A : Matrix κ κ R) :
    ⁅C, A⁆.map f = ⁅C.map f, A.map f⁆ := by
  simp only [Ring.lie_def]
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul]

omit [DecidableEq κ] in
/-- The trace of the squared bracket commutes with maps of rings. -/
theorem map_commTrace (f : R →+* S) (C A : Matrix κ κ R) :
    f (commTrace C A) = commTrace (C.map f) (A.map f) := by
  rw [commTrace, commTrace, ← map_lie_matrix, ← Matrix.map_mul]
  exact AddMonoidHom.map_trace f _

/-- The Gram determinant commutes with maps of rings. -/
theorem map_pairDet (f : R →+* S) (k : ℕ) (C A : Matrix κ κ R) :
    f (pairDet k C A) = pairDet k (C.map f) (A.map f) := by
  have hit : ∀ (l : ℕ) (D : Matrix κ κ R),
      ((⁅D, ·⁆)^[l] A).map f = (⁅D.map f, ·⁆)^[l] (A.map f) := by
    intro l D
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_lie_matrix, ih]
  rw [pairDet, pairDet, f.map_det]
  congr 1
  ext p q
  simp only [RingHom.mapMatrix_apply, map_apply, pairGram, of_apply]
  rw [show (C.map f) ^ k = (C ^ k).map f from (map_pow f.mapMatrix C k).symm, ← hit, ← hit,
    ← Matrix.map_mul]
  exact AddMonoidHom.map_trace f _

omit [DecidableEq κ] in
/-- The bracket is bilinear in multiples. -/
theorem smul_lie_smul_matrix (c a : R) (C A : Matrix κ κ R) :
    ⁅c • C, a • A⁆ = (c * a) • ⁅C, A⁆ := by
  simp only [Ring.lie_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, mul_comm a c]

omit [DecidableEq κ] in
/-- The trace of the squared bracket is homogeneous. -/
theorem commTrace_smul (c a : R) (C A : Matrix κ κ R) :
    commTrace (c • C) (a • A) = (c * a) ^ 2 * commTrace C A := by
  simp only [commTrace, smul_lie_smul_matrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, smul_eq_mul, sq]

/-- The Gram determinant is homogeneous: whether it vanishes depends only on the lines of the
two matrices. -/
theorem pairDet_smul_ne_zero_iff [IsDomain R] {c a : R} (hc : c ≠ 0) (ha : a ≠ 0) (k : ℕ)
    (C A : Matrix κ κ R) : pairDet k (c • C) (a • A) ≠ 0 ↔ pairDet k C A ≠ 0 := by
  have hit : ∀ l : ℕ, (⁅(c ^ k) • C ^ k, ·⁆)^[l] (a • A) =
      ((c ^ k) ^ l * a) • (⁅C ^ k, ·⁆)^[l] A := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, smul_lie_smul_matrix]
      congr 1; ring
  have hG : pairGram k (c • C) (a • A) =
      Matrix.of fun (p q : Fin (Fintype.card (OffDiag κ))) => ((c ^ k) ^ ((p : ℕ) + 1) * a) *
        ((Matrix.of fun (p q : Fin (Fintype.card (OffDiag κ))) =>
          ((c ^ k) ^ ((q : ℕ) + 1) * a) * pairGram k C A p q) p q) := by
    ext p q
    simp only [pairGram, of_apply, smul_pow, hit, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_smul, smul_eq_mul, mul_assoc]
    ring
  rw [pairDet, pairDet, hG, Matrix.det_mul_column, Matrix.det_mul_row, ne_eq, ne_eq,
    mul_eq_zero, mul_eq_zero, not_iff_not]
  have hne : ∏ p : Fin (Fintype.card (OffDiag κ)), (c ^ k) ^ ((p : ℕ) + 1) * a ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p _ => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hc)) ha
  simp [hne]

omit [DecidableEq κ] in
/-- The bracket with a diagonal matrix multiplies the entries by the differences. -/
theorem lie_diagonal_apply [DecidableEq κ] (μ : κ → R) (A : Matrix κ κ R) (i j : κ) :
    ⁅diagonal μ, A⁆ i j = (μ i - μ j) * A i j := by
  simp [Ring.lie_def, diagonal_mul, mul_diagonal]
  ring

section Frame

variable {C A : Matrix κ κ R} {P : Matrix κ κ R} {μ : κ → R} (hP : IsUnit P.det)
  (hC : C * P = P * diagonal μ)

include hP hC in
/-- In a frame in which `C` is diagonal the iterated brackets of a power of `C` are computed
entrywise. -/
theorem iterate_bracket_frame (k l : ℕ) :
    P⁻¹ * (⁅C ^ k, ·⁆)^[l] A * P =
      Matrix.of fun i j => (μ i ^ k - μ j ^ k) ^ l * (P⁻¹ * A * P) i j := by
  have hD : P⁻¹ * C ^ k * P = diagonal (fun i => μ i ^ k) := by
    have h : ∀ e : ℕ, C ^ e * P = P * diagonal (fun i => μ i ^ e) := by
      intro e
      induction e with
      | zero => simp
      | succ e ih =>
        rw [pow_succ, mul_assoc, hC, ← mul_assoc, ih, mul_assoc, diagonal_mul_diagonal]
        simp [pow_succ]
    rw [mul_assoc, h, ← mul_assoc, nonsing_inv_mul _ hP, one_mul]
  induction l with
  | zero => ext i j; simp
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    have : P⁻¹ * ⁅C ^ k, (⁅C ^ k, ·⁆)^[l] A⁆ * P =
        ⁅P⁻¹ * C ^ k * P, P⁻¹ * (⁅C ^ k, ·⁆)^[l] A * P⁆ := by
      simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
      simp only [← mul_assoc P P⁻¹, mul_nonsing_inv _ hP, one_mul]
    rw [this, hD, ih]
    ext i j
    rw [lie_diagonal_apply, of_apply, of_apply, pow_succ]
    ring

include hP hC in
/-- The trace of the squared bracket in the eigenframe. -/
theorem commTrace_of_diag :
    commTrace C A =
      -∑ i, ∑ j, (μ i - μ j) ^ 2 * ((P⁻¹ * A * P) i j * (P⁻¹ * A * P) j i) := by
  have h1 := iterate_bracket_frame (A := A) hP hC 1 1
  simp only [pow_one, Function.iterate_one] at h1
  have htr : Matrix.trace (P⁻¹ * ⁅C, A⁆ * P * (P⁻¹ * ⁅C, A⁆ * P)) = commTrace C A := by
    rw [show P⁻¹ * ⁅C, A⁆ * P * (P⁻¹ * ⁅C, A⁆ * P) =
        P⁻¹ * (⁅C, A⁆ * ⁅C, A⁆) * P by
      simp only [mul_assoc]; rw [← mul_assoc P P⁻¹, mul_nonsing_inv _ hP, one_mul]]
    rw [trace_mul_comm, ← mul_assoc, mul_nonsing_inv _ hP, one_mul, commTrace]
  rw [← htr, h1, Matrix.trace, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [of_apply]
  ring

include hP hC in
/-- The Gram matrix in the eigenframe is a product of two Vandermonde matrices and the diagonal
of the products of opposite entries. -/
theorem pairGram_of_diag (k : ℕ) :
    pairGram k C A =
      (Matrix.of fun (p : Fin (Fintype.card (OffDiag κ))) (e : OffDiag κ) =>
         (μ e.1.1 ^ k - μ e.1.2 ^ k) ^ ((p : ℕ) + 1)) *
        diagonal (fun e : OffDiag κ =>
          (P⁻¹ * A * P) e.1.1 e.1.2 * (P⁻¹ * A * P) e.1.2 e.1.1) *
        Matrix.of fun (e : OffDiag κ) (q : Fin (Fintype.card (OffDiag κ))) =>
           (μ e.1.2 ^ k - μ e.1.1 ^ k) ^ ((q : ℕ) + 1) := by
  ext p q
  have htr : ∀ X Y : Matrix κ κ R,
      Matrix.trace ((P⁻¹ * X * P) * (P⁻¹ * Y * P)) = Matrix.trace (X * Y) := by
    intro X Y
    rw [show P⁻¹ * X * P * (P⁻¹ * Y * P) = P⁻¹ * (X * Y) * P by
      simp only [mul_assoc]; rw [← mul_assoc P P⁻¹, mul_nonsing_inv _ hP, one_mul],
      trace_mul_comm, ← mul_assoc, mul_nonsing_inv _ hP, one_mul]
  rw [pairGram, of_apply, ← htr, iterate_bracket_frame hP hC, iterate_bracket_frame hP hC]
  generalize P⁻¹ * A * P = B
  simp only [Matrix.trace, diag_apply, mul_apply, of_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Fintype.sum_prod_type' (f := fun i j => (μ i ^ k - μ j ^ k) ^ ((p : ℕ) + 1) *
    B i j * ((μ j ^ k - μ i ^ k) ^ ((q : ℕ) + 1) * B j i)),
    ← Fintype.sum_subtype_add_sum_subtype (fun e : κ × κ => e.1 ≠ e.2)]
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {e : κ × κ // ¬ e.1 ≠ e.2})) fun e _ => by
    obtain ⟨⟨i, j⟩, hij⟩ := e
    obtain rfl : i = j := not_not.1 hij
    simp, add_zero]
  exact Finset.sum_congr rfl fun e _ => by ring

include hP hC in
/-- The Gram determinant is non-zero exactly when the differences of the `k`-th powers of the
eigenvalues are distinct, none is zero, and every product of opposite entries is non-zero. -/
theorem pairDet_ne_zero_iff [IsDomain R] (k : ℕ) :
    pairDet k C A ≠ 0 ↔
      Function.Injective (fun e : OffDiag κ => μ e.1.1 ^ k - μ e.1.2 ^ k) ∧
        (∀ e : OffDiag κ, μ e.1.1 ^ k ≠ μ e.1.2 ^ k) ∧
        ∀ e : OffDiag κ, (P⁻¹ * A * P) e.1.1 e.1.2 * (P⁻¹ * A * P) e.1.2 e.1.1 ≠ 0 := by
  set ν := pairNumber κ
  set dd : Fin (Fintype.card (OffDiag κ)) → R :=
    fun s => μ (ν.symm s).1.1 ^ k - μ (ν.symm s).1.2 ^ k
  set pr : Fin (Fintype.card (OffDiag κ)) → R := fun s =>
    (P⁻¹ * A * P) (ν.symm s).1.1 (ν.symm s).1.2 * (P⁻¹ * A * P) (ν.symm s).1.2 (ν.symm s).1.1
  have hG : pairGram k C A =
      (Matrix.of fun (p : Fin (Fintype.card (OffDiag κ))) s => dd s ^ ((p : ℕ) + 1)) * diagonal pr *
        Matrix.of fun s (q : Fin (Fintype.card (OffDiag κ))) => (-dd s) ^ ((q : ℕ) + 1) := by
    rw [pairGram_of_diag hP hC]
    ext p q
    simp only [mul_apply, of_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, dd, pr, neg_sub]
    exact (ν.symm.sum_comp (fun e : OffDiag κ => (μ e.1.1 ^ k - μ e.1.2 ^ k) ^ ((p : ℕ) + 1) *
      ((P⁻¹ * A * P) e.1.1 e.1.2 * (P⁻¹ * A * P) e.1.2 e.1.1) *
      (μ e.1.2 ^ k - μ e.1.1 ^ k) ^ ((q : ℕ) + 1))).symm
  have hV : ∀ v : Fin (Fintype.card (OffDiag κ)) → R,
      (Matrix.of fun s (q : Fin (Fintype.card (OffDiag κ))) => v s ^ ((q : ℕ) + 1)).det =
        (∏ s, v s) * (vandermonde v).det := fun v => by
    rw [show (Matrix.of fun s (q : Fin (Fintype.card (OffDiag κ))) => v s ^ ((q : ℕ) + 1)) =
      Matrix.of fun s q => v s * vandermonde v s q from ext fun s q => by
        simp [vandermonde, pow_succ, mul_comm], det_mul_column]
  rw [pairDet, hG, det_mul, det_mul, det_diagonal, hV,
    show (Matrix.of fun (p : Fin (Fintype.card (OffDiag κ))) s => dd s ^ ((p : ℕ) + 1)) =
      (Matrix.of fun s (q : Fin (Fintype.card (OffDiag κ))) => dd s ^ ((q : ℕ) + 1))ᵀ from rfl,
    det_transpose, hV]
  rw [mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff,
    det_vandermonde_ne_zero_iff, det_vandermonde_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff]
  constructor
  · rintro ⟨⟨⟨hd, hinj⟩, hp⟩, -, -⟩
    refine ⟨fun e e' h => ν.injective (hinj (by simpa [dd] using h)), fun e => ?_, fun e => ?_⟩
    · simpa [dd, sub_eq_zero] using hd (ν e) (Finset.mem_univ _)
    · simpa [pr] using hp (ν e) (Finset.mem_univ _)
  · rintro ⟨hinj, hd, hp⟩
    have hdd : Function.Injective dd := hinj.comp ν.symm.injective
    exact ⟨⟨⟨fun s _ => sub_ne_zero.2 (hd _), hdd⟩, fun s _ => hp _⟩,
      fun s _ => neg_ne_zero.2 (sub_ne_zero.2 (hd _)), neg_injective.comp hdd⟩

end Frame

end LowDimensionalTopology.SUnKernel
