/-
Adjoining a column to the matrix of an arrow.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Vertex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Adjoining a column to an edge pair

Two edge pairs with the same first vertex, in braided position, give one edge pair: the first
columns are joined, and the row `d` is replaced by `d (1 + (q - q⁻¹) X D)`.

* `QuantumGroup.QuiverFrobenius.colCons`, `rowCons`: a matrix with one more column or row.
* `QuantumGroup.QuiverFrobenius.IsColumnPair`: what the joined matrices need.
* `QuantumGroup.QuiverFrobenius.IsColumnPair.isEdgePair`: they form an edge pair.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] (q : kˣ) {B : Type*} [Ring B] [Algebra k B] {N M : ℕ}

section Entries

variable {m : Type*}

theorem rMat_mul_apply (Z : Matrix (Fin N × Fin N) m B) (i j : Fin N) (z : m) :
    (rMat q N * Z : Matrix (Fin N × Fin N) m B) (i, j) z = glRDiag q i j • Z (i, j) z + glROff q i j • Z (j, i) z := by
  rw [Matrix.mul_apply]
  simpa [rMat, Algebra.smul_def] using sum_glRMatrix_mul q (i, j) fun y => Z y z

theorem mul_rMat_apply (Z : Matrix m (Fin N × Fin N) B) (z : m) (a b : Fin N) :
    (Z * rMat q N : Matrix m _ B) z (a, b) =
      glRDiag q a b • Z z (a, b) + glROff q b a • Z z (b, a) := by
  simp only [Matrix.mul_apply, rMat, Matrix.map_apply, ← Algebra.commutes, ← Algebra.smul_def,
    glRMatrix_apply_eq, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
  have h : ∀ x : Fin N × Fin N, (a, b) = Prod.swap x ↔ (b, a) = x := fun x => by
    obtain ⟨i, j⟩ := x
    simp [Prod.ext_iff, and_comm]
  simp [h]

theorem mul_rMat21_apply (Z : Matrix m (Fin N × Fin N) B) (z : m) (a b : Fin N) :
    (Z * rMat21 q N : Matrix m _ B) z (a, b) =
      glRDiag q b a • Z z (a, b) + glROff q a b • Z z (b, a) := by
  have h : (Z * rMat21 q N : Matrix m _ B) z (a, b) =
      ((Z.submatrix id Prod.swap * rMat q N : Matrix m _ B)) z (b, a) := by
    simp only [Matrix.mul_apply, submatrix_apply, id]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun x => rfl
  rw [h, mul_rMat_apply]
  rfl

theorem glRDiag_succ (a b : Fin M) : glRDiag q a.succ b.succ = glRDiag q a b := by
  simp [glRDiag]

theorem glRDiag_zero_succ (b : Fin M) : glRDiag q (0 : Fin (M + 1)) b.succ = 1 := by
  simp [glRDiag, eq_comm, Fin.succ_ne_zero]

theorem glRDiag_succ_zero (b : Fin M) : glRDiag q b.succ (0 : Fin (M + 1)) = 1 := by
  simp [glRDiag, Fin.succ_ne_zero]

theorem glRDiag_self (a : Fin M) : glRDiag q a a = (q : k) := if_pos rfl

theorem glROff_succ (a b : Fin M) : glROff q a.succ b.succ = glROff q a b := by
  simp [glROff]

theorem glROff_zero (b : Fin (M + 1)) : glROff q (0 : Fin (M + 1)) b = 0 := by
  simp [glROff]

theorem glROff_succ_zero (b : Fin M) :
    glROff q b.succ (0 : Fin (M + 1)) = (q : k) - ↑q⁻¹ := by
  simp [glROff]

end Entries

variable {q}

/-- The `R₂`-sandwich in the mixed relation of an edge, entrywise. -/
theorem dx_apply {L : ℕ} (D : Matrix (Fin L) (Fin N) B) (X : Matrix (Fin N) (Fin M) B)
    (i : Fin N) (b : Fin L) (a : Fin M) (j : Fin N) :
    (legTwo N D * rMat q⁻¹ N * legOne X N : Matrix (Fin N × Fin L) (Fin M × Fin N) B) (i, b) (a, j) =
      glRDiag q⁻¹ i j • (D b j * X i a) +
        if i = j then ∑ e, glROff q⁻¹ i e • (D b e * X e a) else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [legTwo, one_kronecker_apply, ite_mul, zero_mul, rMat_mul_apply, legOne,
    kronecker_one_apply, mul_add, mul_smul_comm, mul_ite, mul_zero, smul_ite, smul_zero]
  simp only [← Finset.ite_sum_zero, Finset.sum_add_distrib]
  rcases eq_or_ne i j with rfl | hij <;> simp_all

theorem xd_apply {L : ℕ} (X : Matrix (Fin N) (Fin M) B) (D : Matrix (Fin M) (Fin L) B)
    (i : Fin N) (b : Fin M) (a : Fin M) (j : Fin L) :
    (legOne X M * rMat q M * legTwo M D : Matrix (Fin N × Fin M) (Fin M × Fin L) B) (i, b) (a, j) =
      glRDiag q a b • (X i a * D b j) +
        if a = b then ∑ e, glROff q e a • (X i e * D e j) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [legOne, legTwo, one_kronecker_apply, mul_rMat_apply, kronecker_one_apply, add_mul,
    smul_mul_assoc, ite_mul, zero_mul, mul_ite, mul_zero, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib, eq_comm]

/-- The first column `x` put before those of `X`. -/
def colCons (x : Matrix (Fin N) (Fin 1) B) (X : Matrix (Fin N) (Fin M) B) :
    Matrix (Fin N) (Fin (M + 1)) B :=
  Matrix.of fun i => Fin.cons (x i 0) (X i)

/-- The first row `w` put before those of `D`. -/
def rowCons (w : Matrix (Fin 1) (Fin N) B) (D : Matrix (Fin M) (Fin N) B) :
    Matrix (Fin (M + 1)) (Fin N) B :=
  Matrix.of (Fin.cons (w 0) D : Fin (M + 1) → Fin N → B)

omit [Ring B] in
@[simp] theorem colCons_zero (x : Matrix (Fin N) (Fin 1) B) (X : Matrix (Fin N) (Fin M) B) (i) :
    colCons x X i 0 = x i 0 := rfl

omit [Ring B] in
@[simp] theorem colCons_succ (x : Matrix (Fin N) (Fin 1) B) (X : Matrix (Fin N) (Fin M) B)
    (i) (a : Fin M) : colCons x X i a.succ = X i a := rfl

omit [Ring B] in
@[simp] theorem rowCons_zero (w : Matrix (Fin 1) (Fin N) B) (D : Matrix (Fin M) (Fin N) B) (j) :
    rowCons w D 0 j = w 0 j := rfl

omit [Ring B] in
@[simp] theorem rowCons_succ (w : Matrix (Fin 1) (Fin N) B) (D : Matrix (Fin M) (Fin N) B)
    (a : Fin M) (j) : rowCons w D a.succ j = D a j := rfl

variable (q)

/-- The equations between a column `x`, a row `w` and an edge pair `X`, `D` under which the
joined matrices form an edge pair. -/
structure IsColumnPair (x : Matrix (Fin N) (Fin 1) B) (w : Matrix (Fin 1) (Fin N) B)
    (X : Matrix (Fin N) (Fin M) B) (D : Matrix (Fin M) (Fin N) B) : Prop where
  pair : IsEdgePair q X D
  xx : rMat q N * legTwo N x * legOne x 1 = legOne x N * legTwo 1 x * rMat21 q 1
  ww : rMat q 1 * legTwo 1 w * legOne w N = legOne w 1 * legTwo N w * rMat21 q N
  wx : legTwo N w * rMat q⁻¹ N * legOne x N = legOne x 1 * rMat q 1 * legTwo 1 w +
    (Matrix.of fun p r => (1 + ((q : k) - (↑q⁻¹ : k)) • (X * D) : Matrix (Fin N) (Fin N) B) p.1 r.2 :
      Matrix (Fin N × Fin 1) (Fin 1 × Fin N) B)
  xX : rMat q N * legTwo N X * legOne x M = legOne x N * legTwo 1 X
  Dx : legTwo N D * rMat q⁻¹ N * legOne x N = legOne x M * legTwo 1 D
  wX : legTwo N w * rMat q⁻¹ N * legOne X N = legOne X 1 * legTwo M w
  Dw : legTwo 1 D * legOne w N = legOne w M * legTwo N D * rMat21 q N

variable {q} {x : Matrix (Fin N) (Fin 1) B} {w : Matrix (Fin 1) (Fin N) B}
  {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B}

theorem IsColumnPair.isEdgePair (h : IsColumnPair q x w X D) :
    IsEdgePair q (colCons x X) (rowCons w D) := by
  have hXX : ∀ i j a b, _ := fun i j a b => congrFun (congrFun h.pair.xx (i, j)) (a, b)
  have hxX : ∀ i j b, _ := fun i j b => congrFun (congrFun h.xX (i, j)) ((0 : Fin 1), b)
  have hxx : ∀ i j, _ := fun i j => congrFun (congrFun h.xx (i, j)) ((0 : Fin 1), (0 : Fin 1))
  have hDD : ∀ a b i j, _ := fun a b i j => congrFun (congrFun h.pair.dd (a, b)) (i, j)
  have hDw : ∀ b i j, _ := fun b i j => congrFun (congrFun h.Dw ((0 : Fin 1), b)) (i, j)
  have hww : ∀ i j, _ := fun i j => congrFun (congrFun h.ww ((0 : Fin 1), (0 : Fin 1))) (i, j)
  simp only [Matrix.mul_assoc, rMat_mul_apply, mul_rMat21_apply,
    legTwo_mul_legOne_apply, legOne_mul_legTwo_apply] at hXX hxX hxx
  simp only [Matrix.mul_assoc, rMat_mul_apply,
    mul_rMat21_apply, legTwo_mul_legOne_apply, legOne_mul_legTwo_apply] at hDD hDw hww
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨i, j⟩ ⟨a, b⟩
    rw [Matrix.mul_assoc, rMat_mul_apply]
    erw [legTwo_mul_legOne_apply, legTwo_mul_legOne_apply, mul_rMat21_apply,
      legOne_mul_legTwo_apply, legOne_mul_legTwo_apply]
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => simpa [glRDiag_self, glROff_zero] using hxx i j
      | succ b =>
        simpa [glRDiag_succ_zero, glROff_zero] using hxX i j b
    | succ a =>
      cases b using Fin.cases with
      | zero =>
        have h1 := hxX j i a
        have h2 := hxX i j a
        simp only [colCons_zero, colCons_succ, glRDiag_zero_succ, glROff_succ_zero, one_smul]
        rcases lt_trichotomy i j with hl | hl | hl
        · simp only [glRDiag, glROff, if_neg hl.ne, if_neg hl.ne', if_pos hl,
            if_neg (not_lt.2 hl.le), one_smul, zero_smul, add_zero] at h1 h2 ⊢
          linear_combination (norm := module) -h1 - ((q : k) - ↑q⁻¹) • -h2
        · subst hl
          simp only [glRDiag, glROff, lt_irrefl, if_true, if_false, zero_smul, add_zero] at h1 ⊢
          linear_combination (norm := (match_scalars <;> simp)) (-(↑q⁻¹ : k)) • h1
        · simp only [glRDiag, glROff, if_neg hl.ne, if_neg hl.ne', if_pos hl,
            if_neg (not_lt.2 hl.le), one_smul, zero_smul, add_zero] at h1 h2 ⊢
          linear_combination (norm := module) -h1
      | succ b => simpa [glRDiag_succ, glROff_succ] using hXX i j a b
  · ext ⟨a, b⟩ ⟨i, j⟩
    rw [Matrix.mul_assoc, rMat_mul_apply]
    erw [legTwo_mul_legOne_apply, legTwo_mul_legOne_apply, mul_rMat21_apply,
      legOne_mul_legTwo_apply, legOne_mul_legTwo_apply]
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => simpa [glRDiag_self, glROff_zero] using hww i j
      | succ b => simpa [glRDiag_zero_succ, glROff_zero] using hDw b i j
    | succ a =>
      cases b using Fin.cases with
      | zero =>
        have h1 := hDw a j i
        have h2 := hDw a i j
        simp only [rowCons_zero, rowCons_succ, glRDiag_succ_zero, glROff_succ_zero, one_smul]
        rcases lt_trichotomy i j with hl | hl | hl
        · simp only [glRDiag, glROff, if_neg hl.ne, if_neg hl.ne', if_pos hl,
            if_neg (not_lt.2 hl.le), one_smul, zero_smul, add_zero] at h1 h2 ⊢
          linear_combination (norm := module) ((q : k) - ↑q⁻¹) • h2 - h1
        · subst hl
          simp only [glRDiag, glROff, lt_irrefl, if_true, if_false, zero_smul, add_zero] at h1 ⊢
          linear_combination (norm := (match_scalars <;> simp; ring_nf)) (-(↑q⁻¹ : k)) • h1
        · simp only [glRDiag, glROff, if_neg hl.ne, if_neg hl.ne', if_pos hl,
            if_neg (not_lt.2 hl.le), one_smul, zero_smul, add_zero] at h1 h2 ⊢
          linear_combination (norm := module) -h1
      | succ b => simpa [glRDiag_succ, glROff_succ] using hDD a b i j
  · ext ⟨i, b⟩ ⟨a, j⟩
    rw [dx_apply, Matrix.add_apply]
    erw [xd_apply]
    cases b using Fin.cases with
    | zero =>
      cases a using Fin.cases with
      | zero =>
        have h1 := congrFun (congrFun h.wx (i, (0 : Fin 1))) ((0 : Fin 1), j)
        rw [dx_apply, Matrix.add_apply, xd_apply] at h1
        simp [Fin.sum_univ_succ, glRDiag_self, flipMat,
          Matrix.mul_apply, Matrix.one_apply, Finset.smul_sum, glROff] at h1 ⊢
        rw [h1]
        abel
      | succ a =>
        have h1 := congrFun (congrFun h.wX (i, (0 : Fin 1))) (a, j)
        rw [dx_apply, legOne_mul_legTwo_apply] at h1
        simpa [glRDiag_succ_zero, flipMat, Fin.succ_ne_zero, eq_comm] using h1
    | succ b =>
      cases a using Fin.cases with
      | zero =>
        have h1 := congrFun (congrFun h.Dx (i, b)) ((0 : Fin 1), j)
        rw [dx_apply, legOne_mul_legTwo_apply] at h1
        simpa [glRDiag_zero_succ, flipMat, eq_comm, Fin.succ_ne_zero] using h1
      | succ a =>
        have h1 := congrFun (congrFun h.pair.dx (i, b)) (a, j)
        erw [dx_apply, Matrix.add_apply, xd_apply] at h1
        simpa [Fin.sum_univ_succ, glRDiag_succ, glROff_succ, glROff_zero, flipMat] using h1

end QuantumGroup.QuiverFrobenius
