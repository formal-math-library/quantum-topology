/-
The hexagon of the quotient by a constant line of a normalised hexagon.
-/
import Canon.Lemmas.Ptolemy.Hexagon.Frames
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The quotient of a hexagon by its first line

A hexagon of size `m + 1` is normalised when the frames between the second and third vertex are
diagonal and antidiagonal and the first column at the first vertex is `(1, …, 1)`. Projecting
along that column gives a hexagon of size `m`, again of this shape at the last two vertices.

## Main definitions

* `Ptolemy.differenceMatrix`: the projection along `(1, …, 1)`.
* `Ptolemy.Hexagon.quotient`: the hexagon of the quotient.

## Main results

* `Ptolemy.Hexagon.logMinor_quotient`: its minors.
* `Ptolemy.Hexagon.form_eq_quotient`: the change of the form.
-/

noncomputable section

open Matrix Finset

namespace Ptolemy

open Jet

variable {m : ℕ}

/-- The projection of vectors along `(1, …, 1)`: differences of consecutive entries. -/
def differenceMatrix (R : Type*) [Ring R] (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) R :=
  Matrix.of fun i r => (if r = i.castSucc then 1 else 0) - if r = i.succ then 1 else 0

/-- The inclusion of the vectors with last entry zero, inverse to the differences. -/
def headSums (m : ℕ) : Matrix (Fin (m + 1)) (Fin m) ℂ :=
  Matrix.of fun r i => if (r : ℕ) ≤ i then 1 else 0

/-- The inclusion of the vectors with first entry zero, inverse to the differences. -/
def tailSums (m : ℕ) : Matrix (Fin (m + 1)) (Fin m) ℂ :=
  Matrix.of fun r i => if (i : ℕ) < r then -1 else 0

/-- A column of ones. -/
def onesColumn (m : ℕ) : Matrix (Fin (m + 1)) (Fin 1) ℂ := Matrix.of fun _ _ => 1

/-- The row picking one entry. -/
def entryRow (r : Fin (m + 1)) : Matrix (Fin 1) (Fin (m + 1)) ℂ :=
  Matrix.of fun _ s => if s = r then 1 else 0

lemma differenceMatrix_mul_apply {R : Type*} [Ring R] {μ : Type*}
    (X : Matrix (Fin (m + 1)) μ R) (i : Fin m) (k : μ) :
    (differenceMatrix R m * X) i k = X i.castSucc k - X i.succ k := by
  simp [differenceMatrix, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib]

lemma const_differenceMatrix : const (differenceMatrix ℂ m) = differenceMatrix Jet m := by
  refine Matrix.ext fun i r => ?_
  by_cases h1 : r = i.castSucc <;> by_cases h2 : r = i.succ <;>
    simp [const, differenceMatrix, h1, h2, Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne']

lemma entryRow_mul_apply {μ : Type*} (r : Fin (m + 1)) (X : Matrix (Fin (m + 1)) μ ℂ)
    (a : Fin 1) (k : μ) : (entryRow r * X) a k = X r k := by
  simp [entryRow, Matrix.mul_apply]

/-- A matrix with equal neighbouring rows and one zero row vanishes. -/
lemma eq_zero_of_differenceMatrix_mul {R : Type*} [Ring R] {μ : Type*}
    {X : Matrix (Fin (m + 1)) μ R} (h : differenceMatrix R m * X = 0) {r : Fin (m + 1)}
    (hr : ∀ k, X r k = 0) : X = 0 := by
  have key : ∀ s k, X s k = X 0 k := by
    intro s k
    induction s using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← ih, ← sub_eq_zero, ← neg_sub, ← differenceMatrix_mul_apply, h]
      simp
  refine Matrix.ext fun s k => ?_
  rw [key, ← key r, hr]
  rfl

lemma differenceMatrix_mul_ones : differenceMatrix ℂ m * onesColumn m = 0 := by
  refine Matrix.ext fun i k => ?_
  simp [differenceMatrix_mul_apply, onesColumn]

lemma differenceMatrix_mul_headSums : differenceMatrix ℂ m * headSums m = 1 := by
  refine Matrix.ext fun i k => ?_
  simp only [differenceMatrix_mul_apply, headSums, of_apply, Fin.val_castSucc, Fin.val_succ,
    one_apply, Fin.ext_iff]
  split_ifs <;> first | omega | simp

lemma differenceMatrix_mul_tailSums : differenceMatrix ℂ m * tailSums m = 1 := by
  refine Matrix.ext fun i k => ?_
  simp only [differenceMatrix_mul_apply, tailSums, of_apply, Fin.val_castSucc, Fin.val_succ,
    one_apply, Fin.ext_iff]
  split_ifs <;> first | omega | simp

lemma entryRow_last_mul_headSums : entryRow (Fin.last m) * headSums m = 0 := by
  refine Matrix.ext fun a k => ?_
  simp [entryRow_mul_apply, headSums, not_le.2 k.2]

lemma entryRow_zero_mul_tailSums : entryRow (0 : Fin (m + 1)) * tailSums m = 0 := by
  refine Matrix.ext fun a k => ?_
  simp [entryRow_mul_apply, tailSums]

lemma mul_differenceMatrix_add (j : Matrix (Fin (m + 1)) (Fin m) ℂ) (r : Fin (m + 1))
    (hj : differenceMatrix ℂ m * j = 1) (hr : entryRow r * j = 0) :
    j * differenceMatrix ℂ m + onesColumn m * entryRow r = 1 := by
  rw [← sub_eq_zero]
  refine eq_zero_of_differenceMatrix_mul ?_ (r := r) fun k => ?_
  · rw [Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, hj, ← Matrix.mul_assoc,
      differenceMatrix_mul_ones]
    simp
  · refine (entryRow_mul_apply r _ (0 : Fin 1) k).symm.trans ?_
    rw [Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, hr,
      ← Matrix.mul_assoc, Matrix.mul_one]
    simp [Matrix.mul_apply, entryRow, onesColumn]

lemma const_mul {ι κ μ : Type*} [Fintype κ] (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    const (A * B) = const A * const B := by
  refine Matrix.ext fun a b => ?_
  simp [const, Matrix.mul_apply, ← TrivSqZeroExt.inl_mul,
    TrivSqZeroExt.inl_sum]

lemma const_one {ι : Type*} [DecidableEq ι] : const (1 : Matrix ι ι ℂ) = 1 := by
  refine Matrix.ext fun a b => ?_
  by_cases h : a = b <;> simp [const, one_apply, h]

lemma isUnit_det_const {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℂ}
    (h : IsUnit C.det) : IsUnit (const C).det := by
  rw [isUnit_det_iff, matValue_const]
  exact h

/-- Constant translations on the right keep logarithmic derivatives. -/
lemma matDlog_mul_const {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι Jet}
    {C : Matrix ι ι ℂ} (hA : IsUnit A.det) (hC : IsUnit C.det) (i : Fin 2) :
    matDlog (A * const C) i = matDlog A i := by
  rw [matDlog_mul hA (isUnit_det_const hC)]
  simp [matDlog]

/-- Constant translations on the left keep the pairing. -/
lemma traceWedge_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι Jet}
    {C : Matrix ι ι ℂ} (hA : IsUnit A.det) (hB : IsUnit B.det) (hC : IsUnit C.det) :
    traceWedge (const C * A) (const C * B) = traceWedge A B := by
  rw [traceWedge_mul (isUnit_det_const hC) hA hB]
  simp [translationTerm, matDlog]

/-- Reversal of the order of the basis. -/
def revMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix Fin.rev id

lemma isUnit_det_revMatrix (n : ℕ) : IsUnit (revMatrix n).det := by
  rw [revMatrix, show ((1 : Matrix (Fin n) (Fin n) ℂ)).submatrix Fin.rev id =
    (1 : Matrix (Fin n) (Fin n) ℂ).submatrix (Fin.revPerm : Equiv.Perm (Fin n)) id from rfl,
    det_permute, det_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;>
    simp [h]

lemma submatrix_rev_eq_const_mul {n : ℕ} {μ : Type*} (X : Matrix (Fin n) μ Jet) :
    X.submatrix Fin.rev id = const (revMatrix n) * X := by
  refine Matrix.ext fun i k => ?_
  simp [const, revMatrix, Matrix.mul_apply, one_apply, apply_ite TrivSqZeroExt.inl]

/-- The pairing of a diagonal and an antidiagonal frame. -/
lemma traceWedge_diagonal_rev {n : ℕ} {v w : Fin n → Jet} (hv : ∀ i, IsUnit (v i))
    (hw : ∀ i, IsUnit (w i)) :
    traceWedge (diagonal v) ((diagonal w).submatrix Fin.rev id) =
      ∑ i, wedge (dlog (v i)) (dlog (w (Fin.rev i))) := by
  have hdet : ∀ u : Fin n → Jet, (∀ i, IsUnit (u i)) → IsUnit (diagonal u).det := fun u hu => by
    rw [det_diagonal]
    exact IsUnit.prod_iff.2 fun i _ => hu i
  have e : (diagonal w).submatrix Fin.rev id =
      diagonal (fun i => w (Fin.rev i)) * const (revMatrix n) := by
    refine Matrix.ext fun i k => ?_
    simp only [submatrix_apply, id_eq, diagonal_apply, diagonal_mul, const, revMatrix, map_apply,
      one_apply]
    split_ifs with h <;> simp [h]
  have h1 := hdet _ hv
  have h2 := hdet _ fun i => hw (Fin.rev i)
  rw [e]
  simp only [traceWedge, matDlog_mul_const h2 (isUnit_det_revMatrix n)]
  show traceWedge (diagonal v) (diagonal fun i => w (Fin.rev i)) = _
  rw [traceWedge_blockTriangular (blockTriangular_diagonal v)
    (blockTriangular_diagonal _) h1 h2]
  simp [wedge]

/-- An upper triangular frame has the coset of its diagonal. -/
lemma sameCoset_diagonal {n : ℕ} {v : Fin n → Jet} {B : Matrix (Fin n) (Fin n) Jet}
    (hv : ∀ i, IsUnit (v i)) (hB : B.BlockTriangular id) (hd : ∀ i, B i i = v i) :
    SameCoset (diagonal v) B := by
  refine ⟨diagonal (fun i => Ring.inverse (v i)) * B,
    ⟨(blockTriangular_diagonal _).mul hB, fun i => ?_⟩, ?_⟩
  · rw [diagonal_mul, hd, Ring.inverse_mul_cancel _ (hv i)]
  · refine Matrix.ext fun i k => ?_
    rw [diagonal_mul, diagonal_mul, Ring.mul_inverse_cancel_left _ _ (hv i)]

/-- A product with an upper triangular factor on the last index. -/
lemma submatrix_mul_castSucc {R : Type*} [CommRing R] {ι : Type*} (X : Matrix ι (Fin (m + 1)) R)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) R) {f : Fin m → Fin (m + 1)}
    (h : ∀ i k, X i (Fin.last m) = 0 ∨ U (Fin.last m) (f k) = 0) :
    (X * U).submatrix id f = X.submatrix id Fin.castSucc * U.submatrix Fin.castSucc f := by
  refine Matrix.ext fun i k => ?_
  simp only [submatrix_apply, Matrix.mul_apply, id_eq, Fin.sum_univ_castSucc]
  rcases h i k with e | e <;> simp [e]

/-- A product with a factor avoiding the first index. -/
lemma submatrix_mul_succ {R : Type*} [CommRing R] {ι : Type*} (X : Matrix ι (Fin (m + 1)) R)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) R) {f : Fin m → Fin (m + 1)}
    (h : ∀ i k, X i 0 = 0 ∨ U 0 (f k) = 0) :
    (X * U).submatrix id f = X.submatrix id Fin.succ * U.submatrix Fin.succ f := by
  refine Matrix.ext fun i k => ?_
  simp only [submatrix_apply, Matrix.mul_apply, id_eq, Fin.sum_univ_succ]
  rcases h i k with e | e <;> simp [e]

namespace Hexagon

/-- The hexagon of the quotient by the line through `(1, …, 1)`. -/
def quotient (H : Hexagon (m + 1)) (d q : Fin (m + 1) → Jet) : Hexagon m where
  A01 := (differenceMatrix Jet m * H.A01).submatrix id Fin.succ
  A02 := (differenceMatrix Jet m * H.A02).submatrix id Fin.succ
  A10 := (differenceMatrix Jet m * H.A10).submatrix id Fin.castSucc
  A20 := (differenceMatrix Jet m * H.A20).submatrix id Fin.castSucc
  A12 := diagonal fun i => d i.castSucc
  A21 := (diagonal fun i => -q i.castSucc).submatrix Fin.rev id

variable {H : Hexagon (m + 1)} {d q : Fin (m + 1) → Jet} (hH : H.IsGeneric)
  (h12 : H.A12 = diagonal d) (h21 : H.A21 = (diagonal q).submatrix Fin.rev id)
  (hx : ∀ r, H.A01 r 0 = 1)

include hH hx in
lemma col_zero_eq (i : Fin m) :
    (differenceMatrix Jet m * H.A01) i 0 = 0 ∧ (differenceMatrix Jet m * H.A02) i 0 = 0 ∧
      (differenceMatrix Jet m * H.A10) i (Fin.last m) = 0 ∧
      (differenceMatrix Jet m * H.A20) i (Fin.last m) = 0 ∧ ∀ r, H.A02 r 0 = 1 := by
  obtain ⟨U, hU, e2⟩ := hH.coset₀
  have h2 : ∀ r, H.A02 r 0 = 1 := fun r => by
    rw [e2, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (m + 1)) ?_ (by simp), hU.2, mul_one, hx]
    intro k _ hk
    rw [hU.1 (show (0 : Fin (m + 1)) < k from Fin.pos_iff_ne_zero.2 hk), mul_zero]
  have h01 : (differenceMatrix Jet m * H.A01) i 0 = 0 := by
    simp [differenceMatrix_mul_apply, hx]
  have h02 : (differenceMatrix Jet m * H.A02) i 0 = 0 := by
    simp [differenceMatrix_mul_apply, h2]
  refine ⟨h01, h02, ?_, ?_, h2⟩
  · obtain ⟨Z, hZ, e⟩ := hH.side₀₁
    rw [e, ← Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (m + 1)) ?_ (by simp),
      h01, zero_mul]
    intro k _ hk
    have hk' : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    rw [hZ k (Fin.last m) (by simp; omega), mul_zero]
  · obtain ⟨Z, hZ, e⟩ := hH.side₂₀
    have h := h02
    rw [e, ← Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (Fin.last m) ?_ (by simp)] at h
    · refine (IsUnit.mul_left_eq_zero ?_).1 h
      have hd : IsUnit Z.det := by
        have := hH.isUnit_det.2.2.2.2.2
        rw [e, det_mul] at this
        exact (IsUnit.mul_iff.1 this).2
      obtain ⟨V, hV⟩ := (isUnit_iff_isUnit_det Z).2 hd
      have h1 : ((↑V⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) Jet) * Z) 0 0 = 1 := by
        rw [← hV, Units.inv_mul, one_apply_eq]
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last m) ?_ (by simp)] at h1
      · exact isUnit_iff_exists_inv'.2 ⟨_, h1⟩
      · intro k _ hk
        have hk' : (k : ℕ) ≠ m := fun h => hk (Fin.ext h)
        rw [hZ k 0 (by simp; omega), mul_zero]
    · intro k _ hk
      have hk' : (k : ℕ) ≠ m := fun h => hk (Fin.ext h)
      rw [hZ k 0 (by simp; omega), mul_zero]

include hH h12 in
lemma last_row (k : Fin (m + 1)) :
    H.A10 (Fin.last m) k = (if k = Fin.last m then d (Fin.last m) else 0) ∧
      H.A12 (Fin.last m) k = if k = Fin.last m then d (Fin.last m) else 0 := by
  obtain ⟨U, hU, e⟩ := hH.coset₁.symm
  refine ⟨?_, ?_⟩
  · rw [e, h12, diagonal_mul]
    split_ifs with h
    · rw [h, hU.2, mul_one]
    · rw [show U (Fin.last m) k = 0 from hU.1 (lt_of_le_of_ne (Fin.le_last k) h), mul_zero]
  · rw [h12, diagonal_apply]
    simp [eq_comm]

include hH h21 in
lemma first_row (k : Fin (m + 1)) :
    H.A20 0 k = (if k = Fin.last m then q (Fin.last m) else 0) ∧
      H.A21 0 k = if k = Fin.last m then q (Fin.last m) else 0 := by
  obtain ⟨U, hU, e⟩ := hH.coset₂
  refine ⟨?_, ?_⟩
  · rw [e, h21, submatrix_rev_eq_const_mul, Matrix.mul_assoc, ← submatrix_rev_eq_const_mul,
      submatrix_apply, id_eq, diagonal_mul, Fin.rev_zero]
    split_ifs with h
    · rw [h, hU.2, mul_one]
    · rw [show U (Fin.last m) k = 0 from hU.1 (lt_of_le_of_ne (Fin.le_last k) h), mul_zero]
  · rw [h21, submatrix_apply, id_eq, diagonal_apply, Fin.rev_zero]
    simp [eq_comm]

include hH h12 h21 in
lemma sameCoset_quotient :
    SameCoset (diagonal fun i : Fin m => d i.castSucc)
        ((differenceMatrix Jet m * H.A12).submatrix id Fin.castSucc) ∧
      SameCoset ((diagonal fun i : Fin m => -q i.castSucc).submatrix Fin.rev id)
        ((differenceMatrix Jet m * H.A21).submatrix id Fin.castSucc) := by
  obtain ⟨hd, hq⟩ := isUnit_diag_entries hH h12 h21
  constructor
  · refine sameCoset_diagonal (fun i => hd _) (fun i k (hik : k < i) => ?_) fun i => ?_
    · have : (k : ℕ) < i := hik
      rw [submatrix_apply, id_eq, differenceMatrix_mul_apply, h12,
        diagonal_apply_ne _ (by simp [Fin.ext_iff]; omega),
        diagonal_apply_ne _ (by simp [Fin.ext_iff]; omega), sub_zero]
    · rw [submatrix_apply, id_eq, differenceMatrix_mul_apply, h12, diagonal_apply_eq,
        diagonal_apply_ne _ (by simp [Fin.ext_iff]), sub_zero]
  · have h : SameCoset (diagonal fun i : Fin m => -q i.castSucc)
        (((differenceMatrix Jet m * H.A21).submatrix id Fin.castSucc).submatrix Fin.rev id) := by
      refine sameCoset_diagonal (fun i => (hq _).neg) (fun i k (hik : k < i) => ?_) fun i => ?_
      · have : (k : ℕ) < i := hik
        simp only [submatrix_apply, id_eq, differenceMatrix_mul_apply, h21]
        rw [diagonal_apply_ne _ (by simp [Fin.ext_iff]; omega),
          diagonal_apply_ne _ (by simp [Fin.ext_iff]; omega), sub_zero]
      · simp only [submatrix_apply, id_eq, differenceMatrix_mul_apply, h21]
        rw [diagonal_apply_ne _ (by simp [Fin.ext_iff]; omega),
          show Fin.rev (Fin.rev i).succ = i.castSucc by simp [Fin.rev_succ],
          diagonal_apply_eq, zero_sub]
    obtain ⟨U, hU, e⟩ := h
    refine ⟨U, hU, ?_⟩
    rw [submatrix_rev_eq_const_mul, Matrix.mul_assoc, ← e, ← submatrix_rev_eq_const_mul]
    refine Matrix.ext fun i k => ?_
    simp [Fin.rev_rev]

/-- Prepending the first entry to the differences, a basis in which the line is the first axis. -/
def splitMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun r s => Fin.cases (entryRow (0 : Fin (m + 1)) 0 s)
    (fun i => differenceMatrix ℂ m i s) r

lemma splitMatrix_mulVec (v : Fin (m + 1) → Jet) :
    (const (splitMatrix m)).mulVec v =
      Fin.cons (v 0) fun i => (differenceMatrix Jet m).mulVec v i := by
  funext r
  induction r using Fin.cases with
  | zero => simp [splitMatrix, const, Matrix.mulVec, dotProduct, entryRow, apply_ite TrivSqZeroExt.inl]
  | succ i =>
    rw [Fin.cons_succ, ← const_differenceMatrix]
    simp [splitMatrix, const, Matrix.mulVec, dotProduct]

lemma isUnit_det_splitMatrix : IsUnit (splitMatrix m).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  apply hv
  have e : (Matrix.of fun r (_ : Fin 1) => v r) = 0 := by
    refine eq_zero_of_differenceMatrix_mul ?_ (r := 0) fun k => ?_
    · refine Matrix.ext fun i k => ?_
      simpa [splitMatrix, Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun hv' i.succ
    · simpa [splitMatrix, Matrix.mulVec, dotProduct, entryRow] using congrFun hv' 0
  funext r
  simpa using congrFun (congrFun e r) 0

include hH h12 h21 hx in
/-- The minors of the quotient. -/
lemma minor_quotient {a b c : ℕ} (h : a + b + c = m) :
    (H.quotient d q).minor a b c = (const (splitMatrix m)).det * H.minor (a + 1) b c := by
  have h0 := fun i => col_zero_eq hH hx i
  obtain ⟨hc1, hc2⟩ := sameCoset_quotient hH h12 h21
  obtain ⟨U, hU, e⟩ := hH.coset₂
  have hB20 : SameCoset ((differenceMatrix Jet m * H.A21).submatrix id Fin.castSucc)
      (H.quotient d q).A20 := by
    refine ⟨U.submatrix Fin.castSucc Fin.castSucc,
      ⟨fun i k hik => hU.1 hik, fun i => hU.2 _⟩, ?_⟩
    show (differenceMatrix Jet m * H.A20).submatrix id Fin.castSucc = _
    rw [e, ← Matrix.mul_assoc, submatrix_mul_castSucc]
    exact fun i k => Or.inr (hU.1 (Fin.castSucc_lt_last k))
  have e1 : (H.quotient d q).minor a b c = blockDet
      ![colSeq (H.quotient d q).A01,
        colSeq ((differenceMatrix Jet m * H.A12).submatrix id Fin.castSucc),
        colSeq ((differenceMatrix Jet m * H.A20).submatrix id Fin.castSucc), 0] ![a, b, c, 0] :=
    (blockDet_colSeq_congr (sameCoset_refl _) hc1 (sameCoset_refl _) h).symm
  rw [e1, minor, ← blockDet_map _ _ (show ∑ i, (![a + 1, b, c, 0] : Fin 4 → ℕ) i = m + 1 by
    simp [Fin.sum_univ_four]; omega)]
  rw [blockDet, blockDet, seqDet, seqDet, det_succ_column_zero, Finset.sum_eq_single (0 : Fin (m + 1))]
  · rw [show ((0 : Fin (m + 1)) : ℕ) = 0 from rfl, pow_zero, one_mul]
    have h00 : blockCol (fun i j => (const (splitMatrix m)).mulVec
        ((![colSeq H.A01, colSeq H.A12, colSeq H.A20, 0] : Fin 4 → ℕ → Fin (m + 1) → Jet) i j))
        ![a + 1, b, c, 0] 0 0 = 1 := by
      simp [blockCol, splitMatrix_mulVec, colSeq_apply _ (Nat.succ_pos m), hx]
    rw [of_apply, show ((0 : Fin (m + 1)) : ℕ) = 0 from rfl, h00, one_mul, Fin.succAbove_zero]
    congr 1
    refine Matrix.ext fun r k => ?_
    simp only [of_apply, submatrix_apply, Fin.val_succ]
    obtain ⟨l, j, hj, hk⟩ := exists_start_add (t := ![a, b, c, 0]) (k := k)
      (by simp [Fin.sum_univ_four]; omega)
    obtain ⟨l0, l1, l2, l3⟩ := blockStart_values ![a, b, c, 0]
    obtain ⟨s0, s1, s2, s3⟩ := blockStart_values ![a + 1, b, c, 0]
    rw [hk, blockCol_start_add _ hj]
    fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
    · rw [show blockStart ![a, b, c, 0] (0 : Fin 4) + j + 1 =
          blockStart ![a + 1, b, c, 0] 0 + (j + 1) by simp [l0, s0],
        blockCol_start_add _ (show j + 1 < ![a + 1, b, c, 0] (0 : Fin 4) by simpa using hj)]
      have hj' : j < a := hj
      simp only [splitMatrix_mulVec, Fin.cons_succ]
      simp [quotient, colSeq_apply _ (show j < m by omega), Matrix.mulVec, dotProduct,
        Matrix.mul_apply, colSeq_apply _ (show j + 1 < m + 1 by omega)]
    · rw [show blockStart ![a, b, c, 0] (1 : Fin 4) + j + 1 =
          blockStart ![a + 1, b, c, 0] 1 + j by simp [l1, s1]; omega,
        blockCol_start_add _ (show j < ![a + 1, b, c, 0] (1 : Fin 4) from hj)]
      have hj' : j < b := hj
      simp only [splitMatrix_mulVec, Fin.cons_succ]
      simp [colSeq_apply _ (show j < m by omega), Matrix.mulVec, dotProduct,
        Matrix.mul_apply, colSeq_apply _ (show j < m + 1 by omega)]
    · rw [show blockStart ![a, b, c, 0] (2 : Fin 4) + j + 1 =
          blockStart ![a + 1, b, c, 0] 2 + j by simp [l2, s2]; omega,
        blockCol_start_add _ (show j < ![a + 1, b, c, 0] (2 : Fin 4) from hj)]
      have hj' : j < c := hj
      simp only [splitMatrix_mulVec, Fin.cons_succ]
      simp [colSeq_apply _ (show j < m by omega), Matrix.mulVec, dotProduct,
        Matrix.mul_apply, colSeq_apply _ (show j < m + 1 by omega)]
    · simp at hj
  · intro r _ hr
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hr
    have : blockCol (fun i j => (const (splitMatrix m)).mulVec
        ((![colSeq H.A01, colSeq H.A12, colSeq H.A20, 0] : Fin 4 → ℕ → Fin (m + 1) → Jet) i j))
        ![a + 1, b, c, 0] 0 i.succ = 0 := by
      simp only [blockCol, Matrix.cons_val_zero, Nat.succ_pos, splitMatrix_mulVec]
      refine Eq.trans ?_ (h0 i).1
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, colSeq_apply _ (Nat.succ_pos m)]
    rw [of_apply, show ((0 : Fin (m + 1)) : ℕ) = 0 from rfl, this, mul_zero, zero_mul]
  · simp

include hH h12 h21 hx in
lemma isGeneric_quotient : (H.quotient d q).IsGeneric where
  coset₀ := by
    obtain ⟨U, hU, e⟩ := hH.coset₀
    refine ⟨U.submatrix Fin.succ Fin.succ,
      ⟨fun i k hik => hU.1 (Fin.succ_lt_succ_iff.2 hik), fun i => hU.2 _⟩, ?_⟩
    show (differenceMatrix Jet m * H.A02).submatrix id Fin.succ = _
    rw [e, ← Matrix.mul_assoc, submatrix_mul_succ]
    · rfl
    · exact fun i k => Or.inl (col_zero_eq hH hx i).1
  coset₁ := by
    refine SameCoset.trans ?_ (sameCoset_quotient hH h12 h21).1.symm
    obtain ⟨U, hU, e⟩ := hH.coset₁
    refine ⟨U.submatrix Fin.castSucc Fin.castSucc,
      ⟨fun i k hik => hU.1 hik, fun i => hU.2 _⟩, ?_⟩
    rw [e, ← Matrix.mul_assoc, submatrix_mul_castSucc]
    · rfl
    · exact fun i k => Or.inr (hU.1 (Fin.castSucc_lt_last k))
  coset₂ := by
    refine (sameCoset_quotient hH h12 h21).2.trans ?_
    obtain ⟨U, hU, e⟩ := hH.coset₂
    refine ⟨U.submatrix Fin.castSucc Fin.castSucc,
      ⟨fun i k hik => hU.1 hik, fun i => hU.2 _⟩, ?_⟩
    show (differenceMatrix Jet m * H.A20).submatrix id Fin.castSucc = _
    rw [e, ← Matrix.mul_assoc, submatrix_mul_castSucc]
    exact fun i k => Or.inr (hU.1 (Fin.castSucc_lt_last k))
  side₀₁ := by
    obtain ⟨Z, hZ, e⟩ := hH.side₀₁
    refine ⟨Z.submatrix Fin.succ Fin.castSucc, fun i k h => hZ _ _ (by simp; omega), ?_⟩
    show (differenceMatrix Jet m * H.A10).submatrix id Fin.castSucc = _
    rw [e, ← Matrix.mul_assoc, submatrix_mul_succ]
    · rfl
    · exact fun i k => Or.inl (col_zero_eq hH hx i).1
  side₁₂ := by
    obtain ⟨hd, -⟩ := isUnit_diag_entries hH h12 h21
    refine ⟨diagonal (fun i : Fin m => Ring.inverse (d i.castSucc)) *
      (diagonal fun i : Fin m => -q i.castSucc).submatrix Fin.rev id, fun i k h => ?_, ?_⟩
    · rw [diagonal_mul, submatrix_apply, id_eq, diagonal_apply_ne, mul_zero]
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
    · refine Matrix.ext fun i k => ?_
      simp only [quotient, diagonal_mul]
      rw [Ring.mul_inverse_cancel_left _ _ (hd _)]
  side₂₀ := by
    obtain ⟨Z, hZ, e⟩ := hH.side₂₀
    refine ⟨Z.submatrix Fin.castSucc Fin.succ, fun i k h => hZ _ _ (by simp; omega), ?_⟩
    show (differenceMatrix Jet m * H.A02).submatrix id Fin.succ = _
    rw [e, ← Matrix.mul_assoc, submatrix_mul_castSucc]
    · rfl
    · exact fun i k => Or.inr (hZ _ _ (by simp))
  isUnit_minor a b c h := by
    rw [minor_quotient hH h12 h21 hx h]
    exact (isUnit_det_const isUnit_det_splitMatrix).mul (hH.isUnit_minor _ _ _ (by omega))

include hH h12 h21 hx in
/-- The logarithmic derivatives of the minors of the quotient. -/
lemma logMinor_quotient {a b c : ℕ} (h : a + b + c = m) :
    (H.quotient d q).logMinor a b c = H.logMinor (a + 1) b c := by
  have hu : IsUnit (const (splitMatrix m)).det := isUnit_det_const isUnit_det_splitMatrix
  have e : (const (splitMatrix m)).det = TrivSqZeroExt.inl (splitMatrix m).det :=
    ((TrivSqZeroExt.inlHom ℂ (Fin 2 → ℂ)).map_det (splitMatrix m)).symm
  rw [logMinor, logMinor, minor_quotient hH h12 h21 hx h, dlog_mul, e, dlog_inl, zero_add]
  · exact (TrivSqZeroExt.isUnit_iff_isUnit_fst.1 hu).ne_zero
  · exact (TrivSqZeroExt.isUnit_iff_isUnit_fst.1 (hH.isUnit_minor _ b c (by omega))).ne_zero

include hH h12 h21 hx in
/-- The form of a normalised hexagon and that of its quotient. -/
theorem form_eq_quotient :
    H.form = (H.quotient d q).form
      + ∑ i, wedge (dlog (d i)) (dlog (q (Fin.rev i)))
      - ∑ i : Fin m, wedge (dlog (d i.castSucc)) (dlog (q (Fin.rev i).castSucc)) := by
  obtain ⟨h01, h10, hd12, hd21, h20, h02⟩ := hH.isUnit_det
  have hG := isGeneric_quotient hH h12 h21 hx
  obtain ⟨g01, g10, g12, g21, g20, g02⟩ := hG.isUnit_det
  obtain ⟨hc1, hc2⟩ := sameCoset_quotient hH h12 h21
  obtain ⟨hd, hq⟩ := isUnit_diag_entries hH h12 h21
  set Q := H.quotient d q with hQ
  set B12 := (differenceMatrix Jet m * H.A12).submatrix id Fin.castSucc with hB12
  set B21 := (differenceMatrix Jet m * H.A21).submatrix id Fin.castSucc with hB21
  have hu12 : IsUnit B12.det := by rw [hc1.det_eq]; exact g12
  have hu21 : IsUnit B21.det := by rw [hc2.det_eq]; exact g21
  have hone : ∀ r, H.A02 r 0 = 1 := fun r => by
    obtain ⟨U, hU, e⟩ := hH.coset₀
    rw [e, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (m + 1)) ?_ (by simp), hU.2, mul_one, hx]
    intro k _ hk
    rw [hU.1 (show (0 : Fin (m + 1)) < k from Fin.pos_iff_ne_zero.2 hk), mul_zero]
  let Ps : Matrix (Fin m) (Fin (m + 1)) ℂ := Matrix.of fun i r => if r = i.succ then 1 else 0
  let Pc : Matrix (Fin m) (Fin (m + 1)) ℂ := Matrix.of fun i r => if r = i.castSucc then 1 else 0
  let Sc : Matrix (Fin (m + 1)) (Fin m) ℂ := Matrix.of fun r i => if r = i.castSucc then 1 else 0
  have hline : ∀ (X : Matrix (Fin (m + 1)) (Fin (m + 1)) Jet),
      ((∀ i, (differenceMatrix Jet m * X) i 0 = 0) → const (differenceMatrix ℂ m) * X =
        (differenceMatrix Jet m * X).submatrix id Fin.succ * const Ps) ∧
      ((∀ i, (differenceMatrix Jet m * X) i (Fin.last m) = 0) → const (differenceMatrix ℂ m) * X =
        (differenceMatrix Jet m * X).submatrix id Fin.castSucc * const Pc) := by
    intro X
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [const_differenceMatrix] <;>
      refine Matrix.ext fun i r => ?_
    · induction r using Fin.cases with
      | zero => simp [h i, Matrix.mul_apply (M := (differenceMatrix Jet m * X).submatrix id Fin.succ),
          Ps, const, (Fin.succ_ne_zero _).symm]
      | succ r => simp [Matrix.mul_apply (M := (differenceMatrix Jet m * X).submatrix id Fin.succ),
          Ps, const, apply_ite TrivSqZeroExt.inl]
    · induction r using Fin.lastCases with
      | last => simp [h i, Matrix.mul_apply (M := (differenceMatrix Jet m * X).submatrix id Fin.castSucc),
          Pc, const, (Fin.castSucc_lt_last _).ne']
      | cast r => simp [Matrix.mul_apply (M := (differenceMatrix Jet m * X).submatrix id Fin.castSucc),
          Pc, const, apply_ite TrivSqZeroExt.inl]
  have hplane : ∀ (X : Matrix (Fin (m + 1)) (Fin (m + 1)) Jet) (r : Fin (m + 1))
      (j : Matrix (Fin (m + 1)) (Fin m) ℂ), differenceMatrix ℂ m * j = 1 → entryRow r * j = 0 →
      (∀ k : Fin m, X r k.castSucc = 0) →
      X * const Sc = const j * (differenceMatrix Jet m * X).submatrix id Fin.castSucc := by
    intro X r j hj hr hX
    have e := congrArg const (mul_differenceMatrix_add j r hj hr)
    rw [show const (j * differenceMatrix ℂ m + onesColumn m * entryRow r) =
        const (j * differenceMatrix ℂ m) + const (onesColumn m * entryRow r) by
      refine Matrix.ext fun a b => ?_
      simp [const], const_mul, const_mul, const_one, const_differenceMatrix] at e
    have eS : X * const Sc = X.submatrix id Fin.castSucc := by
      refine Matrix.ext fun a b => ?_
      simp [Matrix.mul_apply, Sc, const, apply_ite TrivSqZeroExt.inl]
    have hz : const (entryRow r) * X.submatrix id Fin.castSucc = 0 := by
      refine Matrix.ext fun a b => ?_
      simp [Matrix.mul_apply, entryRow, const, apply_ite TrivSqZeroExt.inl, hX]
    rw [eS]
    conv_lhs => rw [← Matrix.one_mul (X.submatrix id Fin.castSucc), ← e, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, hz, Matrix.mul_zero, add_zero]
    rfl
  have hrow : ∀ (X : Matrix (Fin (m + 1)) (Fin (m + 1)) Jet) (r : Fin (m + 1)) (s : Jet),
      (∀ k, X r k = if k = Fin.last m then s else 0) →
      const (entryRow r) * X = s • const (entryRow (Fin.last m)) := by
    intro X r s h
    refine Matrix.ext fun a b => ?_
    simp [Matrix.mul_apply, entryRow, const, apply_ite TrivSqZeroExt.inl, h]
  have hfix : ∀ X : Matrix (Fin (m + 1)) (Fin (m + 1)) Jet, (∀ r, X r 0 = 1) →
      X * const (entryRow (0 : Fin (m + 1)))ᵀ = const (onesColumn m) := by
    intro X h
    refine Matrix.ext fun a b => ?_
    simp [Matrix.mul_apply, entryRow, onesColumn, const, apply_ite TrivSqZeroExt.inl, h]
  have h1 := differenceMatrix_mul_headSums (m := m)
  have h2 := entryRow_last_mul_headSums (m := m)
  have h3 := mul_differenceMatrix_add _ _ h1 h2
  have h4 := differenceMatrix_mul_tailSums (m := m)
  have h5 := entryRow_zero_mul_tailSums (m := m)
  have h6 := mul_differenceMatrix_add _ _ h4 h5
  have hc := fun i => col_zero_eq hH hx i
  have e1 := (traceWedge_eq_of_line h1 differenceMatrix_mul_ones h3 h01 h10 g01 g10
    ((hline _).1 fun i => (hc i).1) ((hline _).2 fun i => (hc i).2.2.1) (hfix _ hx)).1
  have e5 := (traceWedge_eq_of_line h1 differenceMatrix_mul_ones h3 h02 h20 g02 g20
    ((hline _).1 fun i => (hc i).2.1) ((hline _).2 fun i => (hc i).2.2.2.1) (hfix _ hone)).2
  have e6 := (traceWedge_eq_of_line h1 differenceMatrix_mul_ones h3 h02 h01 g02 g01
    ((hline _).1 fun i => (hc i).2.1) ((hline _).1 fun i => (hc i).1) (hfix _ hone)).1
  have e2 : traceWedge H.A10 H.A12 = traceWedge Q.A10 B12 :=
    traceWedge_eq_of_hyperplane h1 h2 h3 h10 hd12 g10 hu12
      (TrivSqZeroExt.isUnit_iff_isUnit_fst.1 (hd (Fin.last m))).ne_zero
      (hplane _ _ _ h1 h2 fun k => by simp [(last_row hH h12 k.castSucc).1, (Fin.castSucc_lt_last k).ne])
      (hplane _ _ _ h1 h2 fun k => by simp [(last_row hH h12 k.castSucc).2, (Fin.castSucc_lt_last k).ne])
      (hrow _ _ _ fun k => (last_row hH h12 k).1) (hrow _ _ _ fun k => (last_row hH h12 k).2)
  have e4 : traceWedge H.A21 H.A20 = traceWedge B21 Q.A20 :=
    traceWedge_eq_of_hyperplane h4 h5 h6 hd21 h20 hu21 g20
      (TrivSqZeroExt.isUnit_iff_isUnit_fst.1 (hq (Fin.last m))).ne_zero
      (hplane _ _ _ h4 h5 fun k => by simp [(first_row hH h21 k.castSucc).2, (Fin.castSucc_lt_last k).ne])
      (hplane _ _ _ h4 h5 fun k => by simp [(first_row hH h21 k.castSucc).1, (Fin.castSucc_lt_last k).ne])
      (hrow _ _ _ fun k => (first_row hH h21 k).2) (hrow _ _ _ fun k => (first_row hH h21 k).1)
  have z1 : traceWedge Q.A12 B12 = 0 := by
    obtain ⟨U, hU, e⟩ := hc1
    have hut : ((diagonal fun i : Fin m => d i.castSucc) * U).BlockTriangular id :=
      (blockTriangular_diagonal _).mul hU.1
    rw [show B12 = Q.A12 * U from e]
    show traceWedge (diagonal fun i : Fin m => d i.castSucc)
      ((diagonal fun i : Fin m => d i.castSucc) * U) = 0
    rw [traceWedge_blockTriangular (blockTriangular_diagonal _) hut g12
      (by rw [det_mul, hU.det_eq_one, mul_one]; exact g12)]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [diagonal_apply_eq, diagonal_mul, hU.2, mul_one]
    ring
  have z2 : traceWedge Q.A21 B21 = 0 := by
    obtain ⟨U, hU, e⟩ := hc2
    have hd' : IsUnit (diagonal fun i : Fin m => -q i.castSucc).det := by
      rw [det_diagonal]; exact IsUnit.prod_iff.2 fun i _ => (hq _).neg
    have hut := (blockTriangular_diagonal fun i : Fin m => -q i.castSucc).mul hU.1
    have hut' : IsUnit ((diagonal fun i : Fin m => -q i.castSucc) * U).det := by
      rw [det_mul, hU.det_eq_one, mul_one]; exact hd'
    rw [show B21 = Q.A21 * U from e, show Q.A21 = (diagonal fun i : Fin m => -q i.castSucc).submatrix
      Fin.rev id from rfl, submatrix_rev_eq_const_mul, Matrix.mul_assoc,
      traceWedge_const_mul hd' hut' (isUnit_det_revMatrix m),
      traceWedge_blockTriangular (blockTriangular_diagonal _) hut hd' hut']
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [diagonal_apply_eq, diagonal_mul, hU.2, mul_one]
    ring
  have t1 := traceWedge_triangle g10 (hG.coset₁.trans hc1) hG.coset₁
  have t2 := traceWedge_triangle g21 hc2 hG.coset₂
  rw [triangle, traceWedge_swap Q.A12 B12, z1, traceWedge_swap Q.A10 Q.A12] at t1
  rw [triangle, z2, traceWedge_swap Q.A21 Q.A20] at t2
  have e3 : traceWedge H.A12 H.A21 = ∑ i, wedge (dlog (d i)) (dlog (q (Fin.rev i))) := by
    rw [h12, h21, traceWedge_diagonal_rev hd hq]
  have e3' : traceWedge Q.A12 Q.A21 =
      ∑ i : Fin m, wedge (dlog (d i.castSucc)) (dlog (q (Fin.rev i).castSucc)) := by
    rw [show traceWedge Q.A12 Q.A21 = _ from
      traceWedge_diagonal_rev (fun i => hd _) fun i => (hq (Fin.castSucc i)).neg]
    simp [dlog_neg]
  simp only [form]
  rw [e1, e2, e3, e4, e5, e6]
  linear_combination t1 + t2 - e3'

end Hexagon

end Ptolemy
