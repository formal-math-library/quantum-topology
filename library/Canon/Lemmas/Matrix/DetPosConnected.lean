/-
The real square matrices of positive determinant form a path connected set.
-/
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Matrices of positive determinant

The set of the real `n × n` matrices of positive determinant is path connected.  A matrix is a
product of transvections, a diagonal matrix and transvections.  A transvection is joined to the
identity by the segment of the transvections with smaller coefficient, along which the
determinant does not change.  Two negative entries of a diagonal matrix are made positive by a
half turn of their plane, a product of six transvections, and a diagonal matrix with positive
entries is joined to the identity by a segment.

## Main definitions and results

* `Matrix.DetPos n`: the set of the real square matrices of positive determinant.
* `Matrix.joinedIn_detPos_one`: each of them is joined to the identity inside the set.
* `Matrix.isPathConnected_detPos`: the set is path connected.
-/

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real square matrices of positive determinant. -/
def DetPos (n : Type*) [Fintype n] [DecidableEq n] : Set (Matrix n n ℝ) :=
  {A | 0 < A.det}

/-- A convex combination of a matrix and its product on the left with a transvection is the
product with a transvection. -/
theorem smul_transvection_mul_add_smul (t : TransvectionStruct n ℝ) (B : Matrix n n ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    a • (t.toMatrix * B) + b • B = transvection t.i t.j (a * t.c) * B := by
  have h1 : t.toMatrix = 1 + Matrix.single t.i t.j t.c := rfl
  have h2 : transvection t.i t.j (a * t.c) = 1 + Matrix.single t.i t.j (a * t.c) := rfl
  have h3 : Matrix.single t.i t.j (a * t.c) = a • Matrix.single t.i t.j t.c := by
    rw [Matrix.smul_single, smul_eq_mul]
  rw [h1, h2, h3, add_mul, add_mul, one_mul, smul_add, Matrix.smul_mul, add_right_comm,
    ← add_smul, hab, one_smul]

/-- Multiplying a matrix of positive determinant on the left by a transvection stays in the
same path component of the matrices of positive determinant. -/
theorem joinedIn_transvection_mul (t : TransvectionStruct n ℝ) {B : Matrix n n ℝ}
    (hB : B ∈ DetPos n) : JoinedIn (DetPos n) (t.toMatrix * B) B := by
  refine JoinedIn.of_segment_subset ?_
  rintro x ⟨a, b, -, -, hab, rfl⟩
  change 0 < det (a • (t.toMatrix * B) + b • B)
  rw [smul_transvection_mul_add_smul t B hab, det_mul, det_transvection_of_ne _ _ t.hij, one_mul]
  exact hB

/-- Multiplying a matrix of positive determinant on the left by a product of transvections
stays in the same path component of the matrices of positive determinant. -/
theorem joinedIn_list_transvection_mul (L : List (TransvectionStruct n ℝ)) {B : Matrix n n ℝ}
    (hB : B ∈ DetPos n) :
    JoinedIn (DetPos n) ((L.map TransvectionStruct.toMatrix).prod * B) B := by
  induction L with
  | nil => simpa using JoinedIn.refl hB
  | cons t L ih =>
    have hLB : (L.map TransvectionStruct.toMatrix).prod * B ∈ DetPos n := ih.source_mem
    rw [List.map_cons, List.prod_cons, mul_assoc]
    exact (joinedIn_transvection_mul t hLB).trans ih

/-- A convex combination of a matrix and its product on the right with a transvection is the
product with a transvection. -/
theorem smul_mul_transvection_add_smul (t : TransvectionStruct n ℝ) (B : Matrix n n ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    a • (B * t.toMatrix) + b • B = B * transvection t.i t.j (a * t.c) := by
  have h1 : t.toMatrix = 1 + Matrix.single t.i t.j t.c := rfl
  have h2 : transvection t.i t.j (a * t.c) = 1 + Matrix.single t.i t.j (a * t.c) := rfl
  have h3 : Matrix.single t.i t.j (a * t.c) = a • Matrix.single t.i t.j t.c := by
    rw [Matrix.smul_single, smul_eq_mul]
  rw [h1, h2, h3, mul_add, mul_add, mul_one, smul_add, Matrix.mul_smul, add_right_comm,
    ← add_smul, hab, one_smul]

/-- Multiplying a matrix of positive determinant on the right by a transvection stays in the
same path component of the matrices of positive determinant. -/
theorem joinedIn_mul_transvection (t : TransvectionStruct n ℝ) {B : Matrix n n ℝ}
    (hB : B ∈ DetPos n) : JoinedIn (DetPos n) (B * t.toMatrix) B := by
  refine JoinedIn.of_segment_subset ?_
  rintro x ⟨a, b, -, -, hab, rfl⟩
  change 0 < det (a • (B * t.toMatrix) + b • B)
  rw [smul_mul_transvection_add_smul t B hab, det_mul, det_transvection_of_ne _ _ t.hij, mul_one]
  exact hB

/-- Multiplying a matrix of positive determinant on the right by a product of transvections
stays in the same path component of the matrices of positive determinant. -/
theorem joinedIn_mul_list_transvection (L : List (TransvectionStruct n ℝ)) {B : Matrix n n ℝ}
    (hB : B ∈ DetPos n) :
    JoinedIn (DetPos n) (B * (L.map TransvectionStruct.toMatrix).prod) B := by
  induction L generalizing B with
  | nil => simpa using JoinedIn.refl hB
  | cons t L ih =>
    have hBt : B * t.toMatrix ∈ DetPos n := (joinedIn_mul_transvection t hB).source_mem
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    exact (ih hBt).trans (joinedIn_mul_transvection t hB)

/-- A quarter turn of two rows as a product of three transvections: the product replaces the
`i`-th row of a matrix by the opposite of its `j`-th row and the `j`-th row by the `i`-th. -/
theorem transvection_mul_transvection_mul_transvection_mul {i j : n} (hij : i ≠ j)
    (M : Matrix n n ℝ) :
    transvection i j (-1) * (transvection j i 1 * (transvection i j (-1) * M)) =
      updateRow (updateRow M i (-M j)) j (M i) := by
  ext a b
  by_cases hai : a = i
  · subst hai
    rw [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ hij,
      transvection_mul_apply_same, transvection_mul_apply_same,
      transvection_mul_apply_of_ne _ _ _ _ hij.symm, transvection_mul_apply_same,
      updateRow_ne hij, updateRow_self]
    simp only [Pi.neg_apply]
    ring
  · by_cases haj : a = j
    · subst haj
      rw [transvection_mul_apply_of_ne _ _ _ _ hai, transvection_mul_apply_same,
        transvection_mul_apply_of_ne _ _ _ _ hai, transvection_mul_apply_same, updateRow_self]
      ring
    · rw [transvection_mul_apply_of_ne _ _ _ _ hai, transvection_mul_apply_of_ne _ _ _ _ haj,
        transvection_mul_apply_of_ne _ _ _ _ hai, updateRow_ne haj, updateRow_ne hai]

/-- A diagonal matrix is the product of six transvections and the diagonal matrix with two
entries replaced by their opposites. -/
theorem exists_list_transvection_mul_diagonal_neg {i j : n} (hij : i ≠ j) (D : n → ℝ) :
    ∃ L : List (TransvectionStruct n ℝ),
      diagonal D = (L.map TransvectionStruct.toMatrix).prod *
        diagonal fun k => if k = i ∨ k = j then -D k else D k := by
  refine ⟨[⟨i, j, hij, -1⟩, ⟨j, i, hij.symm, 1⟩, ⟨i, j, hij, -1⟩, ⟨i, j, hij, -1⟩,
    ⟨j, i, hij.symm, 1⟩, ⟨i, j, hij, -1⟩], ?_⟩
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    TransvectionStruct.toMatrix, mul_assoc]
  rw [transvection_mul_transvection_mul_transvection_mul hij,
    transvection_mul_transvection_mul_transvection_mul hij]
  ext a b
  by_cases hai : a = i
  · subst hai
    rw [updateRow_ne hij, updateRow_self, Pi.neg_apply, updateRow_self]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [diagonal_apply_ne _ hab]
  · by_cases haj : a = j
    · subst haj
      rw [updateRow_self, updateRow_ne hij, updateRow_self, Pi.neg_apply]
      by_cases hab : a = b
      · subst hab
        simp
      · simp [diagonal_apply_ne _ hab]
    · rw [updateRow_ne haj, updateRow_ne hai, updateRow_ne haj, updateRow_ne hai]
      by_cases hab : a = b
      · subst hab
        simp [hai, haj]
      · simp [diagonal_apply_ne _ hab]

/-- Replacing two entries of a diagonal matrix of positive determinant by their opposites stays
in the same path component of the matrices of positive determinant. -/
theorem joinedIn_diagonal_neg {i j : n} (hij : i ≠ j) {D : n → ℝ} (hD : diagonal D ∈ DetPos n) :
    JoinedIn (DetPos n) (diagonal D) (diagonal fun k => if k = i ∨ k = j then -D k else D k) := by
  obtain ⟨L, hL⟩ := exists_list_transvection_mul_diagonal_neg hij D
  have h1 : (diagonal fun k => if k = i ∨ k = j then -D k else D k) ∈ DetPos n := by
    have h2 : 0 < det (diagonal D) := hD
    rw [hL, det_mul, TransvectionStruct.det_toMatrix_prod, one_mul] at h2
    exact h2
  rw [hL]
  exact joinedIn_list_transvection_mul L h1

/-- A diagonal matrix of positive determinant lies in the path component of the identity among
the matrices of positive determinant. -/
theorem joinedIn_diagonal_one {D : n → ℝ} (hD : diagonal D ∈ DetPos n) :
    JoinedIn (DetPos n) (diagonal D) 1 := by
  induction hk : (Finset.univ.filter fun k => D k < 0).card using Nat.strong_induction_on
    generalizing D with
  | _ m ih =>
    have hprod : 0 < ∏ k, D k := by
      have h := hD
      change 0 < det (diagonal D) at h
      rwa [det_diagonal] at h
    by_cases hneg : ∃ i, D i < 0
    · obtain ⟨i, hi⟩ := hneg
      obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ D j < 0 := by
        by_contra hcon
        simp only [not_exists, not_and, not_lt] at hcon
        have h1 : 0 ≤ ∏ k ∈ Finset.univ.erase i, D k :=
          Finset.prod_nonneg fun k hk => hcon k (Finset.ne_of_mem_erase hk)
        rw [← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i)] at hprod
        nlinarith
      have hJ := joinedIn_diagonal_neg hji.symm hD
      refine hJ.trans (ih _ ?_ hJ.target_mem rfl)
      rw [← hk]
      refine Finset.card_lt_card ⟨fun k hk' => ?_, fun hsub => ?_⟩
      · rw [Finset.mem_filter] at hk' ⊢
        refine ⟨Finset.mem_univ k, ?_⟩
        have h2 := hk'.2
        by_cases hkk : k = i ∨ k = j
        · rw [if_pos hkk] at h2
          rcases hkk with rfl | rfl <;> linarith
        · rwa [if_neg hkk] at h2
      · have h3 := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
        rw [Finset.mem_filter, if_pos (Or.inl rfl)] at h3
        linarith [h3.2]
    · simp only [not_exists, not_lt] at hneg
      have hpos : ∀ k, 0 < D k := fun k =>
        lt_of_le_of_ne (hneg k) fun h0 => by
          rw [Finset.prod_eq_zero (Finset.mem_univ k) h0.symm] at hprod
          exact lt_irrefl 0 hprod
      refine JoinedIn.of_segment_subset ?_
      rintro x ⟨a, b, ha, hb, hab, rfl⟩
      have hx : a • diagonal D + b • (1 : Matrix n n ℝ) = diagonal fun k => a * D k + b := by
        rw [← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_add]
        congr 1
        funext k
        simp
      change 0 < det (a • diagonal D + b • (1 : Matrix n n ℝ))
      rw [hx, det_diagonal]
      refine Finset.prod_pos fun k _ => ?_
      rcases ha.lt_or_eq with ha' | ha'
      · have := mul_pos ha' (hpos k)
        linarith
      · rw [← ha', zero_mul, zero_add]
        linarith

/-- Every real square matrix of positive determinant is joined to the identity by a path of
matrices of positive determinant. -/
theorem joinedIn_detPos_one {A : Matrix n n ℝ} (hA : A ∈ DetPos n) :
    JoinedIn (DetPos n) A 1 := by
  obtain ⟨L, L', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  have hD : diagonal D ∈ DetPos n := by
    have h : 0 < det ((L.map TransvectionStruct.toMatrix).prod * diagonal D *
        (L'.map TransvectionStruct.toMatrix).prod) := hA
    rw [det_mul, det_mul, TransvectionStruct.det_toMatrix_prod,
      TransvectionStruct.det_toMatrix_prod, one_mul, mul_one] at h
    exact h
  have h1 := joinedIn_mul_list_transvection L' hD
  rw [mul_assoc]
  exact (joinedIn_list_transvection_mul L h1.source_mem).trans (h1.trans (joinedIn_diagonal_one hD))

/-- The real square matrices of positive determinant form a path connected set. -/
theorem isPathConnected_detPos : IsPathConnected (DetPos n) := by
  refine ⟨1, ?_, fun {A} hA => (joinedIn_detPos_one hA).symm⟩
  change 0 < det (1 : Matrix n n ℝ)
  rw [det_one]
  exact zero_lt_one

end Matrix
