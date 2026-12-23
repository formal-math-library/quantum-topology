/-
The corner frame of one flag towards a second one.
-/
import Canon.Lemmas.Ptolemy.GenericTuple
import Canon.Lemmas.Ptolemy.Hexagon.Frames
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Corner frames

For two matrices whose initial columns are in general position, the frame of the first towards
the second is the representative of the coset of the first whose columns lie in the opposite
members of the flag of the second. Its entries are given by Cramer's rule.

Route: the source factors the quotient of the two representatives; here the columns are the
intersections of the two flags.

## Main definitions

* `Ptolemy.pairFrame`: the frame.
* `Ptolemy.antiDiag`: the matrix with given entries from the lower left to the upper right.

## Main results

* `Ptolemy.colSeq_eq_pairFrame`: uniqueness.
* `Ptolemy.pairFrame_swap`: the two frames of a pair differ by an antidiagonal matrix of ratios.
* `Ptolemy.pairFrame_mul`, `Ptolemy.pairFrame_congr`: translations and changes of representatives.
-/

noncomputable section

open Matrix Finset Submodule

namespace Ptolemy

open Jet

variable {K : Type*} [Field K] {n : ℕ} {A B A' B' : Matrix (Fin n) (Fin n) K}

/-- The determinant of the first `a` columns of `A` and `b` of `B`. -/
def pairDet (A B : Matrix (Fin n) (Fin n) K) (a b : ℕ) : K :=
  tripleDet (colSeq A) (colSeq B) 0 a b 0

/-- The first `r` columns of `A` followed by `n - r` columns of `B`. -/
def pairBasis (A B : Matrix (Fin n) (Fin n) K) (r : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i (k : Fin n) => blockCol ![colSeq A, colSeq B, 0, 0] ![r, n - r, 0, 0] k i

/-- The frame of `A` towards `B`. -/
def pairFrame (A B : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i r => A i r - ∑ l, if l < r then
    cramer (pairBasis A B r) (fun i => A i r) l / (pairBasis A B r).det * A i l else 0

/-- The antidiagonal matrix with given entries from the lower left to the upper right. -/
def antiDiag {R : Type*} [Zero R] (v : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  (diagonal v).submatrix Fin.rev id

lemma colSeq_antiDiag (v : Fin n → K) (k : Fin n) :
    colSeq (antiDiag v) k = v k • colSeq 1 (Fin.rev k : ℕ) := by
  ext i
  rw [colSeq_apply _ k.2, Pi.smul_apply, colSeq_apply _ (Fin.rev k).2, antiDiag, submatrix_apply,
    diagonal_apply, one_apply]
  by_cases h : i = Fin.rev k
  · subst h
    simp
    exact fun h => absurd (Fin.ext (Fin.val_rev k)) h
  · rw [if_neg fun e => h (by rw [← Fin.rev_rev i, e]; rfl),
      if_neg fun e => h (e.trans (Fin.ext rfl))]
    simp

lemma det_pairBasis (A B : Matrix (Fin n) (Fin n) K) (r : ℕ) :
    (pairBasis A B r).det = pairDet A B r (n - r) :=
  rfl

variable (hgen : ∀ a b, a + b = n → pairDet A B a b ≠ 0)

omit hgen in
lemma span_sameCoset (h : SameCoset A A') {j : ℕ} (hj : j ≤ n) :
    span K (colSeq A' '' Set.Iio j) ≤ span K (colSeq A '' Set.Iio j) := by
  refine span_le.2 ?_
  rintro _ ⟨l, hl, rfl⟩
  have hl' : l < j := hl
  have := add_mem (span_mono (Set.image_mono (Set.Iio_subset_Iio hl'.le))
    (colSeq_sub_mem_span h (by omega)))
    (subset_span (s := colSeq A '' Set.Iio j) ⟨l, hl, rfl⟩)
  simpa using this

omit hgen in
lemma pairFrame_sameCoset (A B : Matrix (Fin n) (Fin n) K) : SameCoset A (pairFrame A B) := by
  refine ⟨Matrix.of fun l r => if l < r then
    -(cramer (pairBasis A B r) (fun i => A i r) l / (pairBasis A B r).det)
    else if l = r then 1 else 0, ⟨fun l r h => ?_, fun r => by simp⟩, ?_⟩
  · have h' : r < l := h
    simp [h'.not_gt, h'.ne']
  · ext i r
    rw [mul_apply, pairFrame, of_apply, eq_comm,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    simp only [of_apply, lt_irrefl, if_false, if_true, mul_one]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib,
      ← Finset.add_sum_erase _ (fun l => -_) (Finset.mem_univ r)]
    simp only [lt_irrefl, if_false, neg_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [if_neg (Finset.ne_of_mem_erase hl)]
    split_ifs <;> ring

omit hgen in
lemma det_pairFrame (A B : Matrix (Fin n) (Fin n) K) : (pairFrame A B).det = A.det :=
  let ⟨U, hU, e⟩ := pairFrame_sameCoset A B
  e ▸ by rw [det_mul, hU.det_eq_one, mul_one]

omit hgen in
lemma colSeq_pairFrame_sub_mem (A B : Matrix (Fin n) (Fin n) K) {r : ℕ} (hr : r < n) :
    colSeq (pairFrame A B) r - colSeq A r ∈ span K (colSeq A '' Set.Iio r) :=
  colSeq_sub_mem_span (pairFrame_sameCoset A B) hr

include hgen in
lemma colSeq_pairFrame_mem {r : ℕ} (hr : r < n) :
    colSeq (pairFrame A B) r ∈ span K (colSeq B '' Set.Iio (n - r)) := by
  set U := pairBasis A B r with hU
  have hd : U.det ≠ 0 := by rw [hU, det_pairBasis]; exact hgen r (n - r) (by omega)
  set x : Fin n → K := fun l => cramer U (fun i => A i ⟨r, hr⟩) l / U.det
  have hx : ∀ i, ∑ l, x l * U i l = A i ⟨r, hr⟩ := by
    intro i
    have h := congrFun (mulVec_cramer U (fun i => A i ⟨r, hr⟩)) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    refine mul_left_cancel₀ hd ?_
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [x]
    field_simp
  have e : colSeq (pairFrame A B) r =
      ∑ l ∈ univ.filter (fun l : Fin n => r ≤ (l : ℕ)), x l • fun i => U i l := by
    ext i
    rw [colSeq_apply _ hr, pairFrame, of_apply, ← hx i, Finset.sum_apply, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : (l : ℕ) < r
    · rw [if_pos (show l < ⟨r, hr⟩ from hl), if_neg (not_le.2 hl)]
      simp [x, U, pairBasis, blockCol, hl, colSeq_apply _ l.2]
    · rw [if_neg (show ¬l < (⟨r, hr⟩ : Fin n) from hl), if_pos (not_lt.1 hl)]
      simp
  rw [e]
  refine sum_mem fun l hl => smul_mem _ _ (subset_span ⟨l - r, ?_, ?_⟩)
  · have := (Finset.mem_filter.1 hl).2
    exact show (l : ℕ) - r < n - r by omega
  · have hl' := (Finset.mem_filter.1 hl).2
    ext i
    simp [U, pairBasis, blockCol, not_lt.2 hl', show (l : ℕ) < r + (n - r) by omega]

include hgen in
/-- The columns of the frame are the only such vectors. -/
lemma colSeq_eq_pairFrame {r : ℕ} (hr : r < n) {f : Fin n → K}
    (h₁ : f - colSeq A r ∈ span K (colSeq A '' Set.Iio r))
    (h₂ : f ∈ span K (colSeq B '' Set.Iio (n - r))) : f = colSeq (pairFrame A B) r := by
  have hli : LinearIndependent K fun l : Fin n =>
      blockCol ![colSeq A, colSeq B, 0, 0] ![r, n - r, 0, 0] l :=
    linearIndependent_cols_of_det_ne_zero (hgen r (n - r) (by omega))
  have hd := hli.disjoint_span_image
    (s := {l : Fin n | (l : ℕ) < r}) (t := {l : Fin n | r ≤ (l : ℕ)})
    (Set.disjoint_left.2 fun l (h : (l : ℕ) < r) (h' : r ≤ (l : ℕ)) => absurd h (not_lt.2 h'))
  have e₁ := sub_mem h₁ (colSeq_pairFrame_sub_mem A B hr)
  rw [sub_sub_sub_cancel_right] at e₁
  have e₂ := sub_mem h₂ (colSeq_pairFrame_mem hgen hr)
  refine sub_eq_zero.1 (Submodule.disjoint_def.1 hd _ (span_mono ?_ e₁) (span_mono ?_ e₂))
  · rintro _ ⟨l, hl, rfl⟩
    have hl' : l < r := hl
    exact ⟨⟨l, by omega⟩, hl', by simp [blockCol, hl']⟩
  · rintro _ ⟨l, hl, rfl⟩
    have hl' : l < n - r := hl
    exact ⟨⟨r + l, by omega⟩, Nat.le_add_right _ _, by simp [blockCol, hl']⟩

include hgen in
/-- A matrix with the defining properties is the frame. -/
lemma eq_pairFrame (F : Matrix (Fin n) (Fin n) K)
    (h₁ : ∀ r < n, colSeq F r - colSeq A r ∈ span K (colSeq A '' Set.Iio r))
    (h₂ : ∀ r < n, colSeq F r ∈ span K (colSeq B '' Set.Iio (n - r))) : F = pairFrame A B := by
  ext i r
  simpa [colSeq_apply _ r.2] using
    congrFun (colSeq_eq_pairFrame hgen r.2 (h₁ r r.2) (h₂ r r.2)) i

include hgen in
lemma pairDet_swap_ne_zero (a b : ℕ) (h : a + b = n) : pairDet B A a b ≠ 0 := by
  intro h0
  have hli : LinearIndependent K fun l : Fin n =>
      blockCol ![colSeq A, colSeq B, 0, 0] ![b, a, 0, 0] l :=
    linearIndependent_cols_of_det_ne_zero (hgen b a (by omega))
  let σ : Fin n → Fin n := fun l =>
    if hl : (l : ℕ) < a then ⟨b + l, by omega⟩ else ⟨l - a, by omega⟩
  have hσ : Function.Injective σ := by
    intro l l' e
    simp only [σ] at e
    split_ifs at e <;> simp [Fin.ext_iff] at e ⊢ <;> omega
  have e : (fun l : Fin n => blockCol ![colSeq A, colSeq B, 0, 0] ![b, a, 0, 0] l) ∘ σ =
      (pairBasis B A a).col := by
    funext l i
    have := l.2
    simp only [Function.comp_apply, σ, pairBasis, of_apply, Matrix.col_apply]
    split_ifs with hl
    · simp [blockCol, hl]
    · simp [blockCol, hl, show (l : ℕ) - a < b by omega, show (l : ℕ) < a + (n - a) by omega]
  have hu := linearIndependent_cols_iff_isUnit.1 (e ▸ hli.comp σ hσ)
  rw [isUnit_iff_isUnit_det, det_pairBasis, show n - a = b by omega, h0] at hu
  exact not_isUnit_zero hu

include hgen in
/-- The two frames of a pair differ by the antidiagonal matrix of the ratios of the minors. -/
theorem pairFrame_swap : pairFrame B A = pairFrame A B * antiDiag fun k : Fin n =>
    (-1) ^ (k : ℕ) * pairDet A B (n - k - 1) (k + 1) / pairDet A B (n - k) k := by
  ext i k
  set j := n - (k : ℕ) - 1
  set x := (-1) ^ (k : ℕ) * pairDet A B j (k + 1) / pairDet A B (n - k) k
  have hk := k.2
  have hx : x ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (hgen _ _ (by omega))) (hgen _ _ (by omega))
  have hs := colSeq_pairFrame_mem (pairDet_swap_ne_zero hgen) hk
  have hBs : colSeq B k - colSeq (pairFrame B A) k ∈ span K (colSeq B '' Set.Iio (k : ℕ)) := by
    rw [← neg_sub]
    exact neg_mem (colSeq_pairFrame_sub_mem B A hk)
  have h := smul_sub_mem_span (colSeq A) (colSeq B) 0 hgen hk hs hBs
  have e : x⁻¹ • colSeq (pairFrame B A) k = colSeq (pairFrame A B) j := by
    refine colSeq_eq_pairFrame hgen (by omega) ?_ (smul_mem _ _ ?_)
    · have := neg_mem (smul_mem _ x⁻¹ h)
      rw [smul_sub, neg_sub, smul_smul] at this
      simp only [x, j, pairDet] at hx this ⊢
      rwa [inv_mul_cancel₀ hx, one_smul] at this
    · rw [show n - j = k + 1 by omega]
      have := sub_mem (subset_span (s := colSeq B '' Set.Iio ((k : ℕ) + 1))
        ⟨k, Nat.lt_succ_self _, rfl⟩)
        (span_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ _))) hBs)
      simpa using this
  have := congrFun (congrArg (x • ·) e) i
  rw [smul_smul, mul_inv_cancel₀ hx, one_smul, Pi.smul_apply, colSeq_apply _ k.2,
    colSeq_apply _ (show j < n by omega)] at this
  rw [this, mul_apply, Finset.sum_eq_single (Fin.rev k)]
  · rw [antiDiag, submatrix_apply, Fin.rev_rev, id_eq, diagonal_apply_eq, smul_eq_mul, mul_comm]
    congr 2
  · intro l _ hl
    rw [antiDiag, submatrix_apply, id_eq, diagonal_apply_ne _ fun e => hl (by rw [← e,
      Fin.rev_rev]), mul_zero]
  · simp

omit hgen in
lemma pairDet_mul (P : Matrix (Fin n) (Fin n) K) {a b : ℕ} (h : a + b = n) :
    pairDet (P * A) (P * B) a b = P.det * pairDet A B a b := by
  rw [pairDet, pairDet, tripleDet, tripleDet,
    ← blockDet_map P _ (by simpa [Fin.sum_univ_four] using h)]
  refine blockDet_congr (by simpa [Fin.sum_univ_four] using h) fun i j hj => ?_
  fin_cases i <;> simp_all [colSeq_mul]

include hgen in
theorem pairFrame_mul {P : Matrix (Fin n) (Fin n) K} (hP : P.det ≠ 0) :
    pairFrame (P * A) (P * B) = P * pairFrame A B := by
  refine (eq_pairFrame (fun a b h => by rw [pairDet_mul P h]; exact mul_ne_zero hP (hgen a b h))
    _ (fun r hr => ?_) fun r hr => ?_).symm
  · rw [colSeq_mul, colSeq_mul, ← mulVec_sub]
    refine span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span P.mulVecLin
      (colSeq_pairFrame_sub_mem A B hr))
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨l, hl, by simp [colSeq_mul]⟩
  · rw [colSeq_mul]
    refine span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span P.mulVecLin
      (colSeq_pairFrame_mem hgen hr))
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨l, hl, by simp [colSeq_mul]⟩

omit hgen in
lemma pairDet_congr (hA : SameCoset A A') (hB : SameCoset B B') {a b : ℕ} (h : a + b = n) :
    pairDet A' B' a b = pairDet A B a b := by
  refine blockDet_eq_of_sub_mem_span (by simpa [Fin.sum_univ_four] using h) fun i j hj => ?_
  fin_cases i <;> simp at hj ⊢
  · exact colSeq_sub_mem_span hA (by omega)
  · exact colSeq_sub_mem_span hB (by omega)

include hgen in
theorem pairFrame_congr (hA : SameCoset A A') (hB : SameCoset B B') :
    pairFrame A' B' = pairFrame A B := by
  refine (eq_pairFrame (fun a b h => by rw [pairDet_congr hA hB h]; exact hgen a b h)
    _ (fun r hr => ?_) fun r hr => ?_).symm
  · refine span_sameCoset hA.symm hr.le ?_
    have := sub_mem (colSeq_pairFrame_sub_mem A B hr) (colSeq_sub_mem_span hA hr)
    simpa using this
  · exact span_sameCoset hB.symm (Nat.sub_le _ _) (colSeq_pairFrame_mem hgen hr)

end Ptolemy

end
