/-
Weights of the subsets of the coordinates of a permutohedron.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.Normal
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Weights of the subsets of the coordinates of a permutohedron

For a point of the permutohedron on `S` and a number `i`, the sums of the squares of the first `i`
entries of the columns of the orthogonal matrix of the point are numbers between `0` and `1` with
the sum `i`: a set of `i` elements of `S` with soft boundary. This file makes weights of the subsets
`U` of `S` from them, which tell the corners of the permutohedron apart.

## Main definitions

* `StatementNotions.KhovanovFlow.setWeight lam S p U`: the weight of `U`.

## Main results

* `StatementNotions.KhovanovFlow.setWeight_mixed`, `StatementNotions.KhovanovFlow.setWeight_lower`,
  `StatementNotions.KhovanovFlow.setWeight_upper`: the weights on a face.
* `StatementNotions.KhovanovFlow.exists_setWeight_pos`: the sets of positive weight contain a full
  chain.
* `StatementNotions.KhovanovFlow.fderiv_setWeight_eq_zero`: the weights are constant to first order in
  the direction orthogonal to a face.
-/

open Finset
open scoped ContDiff

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} [LinearOrder ι] {lam p q δ : ι → ℝ} {B S T U : Finset ι} {c : ι} {i j : ℕ}

/-- The sum of the squares of the first `i` entries of the column of `c`. -/
noncomputable def height (lam : ι → ℝ) (S : Finset ι) (p : ι → ℝ) (i : ℕ) (c : ι) : ℝ :=
  ∑ l ∈ range i, row (unitCoord lam S p) S l c ^ 2

/-- The weight of the set `U`. -/
noncomputable def setWeight (lam : ι → ℝ) (S : Finset ι) (p : ι → ℝ) (U : Finset ι) : ℝ :=
  ∏ c ∈ S, if c ∈ U then height lam S p U.card c else 1 - height lam S p U.card c

theorem setWeight_congr (h : ∀ i ∈ S, p i = q i) (U : Finset ι) :
    setWeight lam S p U = setWeight lam S q U := by
  have h' (c : ι) (hc : c ∈ S) : height lam S p U.card c = height lam S q U.card c :=
    sum_congr rfl fun l _ => by rw [row_congr h hc]
  exact prod_congr rfl fun c hc => by rw [h' c hc]

section Face

variable (hB : B ⊆ S) (h0 : slack p B = 0)
include hB h0

theorem height_of_notMem (hi : i ≤ B.card) (hc : c ∉ B) : height lam S p i c = 0 :=
  sum_eq_zero fun l hl => by
    rw [row_lower_of_notMem hB h0 ((mem_range.mp hl).trans_le hi) hc, zero_pow two_ne_zero]

variable [Fintype ι] (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S)
include hp

omit [Fintype ι] in
theorem height_lower (hi : i ≤ B.card) (hc : c ∈ B) : height lam S p i c = height lam B p i c :=
  sum_congr rfl fun l hl => by
    rw [row_lower (hp.isNearFace hB h0) hB h0 ((mem_range.mp hl).trans_le hi) hc]

omit [Fintype ι] in
theorem setWeight_lower (hU : U ⊆ B) : setWeight lam S p U = setWeight lam B p U := by
  have h := card_le_card hU
  rw [setWeight, setWeight, ← prod_subset hB fun c _ hc => ?_]
  · exact prod_congr rfl fun c hc => by rw [height_lower hB h0 hp h hc]
  · rw [if_neg fun h => hc (hU h), height_of_notMem hB h0 h hc, sub_zero]

include hlam

theorem height_of_card_le (hi : B.card ≤ i) (hc : c ∈ B) : height lam S p i c = 1 := by
  have h := sum_col_mul_col (fun i hi j hj =>
    sum_row_unitCoord (hlam.mono hB) (hp.lower hB h0) hi hj) hc hc
  rw [if_pos rfl] at h
  rw [height, ← h]
  refine (sum_subset (range_subset_range.mpr hi) fun l _ hl => ?_).symm.trans
    (sum_congr rfl fun l hl => ?_)
  · rw [mem_range, not_lt] at hl
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [row_upper_of_mem hB h0 hc, zero_pow two_ne_zero]
  · rw [row_lower (hp.isNearFace hB h0) hB h0 (mem_range.mp hl) hc, sq]

omit [Fintype ι] in
theorem height_upper (hc : c ∈ S \ B) : height lam S p (B.card + i) c =
    height lam (S \ B) (fun i => p i - B.card) i c := by
  rw [height, sum_range_add, ← height, height_of_notMem hB h0 le_rfl (mem_sdiff.mp hc).2, zero_add]
  refine sum_congr rfl fun l _ => ?_
  rw [row_upper (hp.isNearFace hB h0) hB h0 hlam hc, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul,
    neg_one_sq, one_pow, one_mul]

theorem setWeight_mixed (hU : U ⊆ S) (h₁ : ¬ U ⊆ B) (h₂ : ¬ B ⊆ U) : setWeight lam S p U = 0 := by
  rcases le_total U.card B.card with h | h
  · obtain ⟨c, hc, hcB⟩ := not_subset.mp h₁
    exact prod_eq_zero (hU hc) (by rw [if_pos hc, height_of_notMem hB h0 h hcB])
  · obtain ⟨c, hc, hcU⟩ := not_subset.mp h₂
    exact prod_eq_zero (hB hc) (by rw [if_neg hcU, height_of_card_le hB h0 hlam hp h hc, sub_self])

theorem setWeight_upper (hBU : B ⊆ U) : setWeight lam S p U =
    setWeight lam (S \ B) (fun i => p i - B.card) (U \ B) := by
  have h : B.card + (U \ B).card = U.card := by
    rw [add_comm]
    exact card_sdiff_add_card_eq_card hBU
  rw [setWeight, setWeight, ← prod_subset (sdiff_subset : S \ B ⊆ S) fun c hcS hc => ?_]
  · refine prod_congr rfl fun c hc => ?_
    rw [← h, height_upper hB h0 hlam hp hc]
    exact if_congr ⟨fun h => mem_sdiff.mpr ⟨h, (mem_sdiff.mp hc).2⟩, fun h => (mem_sdiff.mp h).1⟩
      rfl rfl
  · have hcB : c ∈ B := by simpa [hcS] using hc
    rw [if_pos (hBU hcB), height_of_card_le hB h0 hlam hp (by omega) hcB]

end Face

section Matrix

variable [Fintype ι] (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S)
include hlam hp

/-- There is a bijection of `S` with the rows such that all its entries are not zero. -/
theorem exists_bijOn_row_ne_zero : ∃ r : ι → ℕ, Set.BijOn r S (range S.card) ∧
    ∀ c ∈ S, row (unitCoord lam S p) S (r c) c ≠ 0 := by
  let M : Matrix (Fin S.card) (Fin S.card) ℝ :=
    .of fun i j => row (unitCoord lam S p) S i (S.equivFin.symm j)
  have hM : M * M.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine (Equiv.sum_comp S.equivFin.symm fun c : S => row (unitCoord lam S p) S i c *
      row (unitCoord lam S p) S j c).trans ?_
    rw [sum_coe_sort S fun c => row (unitCoord lam S p) S i c * row (unitCoord lam S p) S j c,
      sum_row_unitCoord hlam hp i.2 j.2]
    simp only [Fin.ext_iff]
  have hdet : M.det ≠ 0 := (Matrix.isUnit_det_of_right_inverse hM).ne_zero
  rw [Matrix.det_apply] at hdet
  obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero hdet
  have hσ' (i) : M (σ i) i ≠ 0 := fun h => hσ ((congrArg _ (prod_eq_zero
    (f := fun i => M (σ i) i) (mem_univ i) h)).trans (smul_zero _))
  refine ⟨fun c => if h : c ∈ S then σ (S.equivFin ⟨c, h⟩) else 0,
    ⟨fun c hc => ?_, fun c hc d hd h => ?_, fun i hi => ?_⟩, fun c hc => ?_⟩
  · rw [mem_coe] at hc
    simp [hc]
  · rw [mem_coe] at hc hd
    simpa [hc, hd, Fin.val_inj] using h
  · rw [mem_coe, mem_range] at hi
    exact ⟨S.equivFin.symm (σ.symm ⟨i, hi⟩), coe_mem _, by simp⟩
  · simpa [hc, M] using hσ' (S.equivFin ⟨c, hc⟩)

/-- The sets of positive weight contain a full chain. -/
theorem exists_setWeight_pos : ∃ r : ι → ℕ, Set.BijOn r S (range S.card) ∧
    ∀ i ≤ S.card, 0 < setWeight lam S p {c ∈ S | r c < i} := by
  obtain ⟨r, hr, h⟩ := exists_bijOn_row_ne_zero hlam hp
  refine ⟨r, hr, fun i hi => ?_⟩
  have hcard : ({c ∈ S | r c < i} : Finset ι).card = i := by
    refine (card_nbij r (fun c hc => ?_) (fun c hc d hd e => ?_) fun l hl => ?_).trans (card_range
        i)
    · exact mem_range.mpr (mem_filter.mp hc).2
    · exact hr.injOn (mem_filter.mp hc).1 (mem_filter.mp hd).1 e
    · obtain ⟨c, hc, rfl⟩ := hr.surjOn (mem_range.mpr ((mem_range.mp hl).trans_le hi))
      exact ⟨c, mem_filter.mpr ⟨hc, mem_range.mp hl⟩, rfl⟩
  refine prod_pos fun c hc => ?_
  rw [hcard]
  split_ifs with hci
  · exact sum_pos' (fun _ _ => sq_nonneg _)
      ⟨r c, mem_range.mpr (mem_filter.mp hci).2, sq_pos_iff.mpr (h c hc)⟩
  · have hic : r c ∉ range i := fun h' => hci (mem_filter.mpr ⟨hc, mem_range.mp h'⟩)
    have h₁ := sum_col_mul_col (fun i hi j hj => sum_row_unitCoord hlam hp hi hj) hc hc
    rw [if_pos rfl] at h₁
    have h₂ : ∑ l ∈ insert (r c) (range i), row (unitCoord lam S p) S l c ^ 2 ≤
        ∑ l ∈ range S.card, row (unitCoord lam S p) S l c ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (insert_subset (hr.mapsTo hc) (range_subset_range.mpr hi))
        fun _ _ _ => sq_nonneg _
    simp_rw [sum_insert hic, sq, h₁] at h₂
    have h₃ := mul_self_pos.mpr (h c hc)
    rw [height, sub_pos]
    simp_rw [sq]
    linarith

end Matrix

section Smooth

variable [Fintype ι]

theorem contDiffOn_setWeight (U : Finset ι) :
    ContDiffOn ℝ ∞ (fun p => setWeight lam S p U) (smoothDomain lam S) := by
  have h {c : ι} (hc : c ∈ S) :
      ContDiffOn ℝ ∞ (fun p => height lam S p U.card c) (smoothDomain lam S) :=
    ContDiffOn.sum fun l _ => (contDiffOn_row hc l).pow 2
  refine contDiffOn_prod fun c hc => ?_
  split_ifs
  · exact h hc
  · exact contDiffOn_const.sub (h hc)

variable (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S)
include hlam hp

theorem contDiffAt_setWeight (U : Finset ι) : ContDiffAt ℝ ∞ (fun p => setWeight lam S p U) p :=
  (contDiffOn_setWeight U).contDiffAt (hp.smoothDomain_mem_nhds hlam)

/-- The weights do not change to first order in a direction in which the squares of the entries of
the rows do not change to first order. -/
theorem fderiv_setWeight_eq_zero (hU : U ⊆ S) (h : ∀ i < S.card, ∀ c ∈ S,
      row (unitCoord lam S p) S i c * fderiv ℝ (fun p => row (unitCoord lam S p) S i c) p δ = 0) :
    fderiv ℝ (fun p => setWeight lam S p U) p δ = 0 := by
  have h₁ {c : ι} (hc : c ∈ S) : HasFDerivAt (fun p => height lam S p U.card c)
      (∑ l ∈ range U.card, (2 * row (unitCoord lam S p) S l c) •
        fderiv ℝ (fun p => row (unitCoord lam S p) S l c) p) p := by
    refine HasFDerivAt.fun_sum fun l _ => ?_
    have h := (hasFDerivAt_row hlam hp hc l).pow 2
    simpa using h
  have h₂ {c : ι} (hc : c ∈ S) : fderiv ℝ (fun p => height lam S p U.card c) p δ = 0 := by
    rw [(h₁ hc).fderiv, _root_.sum_apply]
    refine sum_eq_zero fun l hl => ?_
    rw [_root_.smul_apply, smul_eq_mul, mul_assoc,
      h l ((mem_range.mp hl).trans_le (card_le_card hU)) c hc, mul_zero]
  have h₃ {c : ι} (hc : c ∈ S) : HasFDerivAt
      (fun p => if c ∈ U then height lam S p U.card c else 1 - height lam S p U.card c)
      (if c ∈ U then fderiv ℝ (fun p => height lam S p U.card c) p else
        -fderiv ℝ (fun p => height lam S p U.card c) p) p := by
    split_ifs
    · exact (h₁ hc).differentiableAt.hasFDerivAt
    · exact (h₁ hc).differentiableAt.hasFDerivAt.const_sub 1
  unfold setWeight
  rw [(HasFDerivAt.finsetProd fun c hc => h₃ hc).fderiv, _root_.sum_apply]
  refine sum_eq_zero fun c hc => ?_
  rw [_root_.smul_apply]
  split_ifs
  · rw [h₂ hc, smul_zero]
  · rw [_root_.neg_apply, h₂ hc, neg_zero, smul_zero]

end Smooth

end StatementNotions.KhovanovFlow
