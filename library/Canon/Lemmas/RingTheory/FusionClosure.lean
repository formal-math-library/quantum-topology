import Canon.Lemmas.RingTheory.PositiveTrace
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Real.Basic

/-!
# Multiplicatively closed sets of labels in a finite system of fusion rules

A finite system of fusion rules with duality is a finite set of labels `ι` with multiplicities
`N i j k : ℕ` (the multiplicity of `k` in the product of `i` and `j`), a unit label and an
involution `dual`, subject to associativity, the unit laws, `N i j one = 1` exactly when
`j = dual i`, and Frobenius reciprocity `N (dual i) k j = N i j k`.  The simple objects of a
fusion category over an algebraically closed field give such a system.

The main result, `FusionClosure.dual_mem`, says that a set of labels closed under the
product is closed under duality; if it is non-empty it contains the unit
(`FusionClosure.one_mem`).  This is the combinatorial heart of the fact that a full
subcategory of a fusion category that is closed under tensor products, direct sums and
direct summands is rigid.

The proof applies `PositiveTrace.exists_pow_trace_ne_zero` to the real algebra spanned by the
matrices of left multiplication by the labels, with transposition as involution and the
entry at the unit label as its tracial functional.
-/

namespace FusionClosure

open Matrix

variable {ι : Type*}

/-- The axioms of a finite system of fusion rules with duality. -/
structure IsFusionSystem [Fintype ι] [DecidableEq ι] (N : ι → ι → ι → ℕ) (one : ι)
    (dual : ι → ι) : Prop where
  assoc : ∀ i j k l, ∑ u, N i j u * N u k l = ∑ u, N j k u * N i u l
  one_left : ∀ j k, N one j k = if j = k then 1 else 0
  one_right : ∀ i k, N i one k = if i = k then 1 else 0
  dual_one : ∀ i j, N i j one = if j = dual i then 1 else 0
  dual_dual : ∀ i, dual (dual i) = i
  frobenius : ∀ i j k, N (dual i) k j = N i j k

variable {N : ι → ι → ι → ℕ} {one : ι} {dual : ι → ι}

/-- The real matrix of left multiplication by the label `i`: its `(k, j)` entry is the
multiplicity of `k` in the product of `i` and `j`. -/
def leftMul (N : ι → ι → ι → ℕ) (i : ι) : Matrix ι ι ℝ :=
  Matrix.of fun k j => (N i j k : ℝ)

/-- The entries of the matrix of left multiplication are the multiplicities. -/
@[simp]
theorem leftMul_apply (i k j : ι) : leftMul N i k j = (N i j k : ℝ) := rfl

/-- The linear span of the matrices of left multiplication. -/
def span (N : ι → ι → ι → ℕ) : Submodule ℝ (Matrix ι ι ℝ) :=
  Submodule.span ℝ (Set.range (leftMul N))

/-- A matrix of left multiplication lies in the span of these matrices. -/
theorem leftMul_mem_span (i : ι) : leftMul N i ∈ span N :=
  Submodule.subset_span ⟨i, rfl⟩

variable [Fintype ι] [DecidableEq ι]

/-- The matrices of left multiplication multiply by the fusion rules, by associativity. -/
theorem leftMul_mul (h : IsFusionSystem N one dual) (i j : ι) :
    leftMul N i * leftMul N j = ∑ u, (N i j u : ℝ) • leftMul N u := by
  ext l k
  simp only [Matrix.mul_apply, leftMul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have := h.assoc i j k l
  have h2 : ((∑ u, N i j u * N u k l : ℕ) : ℝ) = ((∑ u, N j k u * N i u l : ℕ) : ℝ) := by
    rw [this]
  push_cast at h2
  rw [h2]
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

/-- Left multiplication by the unit label is the identity matrix. -/
theorem leftMul_one (h : IsFusionSystem N one dual) : leftMul N one = 1 := by
  ext k j
  simp only [leftMul_apply, h.one_left, Matrix.one_apply]
  by_cases hjk : j = k
  · simp [hjk]
  · simp [hjk, Ne.symm hjk]

/-- The transpose of left multiplication by a label is left multiplication by its dual, by
Frobenius reciprocity. -/
theorem leftMul_transpose (h : IsFusionSystem N one dual) (i : ι) :
    (leftMul N i)ᵀ = leftMul N (dual i) := by
  ext k j
  simp only [Matrix.transpose_apply, leftMul_apply, h.frobenius]

/-- The unit label is its own dual. -/
theorem dual_one_eq (h : IsFusionSystem N one dual) : dual one = one := by
  have h1 := h.dual_one one one
  rw [h.one_left] at h1
  by_contra hne
  simp [Ne.symm hne] at h1

/-- The product of two labels is not zero. -/
theorem exists_ne_zero (h : IsFusionSystem N one dual) (i j : ι) : ∃ k, N i j k ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := h.assoc i j (dual j) i
  have h2 : ∑ u, N i j u * N u (dual j) i = 0 :=
    Finset.sum_eq_zero fun u _ => by rw [hcon u, zero_mul]
  rw [h2] at h1
  have h3 : N j (dual j) one * N i one i = 0 :=
    Finset.sum_eq_zero_iff.1 h1.symm one (Finset.mem_univ _)
  rw [h.dual_one, h.one_right] at h3
  simp at h3

/-- An element of the span is determined by its column at the unit label. -/
theorem eq_sum_of_mem_span (h : IsFusionSystem N one dual) {X : Matrix ι ι ℝ}
    (hX : X ∈ span N) : X = ∑ i, X i one • leftMul N i := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [Fintype.sum_eq_single i]
    · rw [leftMul_apply, h.one_right, if_pos rfl, Nat.cast_one, one_smul]
    · intro b hb
      rw [leftMul_apply, h.one_right, if_neg (Ne.symm hb), Nat.cast_zero, zero_smul]
  | zero => simp
  | add x y _ _ hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  | smul c x _ hx =>
    conv_lhs => rw [hx]
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

/-- In the span, the row at the unit label is the column at the unit label read through
duality. -/
theorem row_one_of_mem_span (h : IsFusionSystem N one dual) {X : Matrix ι ι ℝ}
    (hX : X ∈ span N) (j : ι) : X one j = X (dual j) one := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simp only [leftMul_apply, h.dual_one, h.one_right]
    by_cases hj : j = dual i
    · have : i = dual j := by rw [hj, h.dual_dual]
      rw [if_pos hj, if_pos this]
    · have : i ≠ dual j := fun hi => hj (by rw [hi, h.dual_dual])
      rw [if_neg hj, if_neg this]
  | zero => simp
  | add x y _ _ hx hy => simp only [Matrix.add_apply, hx, hy]
  | smul c x _ hx => simp only [Matrix.smul_apply, hx]

/-- The span of the matrices of left multiplication is closed under products. -/
theorem mul_mem_span (h : IsFusionSystem N one dual) {X Y : Matrix ι ι ℝ}
    (hX : X ∈ span N) (hY : Y ∈ span N) : X * Y ∈ span N := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hY using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [leftMul_mul h]
      exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (leftMul_mem_span u)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx

/-- The span of the matrices of left multiplication is closed under transposition. -/
theorem transpose_mem_span (h : IsFusionSystem N one dual) {X : Matrix ι ι ℝ}
    (hX : X ∈ span N) : Xᵀ ∈ span N := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [leftMul_transpose h]
    exact leftMul_mem_span _
  | zero => rw [Matrix.transpose_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.transpose_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.transpose_smul]; exact Submodule.smul_mem _ _ hx

/-- The entry at the unit label is a tracial functional on the span. -/
theorem unitCoeff_comm (h : IsFusionSystem N one dual) {X Y : Matrix ι ι ℝ}
    (hX : X ∈ span N) (hY : Y ∈ span N) : (X * Y) one one = (Y * X) one one := by
  simp only [Matrix.mul_apply]
  rw [← Equiv.sum_comp (Equiv.ofBijective dual
    (Function.Involutive.bijective h.dual_dual))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.ofBijective_apply]
  rw [row_one_of_mem_span h hX, row_one_of_mem_span h hY j, h.dual_dual, mul_comm]

/-- The real algebra spanned by the matrices of left multiplication. -/
def algebra (h : IsFusionSystem N one dual) : Subalgebra ℝ (Matrix ι ι ℝ) where
  carrier := span N
  mul_mem' hX hY := mul_mem_span h hX hY
  add_mem' hX hY := Submodule.add_mem _ hX hY
  algebraMap_mem' r := by
    have : (algebraMap ℝ (Matrix ι ι ℝ)) r = r • leftMul N one := by
      rw [leftMul_one h, Algebra.algebraMap_eq_smul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (leftMul_mem_span one)

/-- Transposition on the algebra of a fusion system. -/
def star (h : IsFusionSystem N one dual) : algebra h →ₗ[ℝ] algebra h where
  toFun X := ⟨(X : Matrix ι ι ℝ)ᵀ, transpose_mem_span h X.2⟩
  map_add' X Y := by ext1; simp
  map_smul' c X := by ext1; simp

/-- The involution of the algebra of a fusion system is transposition of matrices. -/
@[simp]
theorem coe_star (h : IsFusionSystem N one dual) (X : algebra h) :
    ((star h X : algebra h) : Matrix ι ι ℝ) = (X : Matrix ι ι ℝ)ᵀ := rfl

/-- The entry at the unit label, as a functional on the algebra of a fusion system. -/
def unitCoeff (h : IsFusionSystem N one dual) : algebra h →ₗ[ℝ] ℝ where
  toFun X := (X : Matrix ι ι ℝ) one one
  map_add' X Y := by simp
  map_smul' c X := by simp

/-- The functional of the algebra of a fusion system reads the entry at the unit label. -/
@[simp]
theorem unitCoeff_apply (h : IsFusionSystem N one dual) (X : algebra h) :
    unitCoeff h X = (X : Matrix ι ι ℝ) one one := rfl

/-- Transposition and the entry at the unit label make the algebra of a fusion system an
algebra with involution and positive tracial functional: the value on `X * Xᵀ` is the sum of
the squares of the entries of the row of `X` at the unit label. -/
theorem isPositiveTrace (h : IsFusionSystem N one dual) :
    PositiveTrace.IsPositiveTrace (star h) (unitCoeff h) where
  map_mul X Y := by
    ext1
    simp [Matrix.transpose_mul]
  involutive X := by
    ext1
    simp
  comm X Y := unitCoeff_comm h X.2 Y.2
  map_star X := by simp
  pos X hX := by
    have hsum : unitCoeff h (X * star h X) = ∑ j, (X : Matrix ι ι ℝ) one j ^ 2 := by
      simp [Matrix.mul_apply, pow_two]
    rw [hsum]
    have hnonneg : 0 ≤ ∑ j, (X : Matrix ι ι ℝ) one j ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    refine lt_of_le_of_ne hnonneg fun h0 => hX ?_
    have hrow : ∀ j, (X : Matrix ι ι ℝ) one j = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h0.symm j
        (Finset.mem_univ _)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hcol : ∀ i, (X : Matrix ι ι ℝ) i one = 0 := fun i => by
      have := row_one_of_mem_span h X.2 (dual i)
      rw [h.dual_dual] at this
      rw [← this]
      exact hrow _
    ext1
    rw [eq_sum_of_mem_span h X.2]
    simp [hcol]

/-- Every power of the matrix of left multiplication by a label has non-negative entries and
no zero column. -/
theorem pow_leftMul_pos (h : IsFusionSystem N one dual) (x : ι) (m : ℕ) :
    (∀ k j, 0 ≤ (leftMul N x ^ m) k j) ∧ ∀ j, ∃ k, 0 < (leftMul N x ^ m) k j := by
  induction m with
  | zero =>
    refine ⟨fun k j => ?_, fun j => ⟨j, ?_⟩⟩
    · rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    · rw [pow_zero, Matrix.one_apply_eq]; norm_num
  | succ m ih =>
    obtain ⟨hnn, hpos⟩ := ih
    have hP : ∀ k j, 0 ≤ leftMul N x k j := fun k j => by
      rw [leftMul_apply]; exact Nat.cast_nonneg _
    refine ⟨fun k j => ?_, fun j => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun u _ => mul_nonneg (hnn k u) (hP u j)
    · obtain ⟨u, hu⟩ := exists_ne_zero h x j
      obtain ⟨k, hk⟩ := hpos u
      refine ⟨k, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      have hterm : 0 < (leftMul N x ^ m) k u * leftMul N x u j := by
        refine mul_pos hk ?_
        rw [leftMul_apply]
        exact Nat.cast_pos.2 (Nat.pos_of_ne_zero hu)
      refine lt_of_lt_of_le hterm ?_
      exact Finset.single_le_sum (f := fun w => (leftMul N x ^ m) k w * leftMul N x w j)
        (fun w _ => mul_nonneg (hnn k w) (hP w j)) (Finset.mem_univ u)

/-- Some positive power of a label contains the unit label: the `(one, one)` entry of a
positive power of the matrix of left multiplication is not zero. -/
theorem exists_pow_leftMul_one_ne_zero (h : IsFusionSystem N one dual) (x : ι) :
    ∃ n : ℕ, 1 ≤ n ∧ (leftMul N x ^ n) one one ≠ 0 := by
  let a : algebra h := ⟨leftMul N x, leftMul_mem_span x⟩
  have hcoe : ∀ n : ℕ, ((a ^ n : algebra h) : Matrix ι ι ℝ) = leftMul N x ^ n := fun n => by
    simp [a]
  have hnil : ¬ IsNilpotent a := by
    rintro ⟨n, hn⟩
    have h0 : leftMul N x ^ n = 0 := by rw [← hcoe, hn]; rfl
    obtain ⟨k, hk⟩ := (pow_leftMul_pos h x n).2 one
    rw [h0] at hk
    simp at hk
  obtain ⟨n, hn1, hn⟩ := PositiveTrace.exists_pow_trace_ne_zero (isPositiveTrace h) hnil
  refine ⟨n, hn1, ?_⟩
  have : unitCoeff h (a ^ n) = (leftMul N x ^ n) one one := by
    rw [unitCoeff_apply, hcoe]
  rwa [this] at hn

/-- The labels occurring in a positive power of `x` lie in every set of labels that contains
`x` and is closed under the product. -/
theorem mem_of_pow_leftMul_ne_zero (h : IsFusionSystem N one dual) {D : Set ι}
    (hD : ∀ i j k, i ∈ D → j ∈ D → N i j k ≠ 0 → k ∈ D) {x : ι} (hx : x ∈ D) (m : ℕ)
    (k : ι) (hk : (leftMul N x ^ (m + 1)) k one ≠ 0) : k ∈ D := by
  induction m generalizing k with
  | zero =>
    rw [zero_add, pow_one, leftMul_apply, h.one_right] at hk
    by_cases hxk : x = k
    · exact hxk ▸ hx
    · simp [hxk] at hk
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply] at hk
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have h1 : leftMul N x k u ≠ 0 := left_ne_zero_of_mul hu
    have h2 : (leftMul N x ^ (m + 1)) u one ≠ 0 := right_ne_zero_of_mul hu
    rw [leftMul_apply] at h1
    exact hD x u k hx (ih u h2) (by exact_mod_cast h1)

/-- A set of labels of a finite system of fusion rules that is closed under the product is
closed under duality. -/
theorem dual_mem (h : IsFusionSystem N one dual) {D : Set ι}
    (hD : ∀ i j k, i ∈ D → j ∈ D → N i j k ≠ 0 → k ∈ D) {x : ι} (hx : x ∈ D) :
    dual x ∈ D := by
  obtain ⟨n, hn1, hn⟩ := exists_pow_leftMul_one_ne_zero h x
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hentry : (leftMul N x ^ (m + 1)) one one = (leftMul N x ^ m) (dual x) one := by
    rw [pow_succ', Matrix.mul_apply]
    simp only [leftMul_apply, h.dual_one]
    simp
  rw [hentry] at hn
  cases m with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at hn
    have hdx : dual x = one := by
      by_contra hne
      simp [hne] at hn
    have : x = one := by rw [← h.dual_dual x, hdx, dual_one_eq h]
    rw [hdx, ← this]
    exact hx
  | succ m => exact mem_of_pow_leftMul_ne_zero h hD hx m (dual x) hn

/-- A non-empty set of labels that is closed under the product contains the unit label. -/
theorem one_mem (h : IsFusionSystem N one dual) {D : Set ι}
    (hD : ∀ i j k, i ∈ D → j ∈ D → N i j k ≠ 0 → k ∈ D) (hne : D.Nonempty) : one ∈ D := by
  obtain ⟨x, hx⟩ := hne
  refine hD x (dual x) one hx (dual_mem h hD hx) ?_
  rw [h.dual_one]
  simp

end FusionClosure
