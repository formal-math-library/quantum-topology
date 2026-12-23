/-
Two-dimensional representations of the fusion rules of two generators with a long relation.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Two-dimensional representations of the dihedral fusion rules

For `k ≥ 2` let `g ^ 2 = 1`, `τ ^ 2 = 1 + τ` and `(g τ) ^ k = (τ g) ^ k`.  The ring so presented
has a basis of `4 k` alternating words, here labelled by the numbers below `4 k`: the label
`2 m - 1` is the word of length `m` that ends in `τ`, the label `2 m` that which ends in `g`, and
`4 k - 1` the common word of length `2 k`.  With `s = 2 cos (π / k)` two symmetric real matrices
satisfy these relations and have only scalars as commutant, and the sum of `ρ x * (ρ x)ᵀ` over
the labels is twice `k (3 - 2 c) / (1 - c)`, `c = cos (2 π / k)`, times the identity.

## Main definitions

* `FarTopology.Subfactor.CompositeWord.gLeft`, `tLeft`, `gRight`, `tRight`: the products of a
  label with the generators, as lists of labels.
* `FarTopology.Subfactor.CompositeWord.rep`: the representation on labels.
* `FarTopology.Subfactor.CompositeWord.codegree`: its formal codegree.

## Main results

* `FarTopology.Subfactor.CompositeWord.eq_smul_one_of_commute`: only scalars commute with it.
* `FarTopology.Subfactor.CompositeWord.sum_rep_mul_transpose`: the formal codegree.
-/

namespace FarTopology.Subfactor.CompositeWord

open Finset Matrix Real

noncomputable section

/-- The product `g x` of the label `x`. -/
def gLeft (x : ℕ) : List ℕ :=
  [if x % 4 = 0 ∨ x % 4 = 1 then x + 2 else x - 2]

/-- The product `τ x` of the label `x`. -/
def tLeft (k x : ℕ) : List ℕ :=
  if x = 0 then [1]
  else if x % 4 = 0 ∨ x % 4 = 1 then [x - 2, x]
  else if x + 1 = 4 * k then [4 * k - 2, x]
  else if x + 2 = 4 * k then [4 * k - 1]
  else [x + 2]

/-- The product `x g` of the label `x`. -/
def gRight (k x : ℕ) : List ℕ :=
  if x = 0 then [2]
  else if x % 2 = 0 then [x - 3]
  else if x + 1 = 4 * k then [4 * k - 3]
  else if x + 3 = 4 * k then [4 * k - 1]
  else [x + 3]

/-- The product `x τ` of the label `x`. -/
def tRight (x : ℕ) : List ℕ :=
  if x % 2 = 0 then [x + 1] else [x - 1, x]

/-- The image of the involution `g`. -/
def repG : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, -1]

/-- The off-diagonal entry of the image of `τ`. -/
def offEntry (k : ℕ) : ℝ :=
  √(5 - (2 * cos (π / k)) ^ 2) / 2

/-- The image of the generator `τ`. -/
def repT (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 + 2 * cos (π / k)) / 2, offEntry k; offEntry k, (1 - 2 * cos (π / k)) / 2]

/-- The image of a label: a word of length `2 n` is `(g τ) ^ n` or `(τ g) ^ n`, and one of length
`2 n + 1` is `τ (g τ) ^ n` or `g (τ g) ^ n`. -/
def rep (k x : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if x % 4 = 0 then (repT k * repG) ^ (x / 4)
  else if x % 4 = 1 then repT k * (repG * repT k) ^ (x / 4)
  else if x % 4 = 2 then repG * (repT k * repG) ^ (x / 4)
  else (repG * repT k) ^ (x / 4 + 1)

/-- The formal codegree `k (3 - 2 c) / (1 - c)`, `c = cos (2 π / k)`. -/
def codegree (k : ℕ) : ℝ :=
  k * (3 - 2 * cos (2 * π / k)) / (1 - cos (2 * π / k))

/-- The Chebyshev value `sin (n π / k) / sin (π / k)`. -/
def cheb (k : ℕ) (n : ℤ) : ℝ :=
  sin (n * (π / k)) / sin (π / k)

variable {k : ℕ}

/-- The square of the off-diagonal entry. -/
theorem offEntry_sq (k : ℕ) : offEntry k ^ 2 = (5 - (2 * cos (π / k)) ^ 2) / 4 := by
  rw [offEntry, div_pow, sq_sqrt (by nlinarith [cos_le_one (π / k), neg_one_le_cos (π / k)])]
  norm_num

/-- The off-diagonal entry is not zero. -/
theorem offEntry_ne_zero (k : ℕ) : offEntry k ≠ 0 := by
  have h := offEntry_sq k
  intro h0
  rw [h0] at h
  nlinarith [cos_le_one (π / k), neg_one_le_cos (π / k)]

/-- The image of `g` is an involution. -/
theorem repG_mul_repG : repG * repG = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [repG]

/-- The image of `τ` satisfies the golden relation. -/
theorem repT_mul_repT (k : ℕ) : repT k * repT k = 1 + repT k := by
  have h := offEntry_sq k
  ext i j
  fin_cases i <;> fin_cases j <;> simp [repT] <;> linarith [h]

/-- The image of `g` is symmetric. -/
theorem repG_transpose : repGᵀ = repG := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [repG]

/-- The image of `τ` is symmetric. -/
theorem repT_transpose (k : ℕ) : (repT k)ᵀ = repT k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [repT]

/-- **Only scalars commute with the two generators.** -/
theorem eq_smul_one_of_commute (A : Matrix (Fin 2) (Fin 2) ℝ) (hg : repG * A = A * repG)
    (ht : repT k * A = A * repT k) : A = A 0 0 • 1 := by
  have h01 := congrFun (congrFun hg 0) 1
  have h10 := congrFun (congrFun hg 1) 0
  simp [repG, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  have h := congrFun (congrFun ht 0) 1
  simp [repT, Matrix.mul_apply, Fin.sum_univ_two] at h
  have e01 : A 0 1 = 0 := by linarith
  have e10 : A 1 0 = 0 := by linarith
  rw [e01] at h
  have e11 : A 1 1 = A 0 0 := mul_left_cancel₀ (offEntry_ne_zero k) (by linarith)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e01, e10, e11]

section Angle

variable (hk : 2 ≤ k)
include hk

/-- The sine of `π / k` is positive. -/
theorem sin_angle_pos : 0 < sin (π / k) := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ (by linarith)).2 ?_)
  nlinarith [pi_pos]

/-- The recursion of the Chebyshev values. -/
theorem cheb_add_one (n : ℤ) :
    cheb k (n + 1) = 2 * cos (π / k) * cheb k n - cheb k (n - 1) := by
  have h := (sin_angle_pos hk).ne'
  simp only [cheb, Int.cast_add, Int.cast_sub, Int.cast_one, add_mul, sub_mul, one_mul, sin_add,
    sin_sub]
  field_simp
  ring

/-- The first Chebyshev value is one. -/
theorem cheb_one : cheb k 1 = 1 := by
  simp [cheb, (sin_angle_pos hk).ne']

/-- Two consecutive Chebyshev values lie on a conic. -/
theorem cheb_quadratic (n : ℕ) :
    cheb k n ^ 2 - 2 * cos (π / k) * cheb k n * cheb k (n - 1) + cheb k (n - 1) ^ 2 = 1 := by
  induction n with
  | zero =>
    have h := cheb_add_one hk 0
    have h0 : cheb k 0 = 0 := by simp [cheb]
    rw [zero_add, cheb_one hk, h0] at h
    simp only [Nat.cast_zero]
    have h1 : cheb k (0 - 1) = -1 := by linear_combination h
    rw [h0, h1]
    ring
  | succ n ih =>
    have h := cheb_add_one hk (n : ℤ)
    push_cast
    rw [add_sub_cancel_right, h]
    linear_combination ih

/-- A matrix with `P ^ 2 = 2 cos (π / k) P - 1` has its powers in the Chebyshev
values. -/
theorem pow_eq_cheb {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P * P = (2 * cos (π / k)) • P - 1) (n : ℕ) :
    P ^ n = cheb k n • P - cheb k (n - 1) • 1 := by
  induction n with
  | zero =>
    have h := cheb_add_one hk 0
    rw [zero_add, cheb_one hk] at h
    have h0 : cheb k 0 = 0 := by simp [cheb]
    rw [h0] at h
    simp only [Nat.cast_zero]
    have h1 : cheb k (0 - 1) = -1 := by linear_combination h
    rw [h0, h1]
    simp
  | succ n ih =>
    rw [pow_succ, ih, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hP]
    push_cast
    rw [add_sub_cancel_right, cheb_add_one hk (n : ℤ)]
    module

omit hk in
/-- The quadratic equation of the image of `g τ`. -/
theorem repG_mul_repT_sq :
    repG * repT k * (repG * repT k) = (2 * cos (π / k)) • (repG * repT k) - 1 := by
  have h := offEntry_sq k
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [repG, repT, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [h]

omit hk in
/-- The quadratic equation of the image of `τ g`. -/
theorem repT_mul_repG_sq :
    repT k * repG * (repT k * repG) = (2 * cos (π / k)) • (repT k * repG) - 1 := by
  have h := congrArg Matrix.transpose (repG_mul_repT_sq (k := k))
  simpa only [transpose_mul, transpose_sub, transpose_smul, transpose_one, repG_transpose,
    repT_transpose] using h

/-- The Chebyshev values at `k` and at `k - 1`. -/
theorem cheb_self : cheb k k = 0 ∧ cheb k ((k : ℤ) - 1) = 1 := by
  have h0 : (k : ℝ) ≠ 0 := by positivity
  have hs := (sin_angle_pos hk).ne'
  have e : (k : ℝ) * (π / k) = π := by field_simp
  refine ⟨by simp [cheb, e], ?_⟩
  rw [cheb, Int.cast_sub, Int.cast_natCast, Int.cast_one, sub_mul, e, one_mul, sin_pi_sub,
    div_self hs]

/-- **The long relation.** -/
theorem repG_mul_repT_pow_self : (repG * repT k) ^ k = -1 ∧ (repT k * repG) ^ k = -1 := by
  obtain ⟨h1, h2⟩ := cheb_self hk
  constructor <;>
    · rw [pow_eq_cheb hk (by first | exact repG_mul_repT_sq | exact repT_mul_repG_sq),
        h1, h2]
      simp

omit hk in
/-- The image of a word `(τ g) ^ j`. -/
theorem rep_four_mul (k j : ℕ) : rep k (4 * j) = (repT k * repG) ^ j := by simp [rep]

omit hk in
/-- The image of a word `τ (g τ) ^ j`. -/
theorem rep_four_mul_add_one (k j : ℕ) :
    rep k (4 * j + 1) = repT k * (repG * repT k) ^ j := by
  simp [rep, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega]

omit hk in
/-- The image of a word `g (τ g) ^ j`. -/
theorem rep_four_mul_add_two (k j : ℕ) :
    rep k (4 * j + 2) = repG * (repT k * repG) ^ j := by
  simp [rep, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega]

omit hk in
/-- The image of a word `(g τ) ^ (j + 1)`. -/
theorem rep_four_mul_add_three (k j : ℕ) : rep k (4 * j + 3) = (repG * repT k) ^ (j + 1) := by
  simp [rep, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega]

omit hk in
/-- Left multiplication by `g`. -/
theorem repG_mul_rep (k x : ℕ) : repG * rep k x = ((gLeft x).map (rep k)).sum := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ x = 4 * j + r := ⟨x / 4, x % 4, by omega, by omega⟩
  simp only [gLeft, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · rw [if_pos (by omega), rep_four_mul_add_two, Nat.add_zero, rep_four_mul]
  · rw [if_pos (by omega), rep_four_mul_add_three, rep_four_mul_add_one, pow_succ', mul_assoc]
  · rw [if_neg (by omega), Nat.add_sub_cancel, rep_four_mul_add_two, rep_four_mul, ← mul_assoc,
      repG_mul_repG, one_mul]
  · rw [if_neg (by omega), show 4 * j + 3 - 2 = 4 * j + 1 by omega, rep_four_mul_add_three,
      rep_four_mul_add_one, pow_succ', ← mul_assoc, ← mul_assoc, repG_mul_repG, one_mul]

/-- The word of length `2 k` is the same in both orders. -/
theorem rep_top : rep k (4 * k - 1) = (repT k * repG) ^ k := by
  obtain ⟨h1, h2⟩ := repG_mul_repT_pow_self hk
  rw [rep, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (4 * k - 1) / 4 + 1 = k by omega, h1, h2]

/-- Left multiplication by `τ`. -/
theorem repT_mul_rep {x : ℕ} (hx : x < 4 * k) :
    repT k * rep k x = ((tLeft k x).map (rep k)).sum := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ x = 4 * j + r := ⟨x / 4, x % 4, by omega, by omega⟩
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [tLeft, rep]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [tLeft, if_neg (by omega), if_pos (by omega),
        show 4 * (i + 1) + 0 - 2 = 4 * i + 2 by omega, Nat.add_zero]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, rep_four_mul,
        rep_four_mul_add_two]
      rw [pow_succ', mul_assoc, ← mul_assoc, repT_mul_repT, add_mul, one_mul]
  · rw [tLeft, if_neg (by omega), if_pos (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      rep_four_mul_add_one]
    rw [← mul_assoc, repT_mul_repT, add_mul, one_mul]
    refine congrArg (fun z => z + repT k * (repG * repT k) ^ j) ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [rep]
    · rw [show 4 * j + 1 - 2 = 4 * (j - 1) + 3 by omega, rep_four_mul_add_three,
        Nat.sub_add_cancel hj]
  · rw [tLeft, if_neg (by omega), if_neg (by omega), if_neg (by omega), rep_four_mul_add_two,
      ← mul_assoc, ← pow_succ']
    by_cases hjk : j + 1 = k
    · rw [if_pos (by omega), List.map_singleton, List.sum_singleton, rep_top hk, hjk]
    · rw [if_neg (by omega), List.map_singleton, List.sum_singleton,
        show 4 * j + 2 + 2 = 4 * (j + 1) by omega, rep_four_mul]
  · rw [tLeft, if_neg (by omega), if_neg (by omega), rep_four_mul_add_three]
    by_cases hjk : j + 1 = k
    · subst hjk
      rw [if_pos (by omega)]
      obtain ⟨h1, h2⟩ := repG_mul_repT_pow_self hk
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        rep_four_mul_add_three, show 4 * (j + 1) - 2 = 4 * j + 2 by omega, rep_four_mul_add_two]
      have hT' : (repT (j + 1) - 1) * repT (j + 1) = 1 := by
        rw [sub_mul, repT_mul_repT, one_mul]; abel
      have hg : repG * (repT (j + 1) * repG) ^ j = -(repT (j + 1) - 1) := by
        have e := congrArg ((repT (j + 1) - 1) * ·) h2
        simp only [pow_succ', ← mul_assoc, hT', one_mul, mul_neg, mul_one] at e
        exact e
      rw [hg, h1, mul_neg, mul_one]
      abel
    · rw [if_neg (by omega), if_neg (by omega), List.map_singleton, List.sum_singleton,
        show 4 * j + 3 + 2 = 4 * (j + 1) + 1 by omega, rep_four_mul_add_one]

omit hk in
/-- A sum below `4 k` is a sum of blocks of four. -/
theorem sum_range_four_mul {M : Type*} [AddCommMonoid M] (h : ℕ → M) (n : ℕ) :
    ∑ x ∈ range (4 * n), h x =
      ∑ j ∈ range n, (h (4 * j) + h (4 * j + 1) + h (4 * j + 2) + h (4 * j + 3)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ _ n, ← ih, show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
    simp only [← add_assoc]

omit hk in
/-- The squared Frobenius norm of a power written linearly in the matrix. -/
theorem trace_mul_transpose_pow {P : Matrix (Fin 2) (Fin 2) ℝ} {u v : ℝ} {n : ℕ}
    (hn : P ^ n = u • P - v • 1) :
    Matrix.trace (P ^ n * (P ^ n)ᵀ) =
      u ^ 2 * Matrix.trace (P * Pᵀ) - 2 * u * v * Matrix.trace P + 2 * v ^ 2 := by
  rw [hn]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  norm_num
  ring

/-- The traces of `(ρ x) (ρ x)ᵀ` in a block of four labels. -/
theorem trace_block (j : ℕ) :
    Matrix.trace (rep k (4 * j) * (rep k (4 * j))ᵀ) = 2 + cheb k j ^ 2 ∧
    Matrix.trace (rep k (4 * j + 1) * (rep k (4 * j + 1))ᵀ) = 2 + cheb k (j + 1) ^ 2 ∧
    Matrix.trace (rep k (4 * j + 2) * (rep k (4 * j + 2))ᵀ) = 2 + cheb k j ^ 2 ∧
    Matrix.trace (rep k (4 * j + 3) * (rep k (4 * j + 3))ᵀ) = 2 + cheb k (j + 1) ^ 2 := by
  have hb := offEntry_sq k
  have hq := cheb_quadratic hk j
  have hq' := cheb_quadratic hk (j + 1)
  have hP := pow_eq_cheb hk (repG_mul_repT_sq (k := k)) j
  have hP' := pow_eq_cheb hk (repG_mul_repT_sq (k := k)) (j + 1)
  have hQ := pow_eq_cheb hk (repT_mul_repG_sq (k := k)) j
  have h1 : Matrix.trace (repG * repT k * (repG * repT k)ᵀ) = 3 ∧
      Matrix.trace (repT k * repG * (repT k * repG)ᵀ) = 3 ∧
      Matrix.trace (repG * repT k) = 2 * cos (π / k) ∧
      Matrix.trace (repT k * repG) = 2 * cos (π / k) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [repG, repT, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diag] <;>
      linarith [hb]
  push_cast at hP' hq'
  rw [add_sub_cancel_right] at hP' hq'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rep_four_mul, trace_mul_transpose_pow hQ, h1.2.1, h1.2.2.2]
    linear_combination 2 * hq
  · rw [rep_four_mul_add_one, transpose_mul, repT_transpose, ← mul_assoc,
      Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, repT_mul_repT, add_mul, one_mul, add_mul,
      Matrix.trace_add, trace_mul_transpose_pow hP, h1.1, h1.2.2.1,
      cheb_add_one hk (j : ℤ), hP]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, repT, repG]
    simp
    linear_combination 2 * hq - cheb k j ^ 2 * hb
  · rw [rep_four_mul_add_two, transpose_mul, repG_transpose, ← mul_assoc,
      Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, repG_mul_repG, one_mul,
      trace_mul_transpose_pow hQ, h1.2.1, h1.2.2.2]
    linear_combination 2 * hq
  · rw [rep_four_mul_add_three, trace_mul_transpose_pow hP', h1.1, h1.2.2.1]
    linear_combination 2 * hq'

omit hk in
/-- A telescoping sum of cosines of even multiples of an angle. -/
theorem sum_range_cos_double (θ : ℝ) (n : ℕ) :
    2 * sin θ * ∑ j ∈ range n, cos (2 * j * θ) = sin ((2 * n - 1) * θ) + sin θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    rw [show (2 * ((n : ℝ) + 1) - 1) * θ = 2 * n * θ + θ by ring,
      show (2 * (n : ℝ) - 1) * θ = 2 * n * θ - θ by ring, sin_add, sin_sub]
    ring

omit hk in
/-- The half-angle form of `1 - cos (2 π / k)`. -/
theorem one_sub_cos_eq (k : ℕ) : 1 - cos (2 * π / k) = 2 * sin (π / k) ^ 2 := by
  rw [show 2 * π / k = 2 * (π / k) by ring, cos_two_mul, ← cos_sq_add_sin_sq (π / k)]
  ring

/-- The sum of the squares of the Chebyshev values over a period. -/
theorem sum_cheb_sq : ∑ j ∈ range k, cheb k j ^ 2 = k / (1 - cos (2 * π / k)) := by
  have hs := (sin_angle_pos hk).ne'
  have h0 : (k : ℝ) ≠ 0 := by positivity
  have hc := sum_range_cos_double (π / k) k
  have e : (2 * (k : ℝ) - 1) * (π / k) = 2 * π - π / k := by field_simp
  rw [e, sin_two_pi_sub, neg_add_cancel, mul_eq_zero, mul_eq_zero] at hc
  replace hc := hc.resolve_left (by simpa using hs)
  have h : ∀ j : ℕ, sin ((j : ℝ) * (π / k)) ^ 2 = 1 / 2 - cos (2 * j * (π / k)) / 2 := fun j => by
    rw [show 2 * (j : ℝ) * (π / k) = 2 * ((j : ℝ) * (π / k)) by ring, sin_sq_eq_half_sub]
  simp only [cheb, Int.cast_natCast, div_pow]
  rw [← Finset.sum_div, sum_congr rfl fun j _ => h j, sum_sub_distrib]
  simp only [← Finset.sum_div, hc, one_sub_cos_eq k]
  simp
  field_simp

/-- The sum of `(ρ x) (ρ x)ᵀ` over the labels. -/
theorem sum_rep_mul_transpose :
    ∑ x ∈ range (4 * k), rep k x * (rep k x)ᵀ =
      (2 * codegree k) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  classical
  set A := ∑ x ∈ range (4 * k), rep k x * (rep k x)ᵀ with hA
  have hgen : ∀ (R : Matrix (Fin 2) (Fin 2) ℝ) (l : ℕ → List ℕ), Rᵀ = R →
      (∀ x < 4 * k, R * rep k x = ((l x).map (rep k)).sum) →
      (∀ x < 4 * k, ∀ y ∈ l x, y < 4 * k) → (∀ x < 4 * k, (l x).Nodup) →
      (∀ x < 4 * k, ∀ y < 4 * k, y ∈ l x → x ∈ l y) → R * A = A * R := by
    intro R l hR hrep hlt hnd hsym
    let c : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun x y =>
      if y ∈ l x then rep k y * (rep k x)ᵀ else 0
    have h1 : R * A = ∑ x ∈ range (4 * k), ∑ y ∈ range (4 * k), c x y := by
      rw [hA, mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [mem_range] at hx
      rw [← mul_assoc, hrep x hx, ← List.sum_toFinset _ (hnd x hx), sum_mul,
        ← Finset.sum_filter]
      refine sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl
      simp only [List.mem_toFinset, mem_filter, mem_range]
      exact ⟨fun hy => ⟨hlt x hx y hy, hy⟩, fun hy => hy.2⟩
    have h2 : (R * A)ᵀ = R * A := by
      rw [h1, transpose_sum, sum_congr rfl fun x _ => transpose_sum _ _, sum_comm]
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      rw [mem_range] at hx hy
      simp only [c]
      by_cases h : y ∈ l x
      · rw [if_pos h, if_pos (hsym x hx y hy h), transpose_mul, transpose_transpose]
      · rw [if_neg h, if_neg fun h' => h (hsym y hy x hx h'), transpose_zero]
    have hAT : Aᵀ = A := by simp [hA, transpose_sum, transpose_mul]
    rw [← h2, transpose_mul, hR, hAT]
  have hg : repG * A = A * repG := by
    refine hgen repG gLeft repG_transpose (fun x _ => repG_mul_rep k x) (fun x hx y hy => ?_)
      (fun x _ => List.nodup_singleton _) fun x hx y hy h => ?_
    · simp only [gLeft, List.mem_singleton] at hy
      split_ifs at hy <;> omega
    · simp only [gLeft, List.mem_singleton] at h ⊢
      split_ifs at h ⊢ <;> omega
  have ht : repT k * A = A * repT k := by
    refine hgen (repT k) (tLeft k) (repT_transpose k) (fun x hx => repT_mul_rep hk hx)
      (fun x hx y hy => ?_) (fun x hx => ?_) fun x hx y hy h => ?_
    · simp only [tLeft] at hy
      split_ifs at hy <;> simp at hy <;> omega
    · simp only [tLeft]
      split_ifs <;> simp <;> omega
    · simp only [tLeft] at h ⊢
      split_ifs at h ⊢ <;> simp at h ⊢ <;> omega
  have hscal := eq_smul_one_of_commute A hg ht
  have htr : Matrix.trace A = 4 * codegree k := by
    rw [hA, Matrix.trace_sum, sum_range_four_mul]
    rw [sum_congr rfl fun j _ => by
      rw [(trace_block hk j).1, (trace_block hk j).2.1, (trace_block hk j).2.2.1,
        (trace_block hk j).2.2.2]]
    have hsh : ∑ j ∈ range k, cheb k ((j : ℤ) + 1) ^ 2 = ∑ j ∈ range k, cheb k j ^ 2 := by
      have h1 := sum_range_succ' (fun j : ℕ => cheb k j ^ 2) k
      have h2 := sum_range_succ (fun j : ℕ => cheb k j ^ 2) k
      rw [(cheb_self hk).1] at h2
      have h0 : cheb k 0 = 0 := by simp [cheb]
      push_cast at h1 h2
      rw [h0] at h1
      linarith
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, hsh, sum_cheb_sq hk, codegree]
    have hne : 1 - cos (2 * π / k) ≠ 0 := by
      rw [one_sub_cos_eq k]
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (sin_angle_pos hk).ne')
    field_simp
    ring
  rw [hscal] at htr ⊢
  rw [Matrix.trace_smul, Matrix.trace_one] at htr
  simp at htr
  rw [show A 0 0 = 2 * codegree k by linarith]

end Angle

end

end FarTopology.Subfactor.CompositeWord
