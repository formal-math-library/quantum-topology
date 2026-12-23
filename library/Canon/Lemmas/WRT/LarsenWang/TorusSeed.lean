/-
The block that an eigenvector in the middle colour spans, for two curves crossing once.
-/
import Canon.Lemmas.WRT.LarsenWang.CurvePair
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Real.Sqrt

/-!
# The block of a seed in the middle colour

For two symmetric curve operators `x`, `y` with both q-Serre relations, a seed is a vector of the
middle colour of `x` that the projection of `y` back to that colour multiplies by a real number
`ν`.  Its images under the steps upwards span a block stable under both operators, in which `y` is
a Jacobi matrix.  The length of the block determines `ν` and the matrix.

## Main definitions

* `WRT.LarsenWang.IsTorusPair`: such a pair;
* `WRT.LarsenWang.IsTorusPair.IsSeed`, `WRT.LarsenWang.blockVector`,
  `WRT.LarsenWang.blockMatrix`.

## Main results

* `WRT.LarsenWang.IsTorusPair.IsSeed.apply_unitVector`: the action on the block;
* `WRT.LarsenWang.IsTorusPair.IsSeed.blockMatrix_eq`: the length determines the matrix.
-/

noncomputable section

open Finset
open scoped InnerProductSpace ComplexConjugate

namespace WRT.LarsenWang

variable {A : ℂˣ} {m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The operators of two curves crossing once: curve operators with both q-Serre relations. -/
structure IsTorusPair (A : ℂˣ) (m : ℕ) (x y : Module.End ℂ V) : Prop where
  /-- The first operator. -/
  left : IsCurveOperator A m x
  /-- The second operator. -/
  right : IsCurveOperator A m y
  /-- The relation quadratic in the first. -/
  serre_left : SerreRelation A x y
  /-- The relation quadratic in the second. -/
  serre_right : SerreRelation A y x

/-- The successive steps upwards from `u`. -/
def blockVector (A : ℂˣ) (m : ℕ) (x y : Module.End ℂ V) (u : V) : ℕ → V
  | 0 => u
  | k + 1 => colourProj A m x (k + 1) (y (blockVector A m x y u k))

/-- The ratio of the squared norms of successive steps. -/
def returnCoeff (A : ℂˣ) (m : ℕ) (x y : Module.End ℂ V) (u : V) (k : ℕ) : ℝ :=
  ‖blockVector A m x y u (k + 1)‖ ^ 2 / ‖blockVector A m x y u k‖ ^ 2

/-- A step normalised. -/
def unitVector (A : ℂˣ) (m : ℕ) (x y : Module.End ℂ V) (u : V) (k : ℕ) : V :=
  (‖blockVector A m x y u k‖⁻¹ : ℂ) • blockVector A m x y u k

/-- The Jacobi matrix with middle entry `ν` and the squares `c` beside the diagonal. -/
def blockMatrix (L : ℕ) (ν : ℝ) (c : ℕ → ℝ) : Matrix (Fin L) (Fin L) ℂ := fun l k =>
  (if (l : ℕ) = k + 1 then (Real.sqrt (c k) : ℂ) else 0) +
    (if (k : ℕ) = l + 1 then (Real.sqrt (c l) : ℂ) else 0) +
      if (l : ℕ) = 0 ∧ (k : ℕ) = 0 then (ν : ℂ) else 0

namespace IsTorusPair

variable {x y : Module.End ℂ V}

/-- A vector of the middle colour that `y` followed by the projection back multiplies
by the real number `ν`. -/
structure IsSeed (A : ℂˣ) (m : ℕ) (x y : Module.End ℂ V) (u : V) (ν : ℝ) : Prop where
  /-- It has the middle colour. -/
  colour : x u = colourValue A (0 : ℕ) • u
  /-- Its value. -/
  middle : colourProj A m x 0 (y u) = (ν : ℂ) • u

variable (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (h : IsTorusPair A m x y) (hm : 0 < m)
include hA h hm

namespace IsSeed

variable {u : V} {ν : ℝ} (hu : IsSeed A m x y u ν)
include hu

omit h hm in
/-- The steps have their colours. -/
theorem apply_blockVector (h : IsTorusPair A m x y) :
    ∀ k, x (blockVector A m x y u k) = colourValue A k • blockVector A m x y u k
  | 0 => hu.colour
  | k + 1 => h.left.apply_colourProj hA (k + 1) _

omit hA h hu in
/-- There are at most `m` steps. -/
theorem blockVector_eq_zero {k : ℕ} (hk : m ≤ k) : blockVector A m x y u k = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [blockVector, colourProj, if_neg (by omega), LinearMap.zero_apply]

/-- A step up returns to a multiple. -/
theorem exists_return : ∀ k, ∃ a : ℂ, colourProj A m x k (y (blockVector A m x y u (k + 1))) = a •
    blockVector A m x y u k := by
  intro k
  induction k with
  | zero =>
    rcases le_or_gt m 1 with h1 | h1
    · exact ⟨0, by rw [blockVector_eq_zero hm h1, map_zero, map_zero, zero_smul]⟩
    have e := h.left.path_zero hA h.serre_left hm h.serre_right hu.colour
    rw [hu.middle, map_smul, map_smul, hu.middle, smul_smul, smul_smul] at e
    refine ⟨(2 * colourValue A (0 : ℕ) - powerValue A 2 * colourValue A (1 : ℕ))⁻¹ *
      (-(powerDiff A 2 ^ 2 * colourValue A (0 : ℕ)) -
        (2 * colourValue A (0 : ℕ) - powerValue A 2 * colourValue A (0 : ℕ)) * ν * ν), ?_⟩
    rw [mul_smul, sub_smul, show blockVector A m x y u 0 = u from rfl, ← e, add_sub_cancel_left,
      inv_smul_smul₀ (coeff_up_ne_zero hA h1)]
    rfl
  | succ k ih =>
    rcases le_or_gt m (k + 2) with h1 | h1
    · exact ⟨0, by rw [blockVector_eq_zero hm h1, map_zero, map_zero, zero_smul]⟩
    obtain ⟨a, ha⟩ := ih
    have e := h.left.path_succ hA h.serre_left h.serre_right (show k + 1 < m by omega)
      (apply_blockVector hA hu h (k + 1))
    rw [ha, map_smul, map_smul, show colourProj A m x (k + 1) (y (blockVector A m x y u k)) =
        blockVector A m x y u (k + 1) from rfl, smul_smul] at e
    refine ⟨(2 * colourValue A (k + 1 : ℕ) - powerValue A 2 * colourValue A (k + 2 : ℕ))⁻¹ *
      (-(powerDiff A 2 ^ 2 * colourValue A (k + 1 : ℕ)) -
        (2 * colourValue A (k + 1 : ℕ) - powerValue A 2 * colourValue A k) * a), ?_⟩
    rw [mul_smul, sub_smul, ← e, add_sub_cancel_left,
      inv_smul_smul₀ (coeff_up_ne_zero hA (k := k + 1) h1)]
    rfl

/-- The factor of a return is the ratio of the squared norms. -/
theorem return_eq (k : ℕ) : colourProj A m x k (y (blockVector A m x y u (k + 1))) =
    (returnCoeff A m x y u k : ℂ) • blockVector A m x y u k := by
  rcases eq_or_ne (blockVector A m x y u k) 0 with h0 | h0
  · rw [show blockVector A m x y u (k + 1) = 0 by rw [blockVector, h0, map_zero, map_zero], h0,
      map_zero, map_zero,
      smul_zero]
  obtain ⟨a, ha⟩ := exists_return hA h hm hu k
  have hkm : k < m := lt_of_not_ge fun hk => h0 (blockVector_eq_zero hm hk)
  have hi : ⟪blockVector A m x y u k, colourProj A m x k (y (blockVector A m x y u (k + 1)))⟫_ℂ =
      ⟪blockVector A m x y u (k + 1), blockVector A m x y u (k + 1)⟫_ℂ := by
    rw [← (h.left.isSymmetric_colourProj hA k) _ _, h.left.colourProj_of_eigen hA hkm.le
      (apply_blockVector hA hu h k) k, if_pos rfl, ← h.right.isSymmetric _ _]
    by_cases hk : k + 1 ≤ m
    · conv_lhs =>
        rw [← (show colourProj A m x (k + 1) (blockVector A m x y u (k + 1)) =
            blockVector A m x y u (k + 1) by
        rw [h.left.colourProj_of_eigen hA hk (apply_blockVector hA hu h (k + 1)), if_pos rfl])]
      rw [← (h.left.isSymmetric_colourProj hA (k + 1)) _ _]
      rfl
    · omega
  rw [ha, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  have hne : (‖(blockVector A m x y u) k‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa using h0)
  rw [ha, show a = (returnCoeff A m x y u k : ℂ) by
    rw [returnCoeff, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow, eq_div_iff hne]
    exact hi]

/-- The action on the first step. -/
theorem apply_blockVector_zero : y (blockVector A m x y u 0) = (ν : ℂ) • blockVector A m x y u 0 +
    blockVector A m x y u 1 := by
  conv_lhs => rw [h.left.apply_eq_add hA h.serre_left hm (apply_blockVector hA hu h 0)]
  show colourProj A m x 0 (y u) + blockVector A m x y u 1 = _
  rw [hu.middle]
  rfl

/-- The action on the further steps. -/
theorem apply_blockVector_succ (k : ℕ) :
    y (blockVector A m x y u (k + 1)) = (returnCoeff A m x y u k : ℂ) • blockVector A m x y u k +
        blockVector A m x y u (k + 2) := by
  rcases le_or_gt m (k + 1) with hk | hk
  · have h1 := blockVector_eq_zero (A := A) (x := x) (y := y) (u := u) hm hk
    rw [h1, map_zero, show blockVector A m x y u (k + 2) = 0 from blockVector_eq_zero hm (by omega),
      show returnCoeff A m x y u k = 0 by rw [returnCoeff, h1]; simp, Complex.ofReal_zero,
          zero_smul, add_zero]
  · rw [h.left.apply_eq_add hA h.serre_left hk (apply_blockVector hA hu h (k + 1)),
      Nat.add_sub_cancel, return_eq hA h hm hu]
    rfl

omit hA h hm hu in
/-- A step is its norm times the normalised step. -/
theorem norm_smul_unitVector (k : ℕ) : (‖(blockVector A m x y u) k‖ : ℂ) • unitVector A m x y u k =
    blockVector A m x y u k := by
  rcases eq_or_ne (blockVector A m x y u k) 0 with h0 | h0
  · simp [unitVector, h0]
  · rw [unitVector, smul_smul, mul_inv_cancel₀ (by simpa using h0), one_smul]

omit hA h hm hu in
/-- The root of a ratio of squared norms. -/
theorem sqrt_returnCoeff (k : ℕ) : Real.sqrt (returnCoeff A m x y u k) =
    ‖(blockVector A m x y u) (k + 1)‖ / ‖(blockVector A m x y u) k‖ := by
  rw [returnCoeff, ← div_pow, Real.sqrt_sq (by positivity)]

/-- The action on the normalised first step. -/
theorem apply_unitVector_zero :
    y (unitVector A m x y u 0) = (ν : ℂ) • unitVector A m x y u 0 +
        (Real.sqrt (returnCoeff A m x y u 0) : ℂ) • unitVector A m x y u 1 := by
  rw [unitVector, map_smul, apply_blockVector_zero hA h hm hu, smul_add,
    ← norm_smul_unitVector (A := A) (m := m) (x := x) (y := y) (u := u) 1, sqrt_returnCoeff,
    smul_comm _ (ν : ℂ), smul_smul (‖(blockVector A m x y u) 0‖⁻¹ : ℂ), Complex.ofReal_div,
        div_eq_inv_mul]

/-- The action on the further normalised steps. -/
theorem apply_unitVector_succ (k : ℕ) : y (unitVector A m x y u (k + 1)) =
    (Real.sqrt (returnCoeff A m x y u k) : ℂ) • unitVector A m x y u k +
        (Real.sqrt (returnCoeff A m x y u (k + 1)) : ℂ) • unitVector A m x y u (k + 2) := by
  rw [sqrt_returnCoeff, sqrt_returnCoeff]
  simp only [unitVector, map_smul, apply_blockVector_succ hA h hm hu, smul_add, smul_smul,
    returnCoeff]
  push_cast
  congr 1
  · rcases eq_or_ne (‖(blockVector A m x y u) k‖ : ℂ) 0 with h0 | h0
    · simp [h0]
    rcases eq_or_ne (‖(blockVector A m x y u) (k + 1)‖ : ℂ) 0 with h1 | h1
    · simp [h1]
    congr 1
    field_simp
  · rcases eq_or_ne (blockVector A m x y u (k + 2)) 0 with h0 | h0
    · simp [h0]
    have h2 : (‖(blockVector A m x y u) (k + 2)‖ : ℂ) ≠ 0 := by simpa using h0
    congr 1
    field_simp

omit hm in
/-- The normalised steps have their colours. -/
theorem apply_left_unitVector (k : ℕ) : x (unitVector A m x y u k) = colourValue A k •
    unitVector A m x y u k := by
  rw [unitVector, map_smul, apply_blockVector hA hu h k, smul_comm]

/-- The action on the block as a Jacobi matrix. -/
theorem apply_unitVector {L : ℕ} (hL : ∀ k, L ≤ k → blockVector A m x y u k = 0) (k : Fin L) :
    y (unitVector A m x y u k) = ∑ l : Fin L, blockMatrix L ν (returnCoeff A m x y u) l k •
        unitVector A m x y u l := by
  have hz : ∀ k, L ≤ k → unitVector A m x y u k = 0 := fun k hk =>
      by rw [unitVector, hL k hk, smul_zero]
  have hsum : ∀ n : ℕ, ∀ a : ℂ, ∑ l : Fin L, (if (l : ℕ) = n then a else 0) •
      unitVector A m x y u l = a • unitVector A m x y u n :=
    fun n a => by
    rcases lt_or_ge n L with hn | hn
    · rw [sum_eq_single ⟨n, hn⟩ (fun l _ hl => by
        rw [if_neg (fun hl' => hl (Fin.ext hl')), zero_smul]) (by simp), if_pos rfl]
    · rw [hz n hn, smul_zero]
      exact sum_eq_zero fun l _ => by rw [if_neg (by have := l.2; omega), zero_smul]
  simp only [blockMatrix, add_smul, sum_add_distrib]
  rw [hsum ((k : ℕ) + 1)]
  rcases k with ⟨k, hk⟩
  rcases k with - | k
  · simp only [and_true, hsum 0, apply_unitVector_zero hA h hm hu, zero_add,
      eq_comm (a := (0 : ℕ)), Nat.succ_ne_zero, if_false, zero_smul, sum_const_zero, add_zero]
    abel
  · simp only [Nat.succ_ne_zero, and_false, if_false, zero_smul, sum_const_zero, add_zero]
    rw [apply_unitVector_succ hA h hm hu, add_comm, ← hsum k]
    refine congrArg (_ + ·) (sum_congr rfl fun l _ => ?_)
    by_cases hl : (l : ℕ) = k
    · rw [if_pos hl, if_pos (by omega), hl]
    · rw [if_neg hl, if_neg (by omega)]

/-- The equation at the middle colour. -/
theorem middle_equation (hu0 : u ≠ 0) :
    (2 * colourValue A (0 : ℕ) - powerValue A 2 * colourValue A (0 : ℕ)) * (ν * ν) +
        (2 * colourValue A (0 : ℕ) - powerValue A 2 * colourValue A (1 : ℕ)) *
            (returnCoeff A m x y u) 0 =
      -(powerDiff A 2 ^ 2 * colourValue A (0 : ℕ)) := by
  have h1 := h.left.path_zero hA h.serre_left hm h.serre_right hu.colour
  rw [hu.middle, map_smul, map_smul, hu.middle, smul_smul, smul_smul,
    show colourProj A m x 0 (y (colourProj A m x 1 (y u))) = (returnCoeff A m x y u 0 : ℂ) •
        u from return_eq hA h hm hu 0, smul_smul,
    ← add_smul] at h1
  rw [← mul_assoc]
  exact smul_left_injective ℂ hu0 h1

/-- The equation at a further colour of the block. -/
theorem succ_equation {k : ℕ} (hk : blockVector A m x y u (k + 1) ≠ 0) :
    (2 * colourValue A (k + 1 : ℕ) - powerValue A 2 * colourValue A k) * (returnCoeff A m x y u) k +
        (2 * colourValue A (k + 1 : ℕ) - powerValue A 2 * colourValue A (k + 2 : ℕ)) *
            (returnCoeff A m x y u) (k + 1) =
      -(powerDiff A 2 ^ 2 * colourValue A (k + 1 : ℕ)) := by
  have hkm : k + 1 < m := lt_of_not_ge fun hkm => hk (blockVector_eq_zero hm hkm)
  have h1 := h.left.path_succ hA h.serre_left h.serre_right hkm (apply_blockVector hA hu h (k + 1))
  rw [return_eq hA h hm hu, map_smul, map_smul,
      show colourProj A m x (k + 1) (y (blockVector A m x y u k)) =
          blockVector A m x y u (k + 1) from rfl,
    show colourProj A m x (k + 1)
        (y (colourProj A m x (k + 2) (y (blockVector A m x y u (k + 1))))) =
            (returnCoeff A m x y u (k + 1) : ℂ) • blockVector A m x y u (k + 1) from
      return_eq hA h hm hu (k + 1), smul_smul, smul_smul, ← add_smul] at h1
  exact smul_left_injective ℂ hk h1

/-- Different colours of a block are orthonormal. -/
theorem inner_unitVector {k l : ℕ} (hk : blockVector A m x y u k ≠ 0) :
    ⟪unitVector A m x y u k, unitVector A m x y u l⟫_ℂ = if k = l then 1 else 0 := by
  split_ifs with hkl
  · subst hkl
    rw [unitVector, inner_self_eq_norm_sq_to_K, norm_smul, norm_inv, Complex.norm_real,
      norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hk)]
    simp
  · rcases eq_or_ne (blockVector A m x y u l) 0 with hl | hl
    · rw [unitVector, unitVector, hl, smul_zero, inner_zero_right]
    · exact h.left.inner_eq_zero hA (lt_of_not_ge fun hn => hk (blockVector_eq_zero hm hn))
        (lt_of_not_ge fun hn => hl (blockVector_eq_zero hm hn)) hkl
        (apply_left_unitVector hA h hu k) (apply_left_unitVector hA h hu l)

/-- An eigenvalue of the matrix of a block is the value of a colour. -/
theorem exists_colour_of_mulVec {L : ℕ} (hne : ∀ k < L, blockVector A m x y u k ≠ 0)
    (hL : ∀ k, L ≤ k → blockVector A m x y u k = 0)
    {z : Fin L → ℂ} (hz : z ≠ 0) {μ : ℂ}
        (hzμ : (blockMatrix L ν (returnCoeff A m x y u)).mulVec z = μ • z) :
    ∃ k < m, μ = colourValue A k := by
  refine h.right.exists_colour_of_eigen (v := ∑ k : Fin L, z k • unitVector A m x y u k) ?_ fun h0
      => hz ?_
  · rw [map_sum, smul_sum]
    simp only [map_smul, apply_unitVector hA h hm hu hL, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_smul, show μ * z l = (μ • z) l from rfl, ← hzμ]
    exact congrArg (· • unitVector A m x y u l) (sum_congr rfl fun k _ => mul_comm _ _)
  · funext l
    have h1 := congrArg (inner ℂ (unitVector A m x y u l)) h0
    rw [inner_sum, inner_zero_right, sum_eq_single l (fun k _ hkl => by
      rw [inner_smul_right, inner_unitVector hA h hm hu (hne l l.2), if_neg
        (fun he => hkl (Fin.ext he.symm)), mul_zero]) (by simp), inner_smul_right,
      inner_unitVector hA h hm hu (hne l l.2), if_pos rfl, mul_one] at h1
    exact h1

/-- **The length determines the matrix.** -/
theorem blockMatrix_eq {u' : V} {ν' : ℝ} (hu' : IsSeed A m x y u' ν') {L : ℕ} (hL0 : 0 < L)
    (hne : ∀ k < L, blockVector A m x y u k ≠ 0) (hL : ∀ k, L ≤ k → blockVector A m x y u k = 0)
    (hne' : ∀ k < L, blockVector A m x y u' k ≠ 0)
    (hL' : ∀ k, L ≤ k → blockVector A m x y u' k = 0) :
    blockMatrix L ν (returnCoeff A m x y u) = blockMatrix L ν' (returnCoeff A m x y u') := by
  set c' := returnCoeff A m x y u'
  have hc : ∀ d k, L ≤ k + d + 1 → returnCoeff A m x y u k = c' k := fun d => by
    induction d with
    | zero => exact fun k hk => by simp [c', returnCoeff, hL (k + 1) hk, hL' (k + 1) hk]
    | succ d ih =>
      intro k hk
      rcases le_or_gt L (k + 1) with hk1 | hk1
      · simp [c', returnCoeff, hL (k + 1) hk1, hL' (k + 1) hk1]
      have h1 := succ_equation hA h hm hu (hne _ hk1)
      rw [← succ_equation hA h hm hu' (hne' _ hk1), ih (k + 1) (by omega), add_left_inj] at h1
      exact_mod_cast mul_left_cancel₀
        (coeff_down_ne_zero hA (lt_of_not_ge fun hkm => hne _ hk1 (blockVector_eq_zero hm hkm))) h1
  have hcc : (returnCoeff A m x y u) = c' := funext fun k => hc L k (by omega)
  rw [hcc]
  have h1 := middle_equation hA h hm hu (hne 0 hL0)
  rw [← middle_equation hA h hm hu' (hne' 0 hL0), hcc, add_left_inj] at h1
  have h2 : ν * ν = ν' * ν' := by
    exact_mod_cast mul_left_cancel₀ (coeff_middle_ne_zero hA hm) h1
  rcases mul_self_eq_mul_self_iff.1 h2 with h3 | h3
  · rw [h3]
  exfalso
  have : NeZero L := ⟨hL0.ne'⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue
      (Matrix.toLin' (blockMatrix L ν (returnCoeff A m x y u)))
  obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
  have hzμ : (blockMatrix L ν (returnCoeff A m x y u)).mulVec z = μ • z := by
    simpa [Matrix.toLin'_apply] using hz.apply_eq_smul
  obtain ⟨i, hi, hμi⟩ := exists_colour_of_mulVec hA h hm hu hne hL hz.2 hzμ
  set w : Fin L → ℂ := fun l => (-1 : ℂ) ^ (l : ℕ) * z l
  have hsign : ∀ l k : Fin L, blockMatrix L ν' c' l k * (-1 : ℂ) ^ (k : ℕ) =
      -((-1 : ℂ) ^ (l : ℕ) * blockMatrix L ν (returnCoeff A m x y u) l k) := fun l k => by
    rw [show ν' = -ν by linarith, ← hcc]
    simp only [blockMatrix, Complex.ofReal_neg]
    by_cases ha : (l : ℕ) = k + 1
    · rw [if_pos ha, if_neg (by omega), if_neg (by omega), if_neg (by omega), ha,
        pow_succ]
      ring
    rw [if_neg ha]
    by_cases hb : (k : ℕ) = l + 1
    · rw [if_pos hb, if_neg (by omega), if_neg (by omega), hb, pow_succ]
      ring
    rw [if_neg hb]
    split_ifs with hd
    · rw [hd.1, hd.2]
      ring
    · ring
  have hneg : (blockMatrix L ν' c').mulVec w = -μ • w := funext fun l => by
    have hl := congrFun hzμ l
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, w] at hl ⊢
    rw [show -μ * ((-1 : ℂ) ^ (l : ℕ) * z l) = -((-1 : ℂ) ^ (l : ℕ) * (μ * z l)) by ring, ← hl,
      mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun k _ => by rw [← mul_assoc, hsign, ← mul_assoc, neg_mul]
  obtain ⟨j, hj, hμj⟩ := exists_colour_of_mulVec hA h hm hu' hne' hL' (fun h0 => hz.2 (funext
    fun l => by simpa [w] using congrFun h0 l)) hneg
  exact colourValue_ne_neg hA i j (by rw [← hμi, ← hμj, neg_neg])

end IsSeed

end IsTorusPair

end WRT.LarsenWang

end
