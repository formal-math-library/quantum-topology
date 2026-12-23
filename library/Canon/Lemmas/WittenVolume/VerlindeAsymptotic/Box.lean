/-
Sums of the inverse squares of the coordinates over boxes of lattice points.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Inverse squares over boxes of lattice points

A point `n : I → ℕ` stands for the lattice point with coordinates `n i + 1`.

## Main results

* `WittenVolume.summable_invSqProd`: the products of the inverse squares are summable.
* `WittenVolume.sum_invSqProd_le_of_le`: the points with a coordinate at least `M` give `O(1/M)`.
* `WittenVolume.sum_sq_mul_invSqProd_le`: the second moment up to `M` is `O(M)`.
-/

open Finset

namespace WittenVolume

variable {I : Type*} [Fintype I]

/-- The product of the inverse squares of the coordinates `n i + 1`. -/
noncomputable def invSqProd (n : I → ℕ) : ℝ :=
  ∏ i, (((n i : ℝ) + 1) ^ 2)⁻¹

/-- The product of the inverse squares is positive. -/
theorem invSqProd_pos (n : I → ℕ) : 0 < invSqProd n :=
  prod_pos fun _ _ => by positivity

/-- The inverse squares from `M` on sum to at most `2 / M`. -/
theorem sum_range_tail_inv_sq_le {M : ℝ} (hM : 1 ≤ M) (T : ℕ) :
    ∑ t ∈ range T, (if M ≤ (t : ℝ) + 1 then (((t : ℝ) + 1) ^ 2)⁻¹ else 0) ≤ 2 / M := by
  have hM0 : 0 < M := by linarith
  have h : ∀ t : ℕ, (if M ≤ (t : ℝ) + 1 then (((t : ℝ) + 1) ^ 2)⁻¹ else 0) ≤
      2 / max M ((t : ℝ) + 1) - 2 / max M (((t + 1 : ℕ) : ℝ) + 1) := by
    intro t
    push_cast
    split_ifs with ht
    · rw [max_eq_right ht, max_eq_right (by linarith), div_sub_div _ _ (by positivity)
        (by positivity), inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]
    · exact sub_nonneg.2 (div_le_div_of_nonneg_left zero_le_two
        (lt_max_of_lt_left hM0) (max_le_max le_rfl (by linarith)))
  refine (sum_le_sum fun t _ => h t).trans ?_
  rw [sum_range_sub' fun t : ℕ => 2 / max M ((t : ℝ) + 1)]
  have : 0 ≤ 2 / max M ((T : ℝ) + 1) := by positivity
  simp only [Nat.cast_zero, zero_add, max_eq_left hM]
  linarith

/-- The inverse squares sum to at most `2`. -/
theorem sum_range_inv_sq_le (T : ℕ) : ∑ t ∈ range T, (((t : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
  simpa using sum_range_tail_inv_sq_le le_rfl T

/-- At most `M` natural numbers `t` have `t + 1 ≤ M`. -/
theorem sum_range_ite_le {M : ℝ} (hM : 0 ≤ M) (T : ℕ) :
    ∑ t ∈ range T, (if (t : ℝ) + 1 ≤ M then (1 : ℝ) else 0) ≤ M := by
  induction T with
  | zero => simpa using hM
  | succ T ih =>
    rw [sum_range_succ]
    split_ifs with h
    · have : ∑ t ∈ range T, (if (t : ℝ) + 1 ≤ M then (1 : ℝ) else 0) ≤ T := by
        refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun t _ => ?_).trans (by simp)
        split_ifs <;> norm_num
      linarith
    · linarith

/-- A sum of products over lattice points is at most the product of the bounds of the sums. -/
theorem sum_prod_le_prod {φ : I → ℕ → ℝ} (hφ : ∀ i t, 0 ≤ φ i t) {B : I → ℝ}
    (hB : ∀ i T, ∑ t ∈ range T, φ i t ≤ B i) (s : Finset (I → ℕ)) :
    ∑ n ∈ s, ∏ i, φ i (n i) ≤ ∏ i, B i := by
  classical
  obtain ⟨T, hT⟩ : ∃ T, ∀ n ∈ s, ∀ i, n i < T :=
    ⟨s.sup (fun n => univ.sup n) + 1, fun n hn i => Nat.lt_succ_of_le
      ((le_sup (f := n) (mem_univ i)).trans (le_sup (f := fun n => univ.sup n) hn))⟩
  calc ∑ n ∈ s, ∏ i, φ i (n i)
      ≤ ∑ n ∈ Fintype.piFinset fun _ : I => range T, ∏ i, φ i (n i) :=
        sum_le_sum_of_subset_of_nonneg (fun n hn => Fintype.mem_piFinset.2 fun i =>
          mem_range.2 (hT n hn i)) fun n _ _ => prod_nonneg fun i _ => hφ i (n i)
    _ = ∏ i, ∑ t ∈ range T, φ i t := (prod_univ_sum _ _).symm
    _ ≤ ∏ i, B i :=
        prod_le_prod (fun i _ => sum_nonneg fun t _ => hφ i t) fun i _ => hB i T

/-- The products of the inverse squares sum to at most `2 ^ r`. -/
theorem sum_invSqProd_le (s : Finset (I → ℕ)) :
    ∑ n ∈ s, invSqProd n ≤ 2 ^ Fintype.card I := by
  simpa [invSqProd] using sum_prod_le_prod (φ := fun _ t => (((t : ℝ) + 1) ^ 2)⁻¹)
    (fun _ _ => by positivity) (B := fun _ : I => 2) (fun _ T => sum_range_inv_sq_le T) s

/-- The products of the inverse squares are summable. -/
theorem summable_invSqProd : Summable (invSqProd : (I → ℕ) → ℝ) :=
  summable_of_sum_le (fun n => (invSqProd_pos n).le) sum_invSqProd_le

/-- The points whose coordinate at `l` is at least `M` give at most `2 ^ r / M`. -/
theorem sum_invSqProd_le_of_le (l : I) {M : ℝ} (hM : 1 ≤ M) (s : Finset (I → ℕ))
    (hs : ∀ n ∈ s, M ≤ (n l : ℝ) + 1) :
    ∑ n ∈ s, invSqProd n ≤ 2 ^ Fintype.card I / M := by
  classical
  let φ : I → ℕ → ℝ := fun i t =>
    if i = l → M ≤ (t : ℝ) + 1 then (((t : ℝ) + 1) ^ 2)⁻¹ else 0
  have hφ : ∀ i t, 0 ≤ φ i t := fun i t => by
    simp only [φ]
    split_ifs <;> positivity
  have hB : ∀ i T, ∑ t ∈ range T, φ i t ≤ if i = l then 2 / M else 2 := by
    intro i T
    by_cases h : i = l
    · simpa [φ, h] using sum_range_tail_inv_sq_le hM T
    · simpa [φ, h] using sum_range_inv_sq_le T
  have heq : ∀ n ∈ s, invSqProd n = ∏ i, φ i (n i) := fun n hn => prod_congr rfl fun i _ => by
    simp only [φ]
    rw [if_pos fun h => h ▸ hs n hn]
  refine (sum_congr rfl heq).trans_le ((sum_prod_le_prod hφ hB s).trans_eq ?_)
  rw [← prod_erase_mul _ _ (mem_univ l), if_pos rfl,
    prod_congr rfl (g := fun _ => (2 : ℝ)) fun i hi => if_neg (ne_of_mem_erase hi),
    prod_const, ← mul_div_assoc, ← pow_succ, card_erase_of_mem (mem_univ l), card_univ,
    Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨l⟩)]

/-- Up to `M` the second moment of a coordinate is at most `2 ^ r * M`. -/
theorem sum_sq_mul_invSqProd_le (l : I) {M : ℝ} (hM : 0 ≤ M) (s : Finset (I → ℕ))
    (hs : ∀ n ∈ s, (n l : ℝ) + 1 ≤ M) :
    ∑ n ∈ s, ((n l : ℝ) + 1) ^ 2 * invSqProd n ≤ 2 ^ Fintype.card I * M := by
  classical
  let φ : I → ℕ → ℝ := fun i t =>
    if i = l then (if (t : ℝ) + 1 ≤ M then 1 else 0) else (((t : ℝ) + 1) ^ 2)⁻¹
  have hφ : ∀ i t, 0 ≤ φ i t := fun i t => by
    simp only [φ]
    split_ifs <;> positivity
  have hB : ∀ i T, ∑ t ∈ range T, φ i t ≤ if i = l then M else 2 := by
    intro i T
    by_cases h : i = l
    · simpa [φ, h] using sum_range_ite_le hM T
    · simpa [φ, h] using sum_range_inv_sq_le T
  have heq : ∀ n ∈ s, ((n l : ℝ) + 1) ^ 2 * invSqProd n = ∏ i, φ i (n i) := fun n hn => by
    rw [invSqProd, ← prod_erase_mul _ _ (mem_univ l), ← prod_erase_mul univ
      (fun i => φ i (n i)) (mem_univ l), prod_congr rfl
      (g := fun i => φ i (n i)) fun i hi => by simp [φ, ne_of_mem_erase hi]]
    simp only [φ, if_pos rfl, if_pos (hs n hn)]
    field_simp
  refine (sum_congr rfl heq).trans_le ((sum_prod_le_prod hφ hB s).trans ?_)
  rw [← prod_erase_mul _ _ (mem_univ l), if_pos rfl,
    prod_congr rfl (g := fun _ => (2 : ℝ)) fun i hi => if_neg (ne_of_mem_erase hi), prod_const]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two
    (card_erase_le.trans_eq card_univ)) hM

end WittenVolume
