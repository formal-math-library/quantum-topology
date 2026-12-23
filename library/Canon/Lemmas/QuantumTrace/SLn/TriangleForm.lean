/-
The Fock–Goncharov form of the n-triangulated triangle on the exponents of transport paths.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# The form of the triangle on transport paths

Subdivide a triangle with vertices `v₁` (top), `v₂` (bottom right), `v₃` (bottom left) into `n²`
small triangles.  A small vertex with barycentric coordinates `(i, j, k)`, `i + j + k = n`, is
written `(M, j)` with `M = i + j = n - k`: the line `M` is the segment of the points of constant
`k`, parallel to the side `v₁ v₂`, and `j` runs along it from the left side to the bottom side.
Arrows are parallel to the counterclockwise oriented sides, with weight `2` inside and `1` on the
sides; `SLnTriangle.form` is the skew form of this weighted quiver.

A transport path from the left or bottom side to the right side crosses each line `M` once and
is recorded by the numbers `S M` of the points of the line on its left: `S 0 ≤ 1`,
`S (M + 1) - S M ∈ {0, 1}` and `1 ≤ S n ≤ n`.  Its exponent is `SLnTriangle.pathVec`.  The main
result `SLnTriangle.form_pathVec` says that the form of two such exponents is `n²` times a sum
over the strips of the triangle of local crossing numbers, plus `n` times the difference of the
sides from which the paths start.  This is what makes the transport matrix of the triangle a
product of bidiagonal quantum matrices, one for each strip.
-/

namespace SLnTriangle

open Finset

/-- The weight of the arrows of the line `m + 1`, parallel to the right side. -/
def lineWeight (n m : ℕ) : ℤ := if m + 1 = n then 1 else 2

/-- The weight of the arrow from `(m, j)` to `(m + 1, j + 1)`, parallel to the bottom side. -/
def bottomWeight (m j : ℕ) : ℤ := if j = m then 1 else 2

/-- The weight of the arrow from `(m + 1, j)` to `(m, j)`, parallel to the left side. -/
def leftWeight (j : ℕ) : ℤ := if j = 0 then 1 else 2

/-- The arrows along the line `m + 1` and between the lines `m` and `m + 1`, in the skew form
of the triangle. -/
def strip (n : ℕ) (f g : ℕ → ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ j ∈ range (m + 1),
    (lineWeight n m * (f (m + 1) (j + 1) * g (m + 1) j - g (m + 1) (j + 1) * f (m + 1) j) +
      bottomWeight m j * (f m j * g (m + 1) (j + 1) - g m j * f (m + 1) (j + 1)) +
      leftWeight j * (f (m + 1) j * g m j - g (m + 1) j * f m j))

/-- The skew form of the weighted quiver of the `n`-triangulated triangle, on functions of the
small vertices `(M, j)`, the three corners included. -/
def form (n : ℕ) (f g : ℕ → ℕ → ℤ) : ℤ :=
  ∑ m ∈ range n, strip n f g m

/-- The form of the triangle is skew-symmetric. -/
theorem form_swap (n : ℕ) (f g : ℕ → ℕ → ℤ) : form n g f = -form n f g := by
  simp only [form, strip, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun j _ => ?_
  ring

/-- The form of the triangle is linear in its first argument. -/
theorem form_smul_add_left (n : ℕ) (c : ℤ) (f f' g : ℕ → ℕ → ℤ) :
    form n (fun M j => c * f M j + f' M j) g = c * form n f g + form n f' g := by
  simp only [form, strip, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun j _ => ?_
  ring

/-- The form of the triangle is linear in its second argument. -/
theorem form_smul_add_right (n : ℕ) (c : ℤ) (f g g' : ℕ → ℕ → ℤ) :
    form n f (fun M j => c * g M j + g' M j) = c * form n f g + form n f g' := by
  rw [form_swap, form_smul_add_left, form_swap n f g, form_swap n f g']
  ring

/-- A bottom-weighted sum over a strip. -/
theorem sum_bottomWeight_mul (m : ℕ) (a : ℕ → ℤ) :
    ∑ j ∈ range (m + 1), bottomWeight m j * a j = 2 * (∑ j ∈ range (m + 1), a j) - a m := by
  rw [sum_range_succ, sum_range_succ]
  have h : ∑ j ∈ range m, bottomWeight m j * a j = ∑ j ∈ range m, 2 * a j :=
    sum_congr rfl fun j hj => by rw [bottomWeight, if_neg (mem_range.1 hj).ne]
  rw [h, ← mul_sum, bottomWeight, if_pos rfl]
  ring

/-- A left-weighted sum over a strip. -/
theorem sum_leftWeight_mul (m : ℕ) (a : ℕ → ℤ) :
    ∑ j ∈ range (m + 1), leftWeight j * a j = 2 * (∑ j ∈ range (m + 1), a j) - a 0 := by
  rw [sum_range_succ', sum_range_succ']
  have h : ∑ j ∈ range m, leftWeight (j + 1) * a (j + 1) = ∑ j ∈ range m, 2 * a (j + 1) :=
    sum_congr rfl fun j _ => by rw [leftWeight, if_neg (Nat.succ_ne_zero j)]
  rw [h, ← mul_sum, leftWeight, if_pos rfl]
  ring

/-- The three sums of one strip, for an arbitrary summand. -/
theorem strip_sum (n m : ℕ) (a b c : ℕ → ℤ) :
    ∑ j ∈ range (m + 1),
        (lineWeight n m * a j + bottomWeight m j * b j + leftWeight j * c j) =
      lineWeight n m * (∑ j ∈ range (m + 1), a j) +
        (2 * (∑ j ∈ range (m + 1), b j) - b m) +
        (2 * (∑ j ∈ range (m + 1), c j) - c 0) := by
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_bottomWeight_mul, sum_leftWeight_mul]

/-- A sum over all strips telescopes when the terms of the inner strips are differences and the
last strip is closed by `z`. -/
theorem sum_telescope {n : ℕ} (hn : 0 < n) (E T : ℕ → ℤ) (z : ℤ)
    (hT : ∀ m, m + 1 < n → T m = E m - E (m + 1)) (hlast : ∀ m, m + 1 = n → T m = E m - z) :
    ∑ m ∈ range n, T m = E 0 - z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [Nat.zero_add, sum_range_succ, hlast k (by omega),
    sum_congr rfl fun m hm => hT m (by rw [mem_range] at hm; omega), sum_range_sub']
  ring

/-- The form against an affine function only sees the corners: constants. -/
theorem form_const_right {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ → ℤ) :
    form n f (fun _ _ => 1) = 0 := by
  rw [form, sum_telescope hn (fun m => f m 0 - f m m) _ 0]
  · simp
  · intro m hm
    rw [strip, strip_sum, lineWeight, if_neg hm.ne]
    simp only [mul_one, one_mul]
    have h1 := sum_range_sub (fun j => f (m + 1) j) (m + 1)
    simp only [sum_sub_distrib] at h1 ⊢
    linear_combination 0 * h1
  · intro m hm
    rw [strip, strip_sum, lineWeight, if_pos hm]
    simp only [mul_one, one_mul]
    have h1 := sum_range_sub (fun j => f (m + 1) j) (m + 1)
    simp only [sum_sub_distrib] at h1 ⊢
    linear_combination (-1 : ℤ) * h1

/-- The form against an affine function only sees the corners: the distance from `v₃`. -/
theorem form_line_right {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ → ℤ) :
    form n f (fun M _ => (M : ℤ)) = f n n - f n 0 := by
  rw [form, sum_telescope hn (fun m => ((m : ℤ) + 1) * (f m 0 - f m m)) _ (f n 0 - f n n)]
  · simp
  · intro m hm
    rw [strip, strip_sum, lineWeight, if_neg hm.ne]
    have h1 := sum_range_sub (fun j => f (m + 1) j) (m + 1)
    simp only [sum_sub_distrib, ← sum_mul, ← mul_sum] at h1 ⊢
    push_cast
    linear_combination (2 : ℤ) * h1
  · intro m hm
    rw [strip, strip_sum, lineWeight, if_pos hm, ← hm]
    have h1 := sum_range_sub (fun j => f (m + 1) j) (m + 1)
    simp only [sum_sub_distrib, ← sum_mul, ← mul_sum] at h1 ⊢
    push_cast
    linear_combination (1 - (m : ℤ)) * h1

/-- The form against an affine function only sees the corners: the position on a line. -/
theorem form_pos_right {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ → ℤ) :
    form n f (fun _ j => (j : ℤ)) = f 0 0 - f n 0 := by
  rw [form, sum_telescope hn
    (fun m => 2 * (∑ j ∈ range (m + 1), f m j) - ((m : ℤ) + 1) * f m m) _ (f n 0)]
  · simp
    ring
  · intro m hm
    rw [strip, strip_sum, lineWeight, if_neg hm.ne]
    have h1 := sum_range_succ' (fun j => f (m + 1) j) (m + 1)
    have h2 := sum_range_sub (fun j : ℕ => (j : ℤ) * f (m + 1) j) (m + 1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_mul, mul_add, one_mul, mul_one,
      sum_add_distrib, sum_sub_distrib, mul_comm (f _ _) (Nat.cast (R := ℤ) _)] at h1 h2 ⊢
    have h3 := sum_range_sub (fun j => f (m + 1) j) (m + 1)
    rw [sum_sub_distrib] at h3
    linear_combination (2 : ℤ) * h1 + (2 : ℤ) * h3
  · intro m hm
    rw [strip, strip_sum, lineWeight, if_pos hm, ← hm]
    have h1 := sum_range_succ' (fun j => f (m + 1) j) (m + 1)
    have h2 := sum_range_sub (fun j : ℕ => (j : ℤ) * f (m + 1) j) (m + 1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_mul, mul_add, one_mul, mul_one,
      sum_add_distrib, sum_sub_distrib, mul_comm (f _ _) (Nat.cast (R := ℤ) _)] at h1 h2 ⊢
    have h3 := sum_range_sub (fun j => f (m + 1) j) (m + 1)
    rw [sum_sub_distrib] at h3
    linear_combination (-1 : ℤ) * h2 + (1 : ℤ) * h3

/-- The indicator of the first `S M` points of each line. -/
def prefixVec (S : ℕ → ℕ) (M j : ℕ) : ℤ := if j < S M then 1 else 0

/-- The exponent of the transport path with prefix counts `S` in the `n`-triangulated triangle:
`n` on the small vertices to the left of the path, minus `i`, minus `k` for a path from the
bottom side. -/
def pathVec (n : ℕ) (S : ℕ → ℕ) (M j : ℕ) : ℤ :=
  n * prefixVec S M j - ((M : ℤ) - j) - S 0 * ((n : ℤ) - M)

/-- The prefix counts of a transport path. -/
def IsPath (n : ℕ) (S : ℕ → ℕ) : Prop :=
  S 0 ≤ 1 ∧ (∀ M, M < n → S (M + 1) = S M ∨ S (M + 1) = S M + 1) ∧ 1 ≤ S n ∧ S n ≤ n

/-- The crossing number of two paths in the strip between the lines `m` and `m + 1`: their
chips `t = S m + S (m + 1) - 1` count when both are real, and adjacent chips give `±1`. -/
def crossing (S T : ℕ → ℕ) (m : ℕ) : ℤ :=
  if 1 ≤ S (m + 1) ∧ S (m + 1) ≤ m + 1 ∧ 1 ≤ T (m + 1) ∧ T (m + 1) ≤ m + 1 then
    (if T m + T (m + 1) = S m + S (m + 1) + 1 then 1 else 0) -
      (if S m + S (m + 1) = T m + T (m + 1) + 1 then 1 else 0)
  else 0

/-- The count of the numbers below `N` and below `a`. -/
theorem sum_range_indicator (N a : ℕ) :
    ∑ j ∈ range N, (if j < a then (1 : ℤ) else 0) = (min N a : ℕ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    split_ifs <;> omega

/-- The contribution of one line to the form of two prefix indicators. -/
def lineSign (S T : ℕ) : ℤ :=
  if 1 ≤ S ∧ 1 ≤ T then (if T < S then 1 else if S < T then -1 else 0) else 0

/-- Along a line the form of two prefix vectors is the sign comparing their crossings of that
line. -/
theorem prefix_line (m : ℕ) (S T : ℕ → ℕ) (hS : S (m + 1) ≤ m + 2) (hT : T (m + 1) ≤ m + 2) :
    ∑ j ∈ range (m + 1), (prefixVec S (m + 1) (j + 1) * prefixVec T (m + 1) j -
        prefixVec T (m + 1) (j + 1) * prefixVec S (m + 1) j) =
      lineSign (S (m + 1)) (T (m + 1)) := by
  have h : ∀ A B : ℕ, ∀ j : ℕ,
      (if j + 1 < A then (1 : ℤ) else 0) * (if j < B then 1 else 0) =
        if j < min (A - 1) B then 1 else 0 := by
    intro A B j
    split_ifs <;> omega
  simp only [prefixVec, h, sum_sub_distrib, sum_range_indicator, lineSign]
  split_ifs <;> omega

/-- The arrows from the line `m` to the line `m + 1` and back, on two prefix indicators. -/
theorem prefix_cross (m A B : ℕ) (hA : A ≤ m + 1) :
    2 * ((min (m + 1) (min A (B - 1)) : ℕ) : ℤ) - (if m < min A (B - 1) then 1 else 0) -
        2 * ((min (m + 1) (min A B) : ℕ) : ℤ) + (if 0 < min A B then 1 else 0) =
      if A < B then (if 1 ≤ A ∧ A ≤ m then 1 else 0) else if 1 ≤ B then -1 else 0 := by
  split_ifs <;> omega

/-- The sign comparing two crossings is skew-symmetric. -/
theorem lineSign_swap (S T : ℕ) : lineSign S T = -lineSign T S := by
  unfold lineSign
  split_ifs <;> omega

/-- The strip identity on prefix counts: neither path steps. -/
theorem strip_case_none (m A B : ℕ) (hA : A ≤ m + 1) (hB : B ≤ m + 1) :
    (if A < B then (if 1 ≤ A ∧ A ≤ m then (1 : ℤ) else 0) else if 1 ≤ B then -1 else 0) -
      (if B < A then (if 1 ≤ B ∧ B ≤ m then (1 : ℤ) else 0) else if 1 ≤ A then -1 else 0) =
      (if 1 ≤ A ∧ A ≤ m + 1 ∧ 1 ≤ B ∧ B ≤ m + 1 then 0 else 0) -
        lineSign A B - lineSign A B := by
  unfold lineSign
  rcases lt_trichotomy A B with h | rfl | h <;> split_ifs <;> omega

/-- The strip identity on prefix counts: the second path steps. -/
theorem strip_case_right (m A B : ℕ) (hA : A ≤ m + 1) (hB : B ≤ m + 1) :
    (if A < (B + 1) then (if 1 ≤ A ∧ A ≤ m
          then (1 : ℤ) else 0) else if 1 ≤ (B + 1) then -1 else 0) -
      (if B < A then (if 1 ≤ B ∧ B ≤ m then (1 : ℤ) else 0) else if 1 ≤ A then -1 else 0) =
      (if 1 ≤ A ∧ A ≤ m + 1 ∧ 1 ≤ (B + 1) ∧ (B + 1) ≤ m + 1 then
          (if A = B then 1 else 0) - (if A = B + 1 then 1 else 0) else 0) -
        lineSign A B - lineSign A (B + 1) := by
  unfold lineSign
  rcases lt_trichotomy A B with h | rfl | h <;> split_ifs <;> omega

/-- The strip identity on prefix counts: the first path steps. -/
theorem strip_case_left (m A B : ℕ) (hA : A ≤ m + 1) (hB : B ≤ m + 1) :
    (if A < B then (if 1 ≤ A ∧ A ≤ m then (1 : ℤ) else 0) else if 1 ≤ B then -1 else 0) -
      (if B < (A + 1) then (if 1 ≤ B ∧ B ≤ m
          then (1 : ℤ) else 0) else if 1 ≤ (A + 1) then -1 else 0) =
      (if 1 ≤ (A + 1) ∧ (A + 1) ≤ m + 1 ∧ 1 ≤ B ∧ B ≤ m + 1 then
          (if B = A + 1 then 1 else 0) - (if B = A then 1 else 0) else 0) -
        lineSign A B - lineSign (A + 1) B := by
  have h := strip_case_right m B A hB hA
  rw [lineSign_swap A B, lineSign_swap (A + 1) B]
  split_ifs at h ⊢ <;> omega

/-- The strip identity on prefix counts: both paths step. -/
theorem strip_case_both (m A B : ℕ) (hA : A ≤ m + 1) (hB : B ≤ m + 1) :
    (if A < (B + 1) then (if 1 ≤ A ∧ A ≤ m
          then (1 : ℤ) else 0) else if 1 ≤ (B + 1) then -1 else 0) -
      (if B < (A + 1) then (if 1 ≤ B ∧ B ≤ m
          then (1 : ℤ) else 0) else if 1 ≤ (A + 1) then -1 else 0) =
      (if 1 ≤ (A + 1) ∧ (A + 1) ≤ m + 1 ∧ 1 ≤ (B + 1) ∧ (B + 1) ≤ m + 1 then 0 else 0) -
        lineSign A B - lineSign (A + 1) (B + 1) := by
  unfold lineSign
  rcases lt_trichotomy A B with h | rfl | h <;> split_ifs <;> omega

/-- The arrows between two lines, less the halves of the lines, give the crossing number: the
case analysis on the prefix counts `A`, `A'` and `B`, `B'` of the two paths. -/
theorem strip_cases (m A B A' B' : ℕ) (hA : A ≤ m + 1) (hB : B ≤ m + 1)
    (hA' : A' = A ∨ A' = A + 1) (hB' : B' = B ∨ B' = B + 1) (S T : ℕ → ℕ)
    (h1 : S m = A) (h2 : T m = B) (h3 : S (m + 1) = A') (h4 : T (m + 1) = B') :
    (if A < B' then (if 1 ≤ A ∧ A ≤ m then (1 : ℤ) else 0) else if 1 ≤ B' then -1 else 0) -
      (if B < A' then (if 1 ≤ B ∧ B ≤ m then (1 : ℤ) else 0) else if 1 ≤ A' then -1 else 0) =
      crossing S T m - lineSign A B - lineSign A' B' := by
  subst h1 h2 h3 h4
  unfold crossing
  rcases hA' with hA' | hA' <;> rcases hB' with hB' | hB' <;> rw [hA', hB']
  · rw [strip_case_none m _ _ hA hB]
    split_ifs <;> omega
  · rw [strip_case_right m _ _ hA hB]
    split_ifs <;> omega
  · rw [strip_case_left m _ _ hA hB]
    split_ifs <;> omega
  · rw [strip_case_both m _ _ hA hB]
    split_ifs <;> omega

/-- The strip identity: the arrows of a strip, with half of those of each of its two inner
lines, give the crossing number. -/
theorem prefix_strip (n m : ℕ) (S T : ℕ → ℕ) (hS : S m ≤ m + 1) (hT : T m ≤ m + 1)
    (hS' : S (m + 1) = S m ∨ S (m + 1) = S m + 1) (hT' : T (m + 1) = T m ∨ T (m + 1) = T m + 1) :
    ∑ j ∈ range (m + 1),
        (lineWeight n m * (prefixVec S (m + 1) (j + 1) * prefixVec T (m + 1) j -
            prefixVec T (m + 1) (j + 1) * prefixVec S (m + 1) j) +
          bottomWeight m j * (prefixVec S m j * prefixVec T (m + 1) (j + 1) -
            prefixVec T m j * prefixVec S (m + 1) (j + 1)) +
          leftWeight j * (prefixVec S (m + 1) j * prefixVec T m j -
            prefixVec T (m + 1) j * prefixVec S m j)) =
      crossing S T m - lineSign (S m) (T m) +
        (lineWeight n m - 1) * lineSign (S (m + 1)) (T (m + 1)) := by
  rw [strip_sum, prefix_line m S T (by omega) (by omega)]
  have h : ∀ A B : ℕ, ∀ j : ℕ,
      (if j < A then (1 : ℤ) else 0) * (if j + 1 < B then 1 else 0) =
        if j < min A (B - 1) then 1 else 0 := by
    intro A B j
    split_ifs <;> omega
  have h' : ∀ A B : ℕ, ∀ j : ℕ,
      (if j < A then (1 : ℤ) else 0) * (if j < B then 1 else 0) =
        if j < min A B then 1 else 0 := by
    intro A B j
    split_ifs <;> omega
  suffices key :
      (2 * ∑ j ∈ range (m + 1), (prefixVec S m j * prefixVec T (m + 1) (j + 1) -
              prefixVec T m j * prefixVec S (m + 1) (j + 1)) -
            (prefixVec S m m * prefixVec T (m + 1) (m + 1) -
              prefixVec T m m * prefixVec S (m + 1) (m + 1))) +
          (2 * ∑ j ∈ range (m + 1), (prefixVec S (m + 1) j * prefixVec T m j -
              prefixVec T (m + 1) j * prefixVec S m j) -
            (prefixVec S (m + 1) 0 * prefixVec T m 0 - prefixVec T (m + 1) 0 * prefixVec S m 0)) =
        crossing S T m - lineSign (S m) (T m) - lineSign (S (m + 1)) (T (m + 1)) by
    linear_combination key
  simp only [prefixVec, h, h', sum_sub_distrib, sum_range_indicator]
  have e1 := prefix_cross m (S m) (T (m + 1)) hS
  have e2 := prefix_cross m (T m) (S (m + 1)) hT
  simp only [min_comm (S (m + 1)) (T m), min_comm (T (m + 1)) (S m)]
  trans (if S m < T (m + 1) then (if 1 ≤ S m ∧ S m ≤ m then (1 : ℤ) else 0)
      else if 1 ≤ T (m + 1) then -1 else 0) -
    (if T m < S (m + 1) then (if 1 ≤ T m ∧ T m ≤ m then (1 : ℤ) else 0)
      else if 1 ≤ S (m + 1) then -1 else 0)
  · linear_combination e1 - e2
  · exact strip_cases m (S m) (T m) (S (m + 1)) (T (m + 1)) hS hT hS' hT' S T rfl rfl rfl rfl

/-- Prefix counts stay within their lines. -/
theorem IsPath.le {n : ℕ} {S : ℕ → ℕ} (h : IsPath n S) : ∀ M, M ≤ n → S M ≤ M + 1
  | 0, _ => h.1
  | M + 1, hM => by
    have := IsPath.le h M (Nat.le_of_succ_le hM)
    rcases h.2.1 M hM with h' | h' <;> omega

/-- The form of the indicators of two paths is the sum of their crossing numbers. -/
theorem form_prefixVec {n : ℕ} (hn : 0 < n) {S T : ℕ → ℕ} (hS : IsPath n S) (hT : IsPath n T) :
    form n (prefixVec S) (prefixVec T) = ∑ m ∈ range n, crossing S T m := by
  have hkey : ∑ m ∈ range n,
      (strip n (prefixVec S) (prefixVec T) m - crossing S T m) = 0 := by
    rw [sum_telescope hn (fun m => -lineSign (S m) (T m)) _ 0]
    · have := hS.1
      have := hT.1
      simp [lineSign]
      omega
    · intro m hm
      rw [strip, prefix_strip n m S T (hS.le m (by omega)) (hT.le m (by omega))
        (hS.2.1 m (by omega)) (hT.2.1 m (by omega)), lineWeight, if_neg hm.ne]
      ring
    · intro m hm
      rw [strip, prefix_strip n m S T (hS.le m (by omega)) (hT.le m (by omega))
        (hS.2.1 m (by omega)) (hT.2.1 m (by omega)), lineWeight, if_pos hm]
      ring
  rw [sum_sub_distrib, sub_eq_zero] at hkey
  exact hkey

/-- **The form of two transport paths.** -/
theorem form_pathVec {n : ℕ} (hn : 0 < n) {S T : ℕ → ℕ} (hS : IsPath n S) (hT : IsPath n T) :
    form n (pathVec n S) (pathVec n T) =
      (n : ℤ) ^ 2 * (∑ m ∈ range n, crossing S T m) + n * ((S 0 : ℤ) - T 0) := by
  have hdec : ∀ U : ℕ → ℕ, pathVec n U = fun M j =>
      (n : ℤ) * prefixVec U M j +
        (((U 0 : ℤ) - 1) * (M : ℤ) + ((j : ℤ) + (-((U 0 : ℤ) * n)) * 1)) := by
    intro U
    funext M j
    unfold pathVec
    ring
  have haff : ∀ (f : ℕ → ℕ → ℤ) (U : ℕ → ℕ),
      form n f (fun M j => ((U 0 : ℤ) - 1) * (M : ℤ) + ((j : ℤ) + (-((U 0 : ℤ) * n)) * 1)) =
        ((U 0 : ℤ) - 1) * (f n n - f n 0) + (f 0 0 - f n 0) := by
    intro f U
    rw [form_smul_add_right n ((U 0 : ℤ) - 1) f (fun M _ => (M : ℤ)), form_line_right hn]
    have h1 := form_smul_add_right n (-((U 0 : ℤ) * n)) f (fun _ _ => 1) (fun _ j => (j : ℤ))
    simp only [mul_one, add_comm (-((U 0 : ℤ) * n))] at h1 ⊢
    rw [h1, form_const_right hn, form_pos_right hn]
    ring
  have h1 : ∀ U : ℕ → ℕ, IsPath n U → prefixVec U n n = 0 ∧ prefixVec U n 0 = 1 ∧
      prefixVec U 0 0 = (U 0 : ℤ) := by
    rintro U ⟨hU0, -, hU1, hU2⟩
    refine ⟨if_neg (by omega), if_pos (by omega), ?_⟩
    unfold prefixVec
    split_ifs <;> omega
  have h2 : ∀ U : ℕ → ℕ, IsPath n U →
      pathVec n U n n = 0 ∧ pathVec n U n 0 = 0 ∧ pathVec n U 0 0 = 0 := by
    intro U hU
    obtain ⟨ha, hb, hc⟩ := h1 U hU
    simp only [pathVec, ha, hb, hc]
    refine ⟨by ring, by push_cast; ring, by push_cast; ring⟩
  obtain ⟨a, b, c⟩ := h1 S hS
  obtain ⟨a', b', c'⟩ := h2 T hT
  rw [hdec S, form_smul_add_left, form_swap n (pathVec n T) (fun M j => _ + _),
    haff (pathVec n T) S, a', b', c',
    hdec T, form_smul_add_right, form_prefixVec hn hS hT, haff (prefixVec S) T, a, b, c]
  ring

end SLnTriangle
