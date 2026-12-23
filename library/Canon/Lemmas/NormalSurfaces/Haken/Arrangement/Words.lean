/-
Stacks of sheets that are each named for one of two summands.
-/
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Named stacks

The sheets of a stack are numbered from `0`, and a name says which of them belong to the first
summand.  The count of a gap `g` is the number of such sheets below it, and the height of the
sheet `k` is the sum of the counts of its two gaps: it is odd exactly on the sheets of the first
summand.  When two names of one stack have counts on different sides of a threshold `c` at the gap
`g`, a crossing curve runs between them.  It is traced on the two sheets next to the gap, at the
heights between `2 c` and `2 c + 1` below it and between `2 c + 1` and `2 c + 2` above it.

## Main definitions

* `NormalSurfaces.Haken.stackHeight`: the height of a sheet.
* `NormalSurfaces.Haken.Crosses`: a threshold at a gap between two names.
* `NormalSurfaces.Haken.stackDefect`: the number of crossings between two names.

## Main results

* `NormalSurfaces.Haken.crosses_iff_two_mul_lt`, `crosses_iff_two_mul_succ_lt`: the two traces.
* `NormalSurfaces.Haken.odd_stackHeight_iff`: the heights tell the summand.
* `NormalSurfaces.Haken.count_reverseStack`: counts in the reversed stack.
-/

namespace NormalSurfaces.Haken

/-- The height of the sheet `k`: the sum of the counts of its two gaps. -/
def stackHeight (u : ℕ → Bool) (k : ℕ) : ℕ :=
  Nat.count (fun i => u i = true) k + Nat.count (fun i => u i = true) (k + 1)

/-- The counts of two names at the gap `g` lie on different sides of the threshold `c`. -/
def Crosses (u v : ℕ → Bool) (g c : ℕ) : Prop :=
  ¬ (c < Nat.count (fun i => u i = true) g ↔ c < Nat.count (fun i => v i = true) g)

/-- The number of crossings between two names of a stack of `n` sheets. -/
def stackDefect (u v : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ g ∈ Finset.range (n + 1),
    Nat.dist (Nat.count (fun i => u i = true) g) (Nat.count (fun i => v i = true) g)

/-- The reversed stack of `n` sheets. -/
def reverseStack (u : ℕ → Bool) (n : ℕ) (i : ℕ) : Bool := u (n - 1 - i)

variable {u v : ℕ → Bool}

/-- A height is odd exactly on the sheets of the first summand. -/
theorem odd_stackHeight_iff (u : ℕ → Bool) (k : ℕ) : Odd (stackHeight u k) ↔ u k = true := by
  rw [stackHeight, Nat.count_succ]
  split <;> simp_all [Nat.odd_iff]
  all_goals omega

/-- The trace on the sheet below the gap. -/
theorem two_mul_lt_stackHeight_iff {k c : ℕ} :
    2 * c < stackHeight u k ↔ c < Nat.count (fun i => u i = true) (k + 1) := by
  rw [stackHeight, Nat.count_succ]
  split <;> omega

/-- The trace on the sheet above the gap. -/
theorem two_mul_succ_lt_stackHeight_iff {k c : ℕ} :
    2 * c + 1 < stackHeight u k ↔ c < Nat.count (fun i => u i = true) k := by
  rw [stackHeight, Nat.count_succ]
  split <;> omega

/-- A curve at the gap `k + 1` is traced on the sheet `k` between the heights `2 c`, `2 c + 1`. -/
theorem crosses_iff_two_mul_lt {k c : ℕ} :
    Crosses u v (k + 1) c ↔ ¬ (2 * c < stackHeight u k ↔ 2 * c < stackHeight v k) := by
  rw [Crosses, two_mul_lt_stackHeight_iff, two_mul_lt_stackHeight_iff]

/-- A curve at the gap `k` is traced on the sheet `k` between the heights `2 c + 1`, `2 c + 2`. -/
theorem crosses_iff_two_mul_succ_lt {k c : ℕ} :
    Crosses u v k c ↔ ¬ (2 * c + 1 < stackHeight u k ↔ 2 * c + 1 < stackHeight v k) := by
  rw [Crosses, two_mul_succ_lt_stackHeight_iff, two_mul_succ_lt_stackHeight_iff]

/-- Names with one count at a gap do not cross there. -/
theorem not_crosses_of_count_eq {g : ℕ}
    (h : Nat.count (fun i => u i = true) g = Nat.count (fun i => v i = true) g) (c : ℕ) :
    ¬ Crosses u v g c := by
  simp [Crosses, h]

/-- A count and that of the reversed stack at the opposite gap add up to the total. -/
theorem count_reverseStack {n g : ℕ} (hg : g ≤ n) :
    Nat.count (fun i => reverseStack u n i = true) g +
      Nat.count (fun i => u i = true) (n - g) = Nat.count (fun i => u i = true) n := by
  induction g with
  | zero => simp
  | succ g ih =>
    have hm : n - g = n - (g + 1) + 1 := by omega
    have hi : reverseStack u n g = u (n - (g + 1)) := by
      simp [reverseStack, Nat.sub_sub, Nat.add_comm]
    have := ih (by omega)
    rw [hm, Nat.count_succ] at this
    rw [Nat.count_succ, hi]
    omega

end NormalSurfaces.Haken
