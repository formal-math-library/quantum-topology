import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Set.Lattice

/-!
# The cells of the real line with the integers as vertices

The real line is a cell complex with the integers as vertices and the open intervals between
consecutive integers as cells of dimension one.  Its skeleton of dimension zero is the set of
integers and the other skeleta are the whole line.
-/

namespace Real

/-- The cells of the real line with the integers as vertices: `(false, n)` is the vertex `n`
and `(true, n)` is the open interval from `n` to `n + 1`. -/
def lineCell : Bool × ℤ → Set ℝ
  | (false, n) => {(n : ℝ)}
  | (true, n) => Set.Ioo (n : ℝ) (n + 1)

/-- The dimension of a cell of the real line: `0` for a vertex and `1` for an interval. -/
def lineCellDim : Bool × ℤ → ℕ
  | (false, _) => 0
  | (true, _) => 1

/-- The cells of dimension zero of the line make up the set of integers. -/
theorem iUnion_lineCell_zero :
    (⋃ j, ⋃ (_ : lineCellDim j ≤ 0), lineCell j) = Set.range ((↑) : ℤ → ℝ) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
  constructor
  · rintro ⟨⟨b, n⟩, hd, hx⟩
    cases b
    · exact ⟨n, hx.symm⟩
    · exact absurd hd (by simp [lineCellDim])
  · rintro ⟨n, rfl⟩
    exact ⟨(false, n), le_refl 0, rfl⟩

/-- The cells of dimension at most `i + 1` of the line cover it. -/
theorem iUnion_lineCell_succ (i : ℕ) :
    (⋃ j, ⋃ (_ : lineCellDim j ≤ i + 1), lineCell j) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop]
  by_cases hx : x = ⌊x⌋
  · exact ⟨(false, ⌊x⌋), Nat.zero_le _, hx⟩
  · exact ⟨(true, ⌊x⌋), Nat.le_add_left 1 i,
      lt_of_le_of_ne (Int.floor_le x) (Ne.symm hx), Int.lt_floor_add_one x⟩

end Real
