/-
The interval `[-1, 1]` is a finite CW complex.
-/
import Canon.Lemmas.Topology.CWComplex.Interval

/-!
# The interval `[-1, 1]` is a finite CW complex

The CW structure `Topology.CWComplex.iccNegOneOne` on the interval `[-1, 1]` has three cells, the
two endpoints and the open interval, so it is finite in Mathlib's sense.

* `Topology.CWComplex.finite_iccNegOneOne`: the interval is a finite CW complex.
* `Topology.CWComplex.mem_openCell_Icc`: the points of the cells of the interval.
-/

namespace Topology.CWComplex

open Set RelCWComplex

attribute [local instance] iccNegOneOne

/-- The interval `[-1, 1]`, with its two endpoints and one open cell, is a finite CW complex. -/
theorem finite_iccNegOneOne : RelCWComplex.Finite (Icc (-1 : ℝ) 1) where
  eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact isEmpty_cell_Icc k⟩
  finite_cell n :=
    match n with
    | 0 => (inferInstance : _root_.Finite Bool)
    | 1 => (inferInstance : _root_.Finite Unit)
    | _ + 2 => (inferInstance : _root_.Finite PEmpty.{1})

/-- A point of a cell of the interval is an endpoint, when the cell has dimension `0`, and lies
in the open interval otherwise. -/
theorem mem_openCell_Icc {n : ℕ} {i : cell (Icc (-1 : ℝ) 1) n} {x : ℝ}
    (hx : x ∈ openCell (C := Icc (-1 : ℝ) 1) n i) :
    (n = 0 ∧ (x = -1 ∨ x = 1)) ∨ (n = 1 ∧ x ∈ Ioo (-1 : ℝ) 1) := by
  rcases n with _ | _ | n
  · rw [openCell_Icc_zero, mem_singleton_iff] at hx
    have hi : ∀ b : Bool, intervalVertex b = -1 ∨ intervalVertex b = 1 := fun b => by
      cases b <;> simp [intervalVertex]
    exact Or.inl ⟨rfl, hx ▸ hi i⟩
  · rw [openCell_Icc_one] at hx
    exact Or.inr ⟨rfl, hx⟩
  · exact ((isEmpty_cell_Icc n).false i).elim

end Topology.CWComplex
