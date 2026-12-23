/-
A chart of the real line that is a different translation on each of two intervals.
-/
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Basic

/-!
# A chart of the line with two pieces

* `Real.twoPieceChart`: the homeomorphism from `(0, 1) ∪ (2, 3)` onto `(0, 1) ∪ (3, 4)` that is
  the identity on `(0, 1)` and the translation by `1` on `(2, 3)`.

It is a translation near each point of its domain, but not one translation on the whole domain.
-/

open Set

namespace Real

/-- The homeomorphism from `(0, 1) ∪ (2, 3)` onto `(0, 1) ∪ (3, 4)` that is the identity on
`(0, 1)` and the translation by `1` on `(2, 3)`. -/
noncomputable def twoPieceChart : OpenPartialHomeomorph ℝ ℝ where
  toFun x := if x < 2 then x else 1 + x
  invFun y := if y < 2 then y else -1 + y
  source := Ioo 0 1 ∪ Ioo 2 3
  target := Ioo 0 1 ∪ Ioo 3 4
  map_source' x hx := by
    rcases hx with hx | hx
    · rw [if_pos (by linarith [hx.2])]
      exact Or.inl hx
    · rw [if_neg (by linarith [hx.1])]
      exact Or.inr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  map_target' y hy := by
    rcases hy with hy | hy
    · rw [if_pos (by linarith [hy.2])]
      exact Or.inl hy
    · rw [if_neg (by linarith [hy.1])]
      exact Or.inr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  left_inv' x hx := by
    rcases hx with hx | hx
    · have h : x < 2 := by linarith [hx.2]
      rw [if_pos h, if_pos h]
    · have h : ¬ x < 2 := by linarith [hx.1]
      have h' : ¬ 1 + x < 2 := by linarith [hx.1]
      rw [if_neg h, if_neg h']
      ring
  right_inv' y hy := by
    rcases hy with hy | hy
    · have h : y < 2 := by linarith [hy.2]
      rw [if_pos h, if_pos h]
    · have h : ¬ y < 2 := by linarith [hy.1]
      have h' : ¬ -1 + y < 2 := by linarith [hy.1]
      rw [if_neg h, if_neg h']
      ring
  open_source := isOpen_Ioo.union isOpen_Ioo
  open_target := isOpen_Ioo.union isOpen_Ioo
  continuousOn_toFun :=
    (continuousOn_id.congr fun x hx => if_pos (by linarith [hx.2])).union_of_isOpen
      ((continuousOn_const.add continuousOn_id).congr fun x hx => if_neg (by linarith [hx.1]))
      isOpen_Ioo isOpen_Ioo
  continuousOn_invFun :=
    (continuousOn_id.congr fun y hy => if_pos (by linarith [hy.2])).union_of_isOpen
      ((continuousOn_const.add continuousOn_id).congr fun y hy => if_neg (by linarith [hy.1]))
      isOpen_Ioo isOpen_Ioo

/-- The domain of the two-piece chart. -/
theorem twoPieceChart_source : twoPieceChart.source = Ioo (0 : ℝ) 1 ∪ Ioo 2 3 :=
  rfl

/-- The two-piece chart is the identity on `(0, 1)`. -/
theorem twoPieceChart_apply_of_mem_Ioo_zero_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    twoPieceChart x = x :=
  if_pos (by linarith [hx.2])

/-- The two-piece chart is the translation by `1` on `(2, 3)`. -/
theorem twoPieceChart_apply_of_mem_Ioo_two_three {x : ℝ} (hx : x ∈ Ioo (2 : ℝ) 3) :
    twoPieceChart x = 1 + x :=
  if_neg (by linarith [hx.1])

/-- Near each point of its domain the two-piece chart is a translation. -/
theorem exists_eventually_twoPieceChart_eq_add {x : ℝ} (hx : x ∈ twoPieceChart.source) :
    ∃ a : ℝ, ∀ᶠ y in nhds x, twoPieceChart y = a + y := by
  rcases hx with hx | hx
  · exact ⟨0, Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => by
      rw [twoPieceChart_apply_of_mem_Ioo_zero_one hy, zero_add]⟩
  · exact ⟨1, Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy =>
      twoPieceChart_apply_of_mem_Ioo_two_three hy⟩

/-- The two-piece chart is not one translation on its whole domain. -/
theorem not_exists_forall_twoPieceChart_eq_add :
    ¬ ∃ a : ℝ, ∀ y ∈ twoPieceChart.source, twoPieceChart y = a + y := by
  rintro ⟨a, ha⟩
  have h1 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h2 : (5 / 2 : ℝ) ∈ Ioo (2 : ℝ) 3 := by norm_num
  have e1 := (twoPieceChart_apply_of_mem_Ioo_zero_one h1).symm.trans (ha _ (Or.inl h1))
  have e2 := (twoPieceChart_apply_of_mem_Ioo_two_three h2).symm.trans (ha _ (Or.inr h2))
  linarith

end Real
