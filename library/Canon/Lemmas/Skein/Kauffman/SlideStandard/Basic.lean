/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.Kauffman.StandardCrossingBasic.Basic

/-!
# The standard crossing and its smoothings outside the box

* `Skein.KauffmanSphere.abs_sub_smoothAbs_le_iff`: where the first coordinate exceeds `5/2` in
  absolute value, the inequality of the `0`-smoothing says that the second coordinate is at most
  `1/4` in absolute value.
* `Skein.KauffmanSphere.flatCross`: the flat cross: the bands of half-width `1/4` about the first
  two coordinate axes in the plane `z = 0`.
* `Skein.KauffmanSphere.exists_lt_abs_of_notMem_crossBox`: a point outside the box has a coordinate
  exceeding `5/2` in absolute value.
* `Skein.KauffmanSphere.mem_crossingTangle_iff_of_notMem_crossBox`: outside the box the standard
  crossing is the flat cross.
* `Skein.KauffmanSphere.mem_zeroSmoothing_iff_of_notMem_crossBox`: outside the box the standard
  `0`-smoothing is the flat cross.
* `Skein.KauffmanSphere.mem_inftySmoothing_iff_of_notMem_crossBox`: outside the box the standard
  `∞`-smoothing is the flat cross.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

/-! ### The chart with unit scales -/

/-- The box of half-side `5/2` lies in the standard ball. -/
theorem crossBox_subset_standardBall : crossBox ⊆ standardBall := fun p hp k =>
  (hp k).trans (by norm_num)

/-! ### The four pictures outside the box -/

/-- Where the first coordinate exceeds `5/2` in absolute value, the inequality of the
`0`-smoothing says that the second coordinate is at most `1/4` in absolute value. -/
theorem abs_sub_smoothAbs_le_iff {x y : ℝ} (hx : 5 / 2 < |x|) :
    |(|y - x|) - smoothAbs (x + y)| ≤ 1 / 2 ↔ |y| ≤ 1 / 4 := by
  have h1 := abs_le_smoothAbs (x + y)
  have h2 := smoothAbs_le (x + y)
  constructor
  · intro h
    have h3 := abs_le.1 h
    by_cases hxy : 3 / 2 ≤ |x + y|
    · rw [smoothAbs_eq_abs_of_le hxy] at h3
      rcases abs_cases x with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases y with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
        rcases abs_cases (y - x) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
        rcases abs_cases (x + y) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
        rw [e3, e4] at h3 <;> rw [e1] at hx <;> rw [e2] <;> linarith [h3.1, h3.2]
    · exfalso
      rw [not_le] at hxy
      rcases abs_cases x with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
        rcases abs_cases (y - x) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
        rcases abs_cases (x + y) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
        rw [e3] at h3 <;> rw [e4] at h2 hxy <;> rw [e1] at hx <;> linarith [h3.1, h3.2]
  · intro h
    have hxy : 3 / 2 ≤ |x + y| := by
      rcases abs_cases x with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases y with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
        rcases abs_cases (x + y) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
        rw [e4] <;> rw [e1] at hx <;> rw [e2] at h <;> linarith
    rw [smoothAbs_eq_abs_of_le hxy, abs_le]
    rcases abs_cases x with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases y with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rcases abs_cases (y - x) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
      rcases abs_cases (x + y) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
      rw [e3, e4] <;> rw [e1] at hx <;> rw [e2] at h <;> constructor <;> linarith

/-- The flat cross: the bands of half-width `1/4` about the first two coordinate axes in the
plane `z = 0`.  Outside the box of half-side `5/2` the four standard pictures are this cross. -/
def flatCross : Set E3 := {p | p 2 = 0 ∧ (|p 1| ≤ 1 / 4 ∨ |p 0| ≤ 1 / 4)}

/-- A point outside the box has a coordinate exceeding `5/2` in absolute value. -/
theorem exists_lt_abs_of_notMem_crossBox {p : E3} (hp : p ∉ crossBox) :
    5 / 2 < |p 0| ∨ 5 / 2 < |p 1| ∨ 5 / 2 < |p 2| := by
  by_contra hc
  rw [not_or, not_or, not_lt, not_lt, not_lt] at hc
  refine hp fun k => ?_
  fin_cases k
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2

/-- Outside the box the standard crossing is the flat cross. -/
theorem mem_crossingTangle_iff_of_notMem_crossBox {p : E3} (hp : p ∉ crossBox) :
    p ∈ crossingTangle ↔ p ∈ flatCross := by
  have h0 := hill_nonneg (p 0)
  have h0' := hill_le_one (p 0)
  have h1 := hill_nonneg (p 1)
  have h1' := hill_le_one (p 1)
  rcases exists_lt_abs_of_notMem_crossBox hp with hk | hk | hk
  · have e : hill (p 0) = 0 := hill_of_one_le (by linarith)
    constructor
    · rintro (⟨h, h2⟩ | ⟨h, -⟩)
      · exact ⟨by rw [h2, e], Or.inl h⟩
      · linarith
    · rintro ⟨h2, h | h⟩
      · exact Or.inl ⟨h, by rw [h2, e]⟩
      · linarith
  · have e : hill (p 1) = 0 := hill_of_one_le (by linarith)
    constructor
    · rintro (⟨h, -⟩ | ⟨h, h2⟩)
      · linarith
      · exact ⟨by rw [h2, e, neg_zero], Or.inr h⟩
    · rintro ⟨h2, h | h⟩
      · linarith
      · exact Or.inr ⟨h, by rw [h2, e, neg_zero]⟩
  · constructor
    · rintro (⟨-, h2⟩ | ⟨-, h2⟩)
      · rw [h2, abs_of_nonneg h0] at hk
        linarith
      · rw [h2, abs_neg, abs_of_nonneg h1] at hk
        linarith
    · rintro ⟨h2, -⟩
      rw [h2, abs_zero] at hk
      linarith

/-- Outside the box the standard `0`-smoothing is the flat cross. -/
theorem mem_zeroSmoothing_iff_of_notMem_crossBox {p : E3} (hp : p ∉ crossBox) :
    p ∈ zeroSmoothing ↔ p ∈ flatCross := by
  rcases exists_lt_abs_of_notMem_crossBox hp with hk | hk | hk
  · have key := abs_sub_smoothAbs_le_iff (y := p 1) hk
    constructor
    · rintro ⟨h2, h⟩
      exact ⟨h2, Or.inl (key.1 h)⟩
    · rintro ⟨h2, h | h⟩
      · exact ⟨h2, key.2 h⟩
      · linarith
  · have key := abs_sub_smoothAbs_le_iff (y := p 0) hk
    rw [abs_sub_comm (p 0) (p 1), add_comm (p 1) (p 0)] at key
    constructor
    · rintro ⟨h2, h⟩
      exact ⟨h2, Or.inr (key.1 h)⟩
    · rintro ⟨h2, h | h⟩
      · linarith
      · exact ⟨h2, key.2 h⟩
  · constructor
    · rintro ⟨h2, -⟩
      rw [h2, abs_zero] at hk
      linarith
    · rintro ⟨h2, -⟩
      rw [h2, abs_zero] at hk
      linarith

/-- Outside the box the standard `∞`-smoothing is the flat cross. -/
theorem mem_inftySmoothing_iff_of_notMem_crossBox {p : E3} (hp : p ∉ crossBox) :
    p ∈ inftySmoothing ↔ p ∈ flatCross := by
  rcases exists_lt_abs_of_notMem_crossBox hp with hk | hk | hk
  · have key := abs_sub_smoothAbs_le_iff (y := -p 1) hk
    have e1 : |-p 1 - p 0| = |p 0 + p 1| := by
      rw [← abs_neg]
      congr 1
      ring
    have e2 : smoothAbs (p 0 + -p 1) = smoothAbs (p 1 - p 0) := by
      rw [← smoothAbs_neg]
      congr 1
      ring
    rw [e1, e2, abs_neg] at key
    constructor
    · rintro ⟨h2, h⟩
      exact ⟨h2, Or.inl (key.1 h)⟩
    · rintro ⟨h2, h | h⟩
      · exact ⟨h2, key.2 h⟩
      · linarith
  · have key := abs_sub_smoothAbs_le_iff (y := -p 0) hk
    have e1 : |-p 0 - p 1| = |p 0 + p 1| := by
      rw [← abs_neg]
      congr 1
      ring
    have e2 : smoothAbs (p 1 + -p 0) = smoothAbs (p 1 - p 0) := by
      rw [sub_eq_add_neg]
    rw [e1, e2, abs_neg] at key
    constructor
    · rintro ⟨h2, h⟩
      exact ⟨h2, Or.inr (key.1 h)⟩
    · rintro ⟨h2, h | h⟩
      · linarith
      · exact ⟨h2, key.2 h⟩
  · constructor
    · rintro ⟨h2, -⟩
      rw [h2, abs_zero] at hk
      linarith
    · rintro ⟨h2, -⟩
      rw [h2, abs_zero] at hk
      linarith

end KauffmanSphere

end Skein
