/-
The standard pictures of the skein relation of tangles inside the standard ball.
-/
import Canon.Skein.TangleRelations
import Canon.Lemmas.Skein.Pictures

/-!
# The standard ribbon pictures of the skein relation

Elementary facts on the subsets of `ℝ³` used in the skein relation of boundary tangles: the two
vertical ribbons of the standard crossing and its two smoothings, inside the standard ball.

Inside the ball the crossing is the union of the two rectangles `[-3, 3] × [-1, 1]` of its
ribbons, which are disjoint.  The four ends of these rectangles lie on both smoothings.  In the
`0`-smoothing the end `x = 3` of the upper ribbon is joined to the end `y = -3` of the lower one,
and the end `x = -3` to the end `y = 3`; in the `∞`-smoothing the end `x = 3` is joined to the
end `y = 3`, and the end `x = -3` to the end `y = -3`.

## Main statements

* `Skein.ribbonCrossing_inter_standardBall`: the crossing inside the ball.
* `Skein.overRibbon_end_mem_zero`, `Skein.underRibbon_end_mem_zero`, and the same for `infty`:
  the ends of the ribbons of the crossing lie on the smoothings.
* `Skein.exists_isPreconnected_ribbonASmoothing`,
  `Skein.exists_isPreconnected_ribbonBSmoothing`: which ends a smoothing joins.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-! ### The two ribbons of the standard crossing -/

/-- First coordinate of a point of the upper ribbon. -/
theorem overRibbon_apply_zero (p : ℝ × ℝ) : overRibbon p 0 = p.1 := by
  simp [overRibbon]

/-- Second coordinate of a point of the upper ribbon. -/
theorem overRibbon_apply_one (p : ℝ × ℝ) : overRibbon p 1 = 0 := by
  simp [overRibbon]

/-- Third coordinate of a point of the upper ribbon. -/
theorem overRibbon_apply_two (p : ℝ × ℝ) : overRibbon p 2 = hill p.1 + p.2 / 4 := by
  simp [overRibbon]

/-- First coordinate of a point of the lower ribbon. -/
theorem underRibbon_apply_zero (p : ℝ × ℝ) : underRibbon p 0 = 0 := by
  simp [underRibbon]

/-- Second coordinate of a point of the lower ribbon. -/
theorem underRibbon_apply_one (p : ℝ × ℝ) : underRibbon p 1 = p.1 := by
  simp [underRibbon]

/-- Third coordinate of a point of the lower ribbon. -/
theorem underRibbon_apply_two (p : ℝ × ℝ) : underRibbon p 2 = -hill p.1 + p.2 / 4 := by
  simp [underRibbon]

/-- The rectangle `[-3, 3] × [-1, 1]` of the upper ribbon lies in the standard ball. -/
theorem overRibbon_mem_standardBall {p : ℝ × ℝ} (hp : p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) :
    overRibbon p ∈ standardBall := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  rw [mem_standardBall_iff]
  simp only [overRibbon_apply_zero, overRibbon_apply_one, overRibbon_apply_two]
  refine ⟨abs_le.mpr ⟨h1, h2⟩, by norm_num, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hill_nonneg p.1]
  · linarith [hill_le_one p.1]

/-- The rectangle `[-3, 3] × [-1, 1]` of the lower ribbon lies in the standard ball. -/
theorem underRibbon_mem_standardBall {p : ℝ × ℝ} (hp : p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) :
    underRibbon p ∈ standardBall := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  rw [mem_standardBall_iff]
  simp only [underRibbon_apply_zero, underRibbon_apply_one, underRibbon_apply_two]
  refine ⟨by norm_num, abs_le.mpr ⟨h1, h2⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hill_le_one p.1]
  · linarith [hill_nonneg p.1]

/-- Inside the standard ball the standard crossing of ribbons is the union of the two rectangles
`[-3, 3] × [-1, 1]` of its upper and of its lower ribbon. -/
theorem ribbonCrossing_inter_standardBall :
    ribbonCrossing ∩ standardBall =
      overRibbon '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        underRibbon '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  ext p
  constructor
  · rintro ⟨hp | hp, hC⟩
    · left
      rw [mem_standardBall_iff] at hC
      obtain ⟨h1, h2⟩ := hp
      have h2' := abs_le.mp h2
      refine ⟨(p 0, 4 * (p 2 - hill (p 0))), ⟨abs_le.mp hC.1, ?_⟩, ?_⟩
      · constructor <;> simp only [hill] <;> linarith [h2'.1, h2'.2]
      · ext i
        fin_cases i
        · simp [overRibbon]
        · simp [overRibbon, h1]
        · simp [overRibbon]
    · right
      rw [mem_standardBall_iff] at hC
      obtain ⟨h1, h2⟩ := hp
      have h2' := abs_le.mp h2
      refine ⟨(p 1, 4 * (p 2 + hill (p 1))), ⟨abs_le.mp hC.2.1, ?_⟩, ?_⟩
      · constructor <;> simp only [hill] <;> linarith [h2'.1, h2'.2]
      · ext i
        fin_cases i
        · simp [underRibbon, h1]
        · simp [underRibbon]
        · simp [underRibbon]
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · refine ⟨Or.inl ⟨overRibbon_apply_one q, ?_⟩, overRibbon_mem_standardBall hq⟩
      rw [overRibbon_apply_two, overRibbon_apply_zero]
      change |hill q.1 + q.2 / 4 - hill q.1| ≤ 1 / 4
      rw [add_sub_cancel_left]
      exact abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
    · refine ⟨Or.inr ⟨underRibbon_apply_zero q, ?_⟩, underRibbon_mem_standardBall hq⟩
      rw [underRibbon_apply_two, underRibbon_apply_one]
      change |-hill q.1 + q.2 / 4 + hill q.1| ≤ 1 / 4
      rw [neg_add_cancel_comm]
      exact abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩

/-! ### The ends of the ribbons lie on the smoothings -/

/-- The rounded absolute value at `3` and at `-3`. -/
theorem smoothAbs_three {x : ℝ} (hx : x = 3 ∨ x = -3) : smoothAbs x = 3 := by
  rcases hx with rfl | rfl
  · rw [smoothAbs_eq_abs_of_le (by norm_num)]
    norm_num
  · rw [smoothAbs_eq_abs_of_le (by norm_num)]
    norm_num

/-- The hill function vanishes at `3` and at `-3`. -/
theorem hill_three {x : ℝ} (hx : x = 3 ∨ x = -3) : hill x = 0 := by
  refine hill_of_one_le ?_
  rcases hx with rfl | rfl <;> norm_num

/-- On `[-3, 3]` the rounded absolute value is at most `3`. -/
theorem smoothAbs_le_three {u : ℝ} (hu : |u| ≤ 3) : smoothAbs u ≤ 3 := by
  rcases le_or_gt 2 (u * u) with h | h
  · rw [smoothAbs_eq_abs h]
    exact hu
  · have h1 := smoothAbs_mul_self u
    have h2 := Real.smoothTransition.le_one (2 - u * u)
    nlinarith [smoothAbs_pos u]

/-- The two ends of the upper ribbon of the crossing lie on the `0`-smoothing. -/
theorem overRibbon_end_mem_zero {x s : ℝ} (hx : x = 3 ∨ x = -3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    overRibbon (x, s) ∈ ribbonASmoothing ∩ standardBall := by
  have hx3 : x ∈ Icc (-3 : ℝ) 3 := by rcases hx with rfl | rfl <;> constructor <;> norm_num
  refine ⟨⟨?_, ?_⟩, overRibbon_mem_standardBall ⟨hx3, hs⟩⟩
  · rw [overRibbon_apply_two, hill_three hx, zero_add]
    exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rw [overRibbon_apply_one, overRibbon_apply_zero, add_zero, smoothAbs_three hx]
    rcases hx with rfl | rfl <;> norm_num

/-- The two ends of the lower ribbon of the crossing lie on the `0`-smoothing. -/
theorem underRibbon_end_mem_zero {x s : ℝ} (hx : x = 3 ∨ x = -3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    underRibbon (x, s) ∈ ribbonASmoothing ∩ standardBall := by
  have hx3 : x ∈ Icc (-3 : ℝ) 3 := by rcases hx with rfl | rfl <;> constructor <;> norm_num
  refine ⟨⟨?_, ?_⟩, underRibbon_mem_standardBall ⟨hx3, hs⟩⟩
  · rw [underRibbon_apply_two, hill_three hx, neg_zero, zero_add]
    exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rw [underRibbon_apply_one, underRibbon_apply_zero, zero_add, smoothAbs_three hx]
    rcases hx with rfl | rfl <;> norm_num

/-- The two ends of the upper ribbon of the crossing lie on the `∞`-smoothing. -/
theorem overRibbon_end_mem_infty {x s : ℝ} (hx : x = 3 ∨ x = -3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    overRibbon (x, s) ∈ ribbonBSmoothing ∩ standardBall := by
  have hx3 : x ∈ Icc (-3 : ℝ) 3 := by rcases hx with rfl | rfl <;> constructor <;> norm_num
  have hx' : 0 - x = 3 ∨ 0 - x = -3 := by rcases hx with rfl | rfl <;> norm_num
  refine ⟨⟨?_, ?_⟩, overRibbon_mem_standardBall ⟨hx3, hs⟩⟩
  · rw [overRibbon_apply_two, hill_three hx, zero_add]
    exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rw [overRibbon_apply_one, overRibbon_apply_zero, add_zero, smoothAbs_three hx']
    rcases hx with rfl | rfl <;> norm_num

/-- The two ends of the lower ribbon of the crossing lie on the `∞`-smoothing. -/
theorem underRibbon_end_mem_infty {x s : ℝ} (hx : x = 3 ∨ x = -3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    underRibbon (x, s) ∈ ribbonBSmoothing ∩ standardBall := by
  have hx3 : x ∈ Icc (-3 : ℝ) 3 := by rcases hx with rfl | rfl <;> constructor <;> norm_num
  have hx' : x - 0 = 3 ∨ x - 0 = -3 := by rcases hx with rfl | rfl <;> norm_num
  refine ⟨⟨?_, ?_⟩, underRibbon_mem_standardBall ⟨hx3, hs⟩⟩
  · rw [underRibbon_apply_two, hill_three hx, neg_zero, zero_add]
    exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rw [underRibbon_apply_one, underRibbon_apply_zero, zero_add, smoothAbs_three hx']
    rcases hx with rfl | rfl <;> norm_num

/-! ### Which ends the smoothings join -/

/-- The middle line of a ribbon of the `0`-smoothing: for `τ = 1` it runs from the point
`(-3, 0, 0)` to the point `(0, 3, 0)`, and for `τ = -1` from `(0, -3, 0)` to `(3, 0, 0)`. -/
def zeroLine (τ u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(u - τ * smoothAbs u) / 2, (u + τ * smoothAbs u) / 2, 0]

/-- The middle line of a ribbon of the `∞`-smoothing: for `τ = 1` it runs from the point
`(3, 0, 0)` to the point `(0, 3, 0)`, and for `τ = -1` from `(0, -3, 0)` to `(-3, 0, 0)`. -/
def inftyLine (τ v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(τ * smoothAbs v - v) / 2, (τ * smoothAbs v + v) / 2, 0]

/-- The middle lines of the `0`-smoothing are continuous. -/
theorem continuous_zeroLine (τ : ℝ) : Continuous (zeroLine τ) := by
  unfold zeroLine
  have := contDiff_smoothAbs.continuous
  fun_prop

/-- The middle lines of the `∞`-smoothing are continuous. -/
theorem continuous_inftyLine (τ : ℝ) : Continuous (inftyLine τ) := by
  unfold inftyLine
  have := contDiff_smoothAbs.continuous
  fun_prop

/-- The middle lines of the `0`-smoothing lie on the `0`-smoothing, inside the standard ball. -/
theorem zeroLine_mem {τ u : ℝ} (hτ : τ = 1 ∨ τ = -1) (hu : u ∈ Icc (-3 : ℝ) 3) :
    zeroLine τ u ∈ ribbonASmoothing ∩ standardBall := by
  have hg := smoothAbs_pos u
  have hg3 := smoothAbs_le_three (abs_le.mpr hu)
  have e0 : zeroLine τ u 0 = (u - τ * smoothAbs u) / 2 := by simp [zeroLine]
  have e1 : zeroLine τ u 1 = (u + τ * smoothAbs u) / 2 := by simp [zeroLine]
  have e2 : zeroLine τ u 2 = 0 := by simp [zeroLine]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [e2]
    norm_num
  · rw [e0, e1]
    rcases hτ with rfl | rfl
    · rw [show (u + 1 * smoothAbs u) / 2 - (u - 1 * smoothAbs u) / 2 = smoothAbs u by ring,
        show (u - 1 * smoothAbs u) / 2 + (u + 1 * smoothAbs u) / 2 = u by ring, abs_of_pos hg]
    · rw [show (u + -1 * smoothAbs u) / 2 - (u - -1 * smoothAbs u) / 2 = -smoothAbs u by ring,
        show (u - -1 * smoothAbs u) / 2 + (u + -1 * smoothAbs u) / 2 = u by ring, abs_neg,
        abs_of_pos hg]
  · rw [mem_standardBall_iff, e0, e1, e2]
    rcases hτ with rfl | rfl <;>
      exact ⟨abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩,
        abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩, by norm_num⟩

/-- The middle lines of the `∞`-smoothing lie on the `∞`-smoothing, inside the standard ball. -/
theorem inftyLine_mem {τ v : ℝ} (hτ : τ = 1 ∨ τ = -1) (hv : v ∈ Icc (-3 : ℝ) 3) :
    inftyLine τ v ∈ ribbonBSmoothing ∩ standardBall := by
  have hg := smoothAbs_pos v
  have hg3 := smoothAbs_le_three (abs_le.mpr hv)
  have e0 : inftyLine τ v 0 = (τ * smoothAbs v - v) / 2 := by simp [inftyLine]
  have e1 : inftyLine τ v 1 = (τ * smoothAbs v + v) / 2 := by simp [inftyLine]
  have e2 : inftyLine τ v 2 = 0 := by simp [inftyLine]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [e2]
    norm_num
  · rw [e0, e1]
    rcases hτ with rfl | rfl
    · rw [show (1 * smoothAbs v - v) / 2 + (1 * smoothAbs v + v) / 2 = smoothAbs v by ring,
        show (1 * smoothAbs v + v) / 2 - (1 * smoothAbs v - v) / 2 = v by ring, abs_of_pos hg]
    · rw [show (-1 * smoothAbs v - v) / 2 + (-1 * smoothAbs v + v) / 2 = -smoothAbs v by ring,
        show (-1 * smoothAbs v + v) / 2 - (-1 * smoothAbs v - v) / 2 = v by ring, abs_neg,
        abs_of_pos hg]
  · rw [mem_standardBall_iff, e0, e1, e2]
    rcases hτ with rfl | rfl <;>
      exact ⟨abs_le.mpr ⟨by linarith [hv.1, hv.2], by linarith [hv.1, hv.2]⟩,
        abs_le.mpr ⟨by linarith [hv.1, hv.2], by linarith [hv.1, hv.2]⟩, by norm_num⟩

/-- **The `0`-smoothing joins opposite ends.**  The middle point of the end `x` of the upper
ribbon of the crossing and the middle point of the end `-x` of its lower ribbon, for `x = 3` or
`x = -3`, lie in one preconnected subset of the `0`-smoothing inside the standard ball. -/
theorem exists_isPreconnected_ribbonASmoothing {x : ℝ} (hx : x = 3 ∨ x = -3) :
    ∃ Z ⊆ ribbonASmoothing ∩ standardBall, IsPreconnected Z ∧ overRibbon (x, 0) ∈ Z ∧
      underRibbon (-x, 0) ∈ Z := by
  have hm : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  have hp : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  have g3 : smoothAbs 3 = 3 := smoothAbs_three (Or.inl rfl)
  have gm3 : smoothAbs (-3) = 3 := smoothAbs_three (Or.inr rfl)
  have h3 : hill 3 = 0 := hill_three (Or.inl rfl)
  have hm3 : hill (-3) = 0 := hill_three (Or.inr rfl)
  rcases hx with rfl | rfl
  · refine ⟨zeroLine (-1) '' Icc (-3) 3, ?_, isPreconnected_Icc.image _
      (continuous_zeroLine _).continuousOn, ⟨3, hp, ?_⟩, ⟨-3, hm, ?_⟩⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact zeroLine_mem (Or.inr rfl) hu
    · ext i
      fin_cases i <;> simp [zeroLine, overRibbon, g3, h3]
    · ext i
      fin_cases i <;> simp [zeroLine, underRibbon, gm3, hm3]
  · refine ⟨zeroLine 1 '' Icc (-3) 3, ?_, isPreconnected_Icc.image _
      (continuous_zeroLine _).continuousOn, ⟨-3, hm, ?_⟩, ⟨3, hp, ?_⟩⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact zeroLine_mem (Or.inl rfl) hu
    · ext i
      fin_cases i <;> simp [zeroLine, overRibbon, gm3, hm3]
      norm_num
    · ext i
      fin_cases i <;> simp [zeroLine, underRibbon, g3, h3]

/-- **The `∞`-smoothing joins ends of the same sign.**  The middle point of the end `x` of the
upper ribbon of the crossing and the middle point of the end `x` of its lower ribbon, for
`x = 3` or `x = -3`, lie in one preconnected subset of the `∞`-smoothing inside the standard
ball. -/
theorem exists_isPreconnected_ribbonBSmoothing {x : ℝ} (hx : x = 3 ∨ x = -3) :
    ∃ Z ⊆ ribbonBSmoothing ∩ standardBall, IsPreconnected Z ∧ overRibbon (x, 0) ∈ Z ∧
      underRibbon (x, 0) ∈ Z := by
  have hm : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  have hp : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  have g3 : smoothAbs 3 = 3 := smoothAbs_three (Or.inl rfl)
  have gm3 : smoothAbs (-3) = 3 := smoothAbs_three (Or.inr rfl)
  have h3 : hill 3 = 0 := hill_three (Or.inl rfl)
  have hm3 : hill (-3) = 0 := hill_three (Or.inr rfl)
  rcases hx with rfl | rfl
  · refine ⟨inftyLine 1 '' Icc (-3) 3, ?_, isPreconnected_Icc.image _
      (continuous_inftyLine _).continuousOn, ⟨-3, hm, ?_⟩, ⟨3, hp, ?_⟩⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact inftyLine_mem (Or.inl rfl) hu
    · ext i
      fin_cases i <;> simp [inftyLine, overRibbon, gm3, h3]
    · ext i
      fin_cases i <;> simp [inftyLine, underRibbon, g3, h3]
  · refine ⟨inftyLine (-1) '' Icc (-3) 3, ?_, isPreconnected_Icc.image _
      (continuous_inftyLine _).continuousOn, ⟨3, hp, ?_⟩, ⟨-3, hm, ?_⟩⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact inftyLine_mem (Or.inr rfl) hu
    · ext i
      fin_cases i <;> simp [inftyLine, overRibbon, g3, hm3]
      norm_num
    · ext i
      fin_cases i <;> simp [inftyLine, underRibbon, gm3, hm3]

end Skein
