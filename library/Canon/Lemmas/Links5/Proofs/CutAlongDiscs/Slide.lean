/-
Sliding a point of a simplex across the zeros of a linear function.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sliding across the zeros of a linear function

Let a linear function have the values `w v` at the vertices of a simplex, all of them of absolute
value at least one.  A point where its value is below one lies on one segment between the two faces
where it keeps one sign, and on this segment the function takes every value once.
`Links5.slide w p c` is the point of the segment through `p` with the value `c`.

## Main definitions and results

* `Links5.slide`: the point of the segment.
* `Links5.IsBetween`: the points that can be slid.
* `Links5.IsBetween.isBetween_slide`, `Links5.IsBetween.level_slide`: a slide has its value.
* `Links5.IsBetween.slide_slide`: sliding twice is sliding to the last value.
* `Links5.IsBetween.slide_neg`: the segments do not depend on the sign of the function.
-/

noncomputable section

namespace Links5

variable {ι : Type*} [Fintype ι] (w : ι → ℝ) (p : ι → ℝ)

/-- The sum of a function over the vertices with a positive value, with the weights `p`. -/
def upSum (f : ι → ℝ) : ℝ := ∑ v, if 0 < w v then p v * f v else 0

/-- The sum of a function over the other vertices, with the weights `p`. -/
def downSum (f : ι → ℝ) : ℝ := ∑ v, if 0 < w v then 0 else p v * f v

/-- The common denominator of the factors of a slide. -/
def slideDet : ℝ := upSum w p w * downSum w p 1 - downSum w p w * upSum w p 1

/-- The factor of a slide at the vertices with a positive value. -/
def upFactor (c : ℝ) : ℝ := (c * downSum w p 1 - downSum w p w) / slideDet w p

/-- The factor of a slide at the other vertices. -/
def downFactor (c : ℝ) : ℝ := (upSum w p w - c * upSum w p 1) / slideDet w p

/-- The point with the value `c` on the segment through `p` between the faces where the linear
function with the values `w` at the vertices keeps one sign. -/
def slide (c : ℝ) : ι → ℝ := fun v =>
  p v * if 0 < w v then upFactor w p c else downFactor w p c

/-- The point `p` of the simplex, at whose vertices the function is at least one in absolute value,
is at a value below one. -/
structure IsBetween : Prop where
  /-- The weights are not negative. -/
  nonneg : ∀ v, 0 ≤ p v
  /-- They add up to one. -/
  sum_eq : ∑ v, p v = 1
  /-- The function is large at the vertices. -/
  one_le : ∀ v, p v ≠ 0 → 1 ≤ |w v|
  /-- It is small at the point. -/
  level_lt : |∑ v, p v * w v| < 1

variable {w p}

/-- The two sums together are the sum over all vertices. -/
theorem upSum_add_downSum (f : ι → ℝ) : upSum w p f + downSum w p f = ∑ v, p v * f v := by
  rw [upSum, downSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring

/-- A slide multiplies the upper sums by one factor. -/
theorem upSum_slide (c : ℝ) (f : ι → ℝ) :
    upSum w (slide w p c) f = upFactor w p c * upSum w p f := by
  rw [upSum, upSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with h
  · rw [slide, if_pos h]
    ring
  · ring

/-- A slide multiplies the lower sums by one factor. -/
theorem downSum_slide (c : ℝ) (f : ι → ℝ) :
    downSum w (slide w p c) f = downFactor w p c * downSum w p f := by
  rw [downSum, downSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with h
  · ring
  · rw [slide, if_neg h]
    ring

/-- A slide depends only on the values at the vertices of the point. -/
theorem slide_congr {w' : ι → ℝ} (h : ∀ v, p v ≠ 0 → w' v = w v) (c : ℝ) :
    slide w' p c = slide w p c := by
  have hu : ∀ a b : ι → ℝ, (∀ v, p v ≠ 0 → a v = b v) → upSum w' p a = upSum w p b :=
    fun a b hab => Finset.sum_congr rfl fun v _ => by
      rcases eq_or_ne (p v) 0 with h0 | h0
      · simp [h0]
      · rw [h v h0, hab v h0]
  have hd : ∀ a b : ι → ℝ, (∀ v, p v ≠ 0 → a v = b v) → downSum w' p a = downSum w p b :=
    fun a b hab => Finset.sum_congr rfl fun v _ => by
      rcases eq_or_ne (p v) 0 with h0 | h0
      · simp [h0]
      · rw [h v h0, hab v h0]
  have h1 : upSum w' p 1 = upSum w p 1 := hu 1 1 fun _ _ => rfl
  have h2 : downSum w' p 1 = downSum w p 1 := hd 1 1 fun _ _ => rfl
  funext v
  rcases eq_or_ne (p v) 0 with h0 | h0
  · simp [slide, h0]
  · simp only [slide, upFactor, downFactor, slideDet, h v h0, hu w' w h, hd w' w h, h1, h2]

namespace IsBetween

variable (h : IsBetween w p) {c : ℝ}
include h

/-- The upper sum of the function is at least the upper weight. -/
theorem upSum_le : upSum w p 1 ≤ upSum w p w := by
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with hv
  · rcases eq_or_ne (p v) 0 with h0 | h0
    · simp [h0]
    · have := h.one_le v h0
      rw [abs_of_pos hv] at this
      exact mul_le_mul_of_nonneg_left this (h.nonneg v)
  · exact le_rfl

/-- The lower sum of the function is at most minus the lower weight. -/
theorem downSum_le : downSum w p w ≤ -downSum w p 1 := by
  rw [downSum, downSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with hv
  · simp
  · rcases eq_or_ne (p v) 0 with h0 | h0
    · simp [h0]
    · have := h.one_le v h0
      rw [abs_of_nonpos (not_lt.1 hv)] at this
      rw [Pi.one_apply, mul_one, ← mul_neg_one]
      exact mul_le_mul_of_nonneg_left (by linarith) (h.nonneg v)

/-- The two weights are positive. -/
theorem sums_pos : 0 < upSum w p 1 ∧ 0 < downSum w p 1 := by
  have h1 : upSum w p 1 + downSum w p 1 = 1 := by
    rw [upSum_add_downSum]
    simpa using h.sum_eq
  have h2 := upSum_add_downSum (w := w) (p := p) w
  have h3 := abs_lt.1 (h2 ▸ h.level_lt)
  have h4 := h.upSum_le
  have h5 := h.downSum_le
  have h6 : ∀ {P : ι → Prop} [DecidablePred P], ∑ v, (if P v then p v else 0) ≤ 0 →
      ∀ f : ι → ℝ, ∑ v, (if P v then p v * f v else 0) = 0 := fun {P} _ h0 f => by
    have hn : ∀ v ∈ Finset.univ, 0 ≤ if P v then p v else 0 := fun v _ => by
      split_ifs
      exacts [h.nonneg v, le_rfl]
    have := (Finset.sum_eq_zero_iff_of_nonneg hn).1 (h0.antisymm (Finset.sum_nonneg hn))
    refine Finset.sum_eq_zero fun v hv => ?_
    have := this v hv
    split_ifs at this ⊢ with hP
    · rw [this, zero_mul]
    · rfl
  constructor <;> by_contra! h0
  · have : upSum w p w = 0 := h6 (P := fun v => 0 < w v) (by simpa [upSum] using h0) w
    linarith [h3.1]
  · have : downSum w p w = 0 := by
      have := h6 (P := fun v => ¬0 < w v)
        (by simpa only [ite_not, downSum, Pi.one_apply, mul_one] using h0) w
      simpa only [ite_not, downSum] using this
    linarith [h3.2]

/-- The denominator is positive. -/
theorem slideDet_pos : 0 < slideDet w p := by
  obtain ⟨hu, hd⟩ := h.sums_pos
  have h1 := mul_le_mul_of_nonneg_right h.upSum_le hd.le
  have h2 := mul_le_mul_of_nonneg_right h.downSum_le hu.le
  have := mul_pos hu hd
  rw [slideDet]
  linarith

/-- The factors are positive. -/
theorem factors_pos (hc : |c| < 1) : 0 < upFactor w p c ∧ 0 < downFactor w p c := by
  obtain ⟨hu, hd⟩ := h.sums_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hc
  refine ⟨div_pos ?_ h.slideDet_pos, div_pos ?_ h.slideDet_pos⟩
  · have := mul_pos (show 0 < c + 1 by linarith) hd
    linarith [h.downSum_le]
  · have := mul_pos (show 0 < 1 - c by linarith) hu
    linarith [h.upSum_le]

/-- A slide has the wanted value. -/
theorem level_slide : ∑ v, slide w p c v * w v = c := by
  rw [← upSum_add_downSum, upSum_slide, downSum_slide, upFactor, downFactor, div_mul_eq_mul_div,
    div_mul_eq_mul_div, ← add_div, div_eq_iff h.slideDet_pos.ne', slideDet]
  ring

/-- A slide keeps the vertices of the point. -/
theorem slide_eq_zero_iff (hc : |c| < 1) {v : ι} : slide w p c v = 0 ↔ p v = 0 := by
  obtain ⟨hu, hd⟩ := h.factors_pos hc
  rw [slide, mul_eq_zero, or_iff_left]
  split_ifs
  exacts [hu.ne', hd.ne']

/-- A point can be slid on. -/
theorem isBetween_slide (hc : |c| < 1) : IsBetween w (slide w p c) where
  nonneg v := by
    obtain ⟨hu, hd⟩ := h.factors_pos hc
    refine mul_nonneg (h.nonneg v) ?_
    split_ifs
    exacts [hu.le, hd.le]
  sum_eq := by
    have e := upSum_add_downSum (w := w) (p := slide w p c) 1
    rw [upSum_slide, downSum_slide, upFactor, downFactor, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div] at e
    simp only [Pi.one_apply, mul_one] at e
    rw [← e, div_eq_one_iff_eq h.slideDet_pos.ne', slideDet]
    ring
  one_le v hv := h.one_le v fun h0 => hv ((h.slide_eq_zero_iff hc).2 h0)
  level_lt := by rwa [h.level_slide]

/-- Sliding twice is sliding to the last value. -/
theorem slide_slide (hc : |c| < 1) (c' : ℝ) :
    slide w (slide w p c) c' = slide w p c' := by
  obtain ⟨hu, hd⟩ := h.factors_pos hc
  have hdet : slideDet w (slide w p c) =
      upFactor w p c * downFactor w p c * slideDet w p := by
    simp only [slideDet, upSum_slide, downSum_slide]
    ring
  have h1 : upFactor w p c * upFactor w (slide w p c) c' = upFactor w p c' := by
    rw [upFactor.eq_1 w (slide w p c), hdet, downSum_slide, downSum_slide,
      upFactor.eq_1 w p c', ← mul_div_assoc, div_eq_div_iff (by positivity [h.slideDet_pos])
        h.slideDet_pos.ne']
    ring
  have h2 : downFactor w p c * downFactor w (slide w p c) c' = downFactor w p c' := by
    rw [downFactor.eq_1 w (slide w p c), hdet, upSum_slide, upSum_slide,
      downFactor.eq_1 w p c', ← mul_div_assoc, div_eq_div_iff (by positivity [h.slideDet_pos])
        h.slideDet_pos.ne']
    ring
  funext v
  by_cases hv : 0 < w v
  · rw [slide, if_pos hv, slide, if_pos hv, slide, if_pos hv, mul_assoc, h1]
  · rw [slide, if_neg hv, slide, if_neg hv, slide, if_neg hv, mul_assoc, h2]

/-- A point is slid to its own value by staying. -/
theorem slide_self : slide w p (∑ v, p v * w v) = p := by
  have h1 : upSum w p 1 + downSum w p 1 = 1 := by
    rw [upSum_add_downSum]
    simpa using h.sum_eq
  have h2 : upFactor w p (∑ v, p v * w v) = 1 := by
    rw [upFactor, div_eq_one_iff_eq h.slideDet_pos.ne', ← upSum_add_downSum, slideDet]
    linear_combination downSum w p w * h1
  have h3 : downFactor w p (∑ v, p v * w v) = 1 := by
    rw [downFactor, div_eq_one_iff_eq h.slideDet_pos.ne', ← upSum_add_downSum, slideDet]
    linear_combination -upSum w p w * h1
  funext v
  rw [slide, h2, h3, ite_self, mul_one]

/-- The segments do not depend on the sign of the function. -/
theorem slide_neg (c : ℝ) : slide (-w) p (-c) = slide w p c := by
  have hne : ∀ v, p v ≠ 0 → (0 < (-w) v ↔ ¬0 < w v) := fun v hv => by
    have := h.one_le v hv
    rw [Pi.neg_apply, neg_pos, not_lt]
    exact ⟨le_of_lt, fun h' => h'.lt_of_ne fun e => by norm_num [e] at this⟩
  have h1 : ∀ f, upSum (-w) p f = downSum w p f := fun f => Finset.sum_congr rfl fun v _ => by
    rcases eq_or_ne (p v) 0 with h0 | h0
    · simp [h0]
    · simp only [hne v h0, ite_not]
  have h2 : ∀ f, downSum (-w) p f = upSum w p f := fun f => Finset.sum_congr rfl fun v _ => by
    rcases eq_or_ne (p v) 0 with h0 | h0
    · simp [h0]
    · simp only [hne v h0, ite_not]
  have h3 : ∀ f : ι → ℝ, upSum w p (-f) = -upSum w p f := fun f => by
    rw [upSum, upSum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  have h4 : ∀ f : ι → ℝ, downSum w p (-f) = -downSum w p f := fun f => by
    rw [downSum, downSum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  have hdet : slideDet (-w) p = slideDet w p := by
    simp only [slideDet, h1, h2, h3, h4]
    ring
  have h5 : upFactor (-w) p (-c) = downFactor w p c := by
    simp only [upFactor, downFactor, hdet, h2, h3]
    ring
  have h6 : downFactor (-w) p (-c) = upFactor w p c := by
    simp only [upFactor, downFactor, hdet, h1, h4]
    ring
  funext v
  rcases eq_or_ne (p v) 0 with h0 | h0
  · simp [slide, h0]
  · simp only [slide, h5, h6, hne v h0, ite_not]

/-- The slid point depends continuously on the point and the value. -/
theorem continuousAt_slide (c : ℝ) :
    ContinuousAt (fun q : (ι → ℝ) × ℝ => slide w q.1 q.2) (p, c) := by
  have hu : ∀ f : ι → ℝ, Continuous fun q : (ι → ℝ) × ℝ => upSum w q.1 f := fun f =>
    continuous_finsetSum _ fun v _ => by
      split_ifs
      · fun_prop
      · fun_prop
  have hd : ∀ f : ι → ℝ, Continuous fun q : (ι → ℝ) × ℝ => downSum w q.1 f := fun f =>
    continuous_finsetSum _ fun v _ => by
      split_ifs
      · fun_prop
      · fun_prop
  have hdet : Continuous fun q : (ι → ℝ) × ℝ => slideDet w q.1 :=
    ((hu w).mul (hd 1)).sub ((hd w).mul (hu 1))
  refine continuousAt_pi.2 fun v => ContinuousAt.mul (by fun_prop) ?_
  split_ifs
  · exact ContinuousAt.div ((continuous_snd.mul (hd 1)).sub (hd w)).continuousAt
      hdet.continuousAt h.slideDet_pos.ne'
  · exact ContinuousAt.div ((hu w).sub (continuous_snd.mul (hu 1))).continuousAt
      hdet.continuousAt h.slideDet_pos.ne'

end IsBetween

end Links5
