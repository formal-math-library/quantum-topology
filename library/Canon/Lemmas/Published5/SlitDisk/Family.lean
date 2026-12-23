/-
The holomorphic rectangles that are disks with a slit.
-/
import Canon.Lemmas.Published5.SlitDisk.Unique

/-!
# Rectangles that are disks with a slit

The edges are a diameter of the unit disk and three arcs of the circle, the second of them from `i`
to `(3 + 4 i) / 5`.  The holomorphic rectangles with these edges are disks with a slit on the
diameter, and there is one for each length of the slit.

## Main results

* `Published5.SlitDisk.rectangleModuli_slitDiskClass`: the rectangles.
* `Published5.SlitDisk.rectangleLine`: their space is a line.
-/

open Complex Metric Set Filter
open HeegaardFloer hiding stripPoint
open FloerAnalysis FloerAnalysis.StripPath
open scoped Topology ComplexConjugate Real Manifold ContDiff

noncomputable section

namespace Published5

namespace SlitDisk

open SlitSector (isHolomorphic_rotation_iff)

/-- The disk with a slit depends continuously on the two parameters. -/
theorem continuous_slitMap : Continuous fun p : ℝ × ℝ => slitMap p.1 p.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hb : Continuous fun p : (ℝ × ℝ) × closedBall (0 : ℂ) 1 => bigonMap p.2 :=
    (continuousOn_iff_continuous_domRestrict.1 continuousOn_bigonMap).comp continuous_snd
  change Continuous fun p : (ℝ × ℝ) × closedBall (0 : ℂ) 1 =>
    slitFun (Real.exp p.1.1) (Real.exp p.1.2) (bigonMap p.2)
  unfold slitFun
  refine Continuous.div (by fun_prop) (by fun_prop) fun p =>
    slitFun_denom_ne_zero (Real.exp_pos _) (Real.exp_pos _)
      (Orientation.bigonMap_mem_upperHalfDisc (mem_closedBall_zero_iff.1 p.2.2)).1

/-- The height of the rectangle whose slit has the parameter `b`. -/
def height (b : ℝ) : ℝ :=
  2 / π * Real.log ((1 + √(1 + b + b ^ 2)) / (1 + b))

/-- It solves this equation. -/
theorem exp_height {b : ℝ} (hb : 0 ≤ b) : 1 < Real.exp (π * height b / 2) ∧
    (1 + b) * Real.exp (π * height b / 2) - b * Real.exp (-(π * height b / 2)) = 2 := by
  have h1 : π * height b / 2 = Real.log ((1 + √(1 + b + b ^ 2)) / (1 + b)) := by
    rw [height]
    field_simp
  have h2 : √(1 + b + b ^ 2) ^ 2 = 1 + b + b ^ 2 := Real.sq_sqrt (by positivity)
  have h3 : b < √(1 + b + b ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  have h4 : 0 < (1 + √(1 + b + b ^ 2)) / (1 + b) := by positivity
  rw [h1, Real.exp_neg, Real.exp_log h4]
  refine ⟨(one_lt_div (by positivity)).2 (by linarith), ?_⟩
  have h5 : 1 + √(1 + b + b ^ 2) ≠ 0 := by positivity
  field_simp
  nlinarith

/-- It is the only solution. -/
theorem eq_height {b h : ℝ} (hb : 0 ≤ b)
    (hh : (1 + b) * Real.exp (π * h / 2) - b * Real.exp (-(π * h / 2)) = 2) : h = height b := by
  have key : StrictMono fun x : ℝ => (1 + b) * Real.exp x - b * Real.exp (-x) := fun x y hxy => by
    have h1 := Real.exp_lt_exp.2 hxy
    have h2 := Real.exp_lt_exp.2 (neg_lt_neg hxy)
    have h3 : 0 < 1 + b := by positivity
    have h4 := mul_lt_mul_of_pos_left h1 h3
    have h5 := mul_le_mul_of_nonneg_left h2.le hb
    linarith
  have h1 : π * h / 2 = π * height b / 2 := key.injective (hh.trans (exp_height hb).2.symm)
  exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)

/-- The edges: a diameter of the disk and three arcs of the circle. -/
abbrev edges : Fin 4 → Set ℂ :=
  ![diameter, lowerArc 1, circlePoint '' Icc 1 2, upperArc 2]

/-- The disks with a slit that are Whitney rectangles. -/
theorem isWhitneyRectangle_slitMap {α β h : ℝ} (hh : 0 < h) (h1 : Real.exp α - Real.exp β = 1)
    (h2 : Real.exp (α + π * h / 2) - Real.exp (β - π * h / 2) = 2) :
    IsWhitneyRectangle h (edges 0) (edges 1) (edges 2) (edges 3) 1 (circlePoint 1) (circlePoint 2) 1
      (slitMap α β) := by
  have hm : ∀ s t : ℝ, s ≤ t → Real.exp (α + π * s / 2) - Real.exp (β - π * s / 2) ≤
      Real.exp (α + π * t / 2) - Real.exp (β - π * t / 2) := fun s t hst => by
    have h0 : π * s / 2 ≤ π * t / 2 := by
      have := mul_le_mul_of_nonneg_left hst Real.pi_pos.le
      linarith
    exact sub_le_sub (Real.exp_le_exp.2 (by linarith)) (Real.exp_le_exp.2 (by linarith))
  have h0 : Real.exp (α + π * 0 / 2) - Real.exp (β - π * 0 / 2) = 1 := by simpa using h1
  have ht := isWhitneyTriangle_iff_stripArc.1 (isWhitneyTriangle_slitMap α β)
  refine isWhitneyRectangle_iff_stripArc.2 ⟨hh, ⟨ht.1.1, ?_, ?_, ht.1.2.2⟩,
    ⟨⟨(one_mem 1).1, (one_mem 1).2.1⟩, (one_mem 2).1, (one_mem 2).2.2⟩, ht.2.2.1, fun t ht => ?_,
    fun t ht ht' => ?_, fun t ht => ?_⟩
  · rw [stripArc_slitMap_zero, h0]
  · rw [stripArc_slitMap_zero, h2]
  · rw [stripArc_slitMap_zero]
    exact (circlePoint_mem _ _).1.2 ((hm t 0 ht).trans h0.le)
  · rw [stripArc_slitMap_zero]
    exact ⟨_, ⟨h0.ge.trans (hm 0 t ht), (hm t h ht').trans h2.le⟩, rfl⟩
  · rw [stripArc_slitMap_zero]
    exact (circlePoint_mem _ _).2.1.2 (h2.ge.trans (hm h t ht))

/-- The rectangles, with their heights. -/
def rectangle (t : ℝ) : ℝ × C(closedBall (0 : ℂ) 1, ℂ) :=
  (height (Real.exp (-t)), slitMap (Real.log (1 + Real.exp (-t))) (-t))

/-- They depend continuously on the parameter. -/
theorem continuous_rectangle : Continuous rectangle := by
  have h0 : ∀ t, 0 < 1 + Real.exp (-t) := fun t => by positivity
  have h1 : Continuous fun t : ℝ => Real.log (1 + Real.exp (-t)) :=
    Continuous.log (by fun_prop) fun t => (h0 t).ne'
  have h2 : Continuous fun t : ℝ => (1 + √(1 + Real.exp (-t) + Real.exp (-t) ^ 2)) /
      (1 + Real.exp (-t)) := Continuous.div (by fun_prop) (by fun_prop) fun t => (h0 t).ne'
  have h3 : Continuous fun t : ℝ => height (Real.exp (-t)) :=
    continuous_const.mul (h2.log fun t => (by positivity))
  have h4 : Continuous fun t : ℝ => slitMap (Real.log (1 + Real.exp (-t))) (-t) := by
    have := continuous_slitMap.comp (h1.prodMk continuous_neg)
    exact this
  exact h3.prodMk h4

/-- They are Whitney rectangles. -/
theorem isWhitneyRectangle_rectangle (t : ℝ) : IsWhitneyRectangle (rectangle t).1 (edges 0)
    (edges 1) (edges 2) (edges 3) 1 (circlePoint 1) (circlePoint 2) 1 (rectangle t).2 := by
  have h0 : 0 < 1 + Real.exp (-t) := by positivity
  obtain ⟨h1, h2⟩ := exp_height (Real.exp_pos (-t)).le
  refine isWhitneyRectangle_slitMap ?_ ?_ ?_
  · have := Real.one_lt_exp_iff.1 h1
    by_contra h
    have h3 : height (Real.exp (-t)) ≤ 0 := not_lt.1 h
    nlinarith [Real.pi_pos]
  · rw [Real.exp_log h0, add_sub_cancel_right]
  · rw [Real.exp_add, sub_eq_add_neg (-t), Real.exp_add (-t), Real.exp_log h0]
    exact h2

/-- The class of these rectangles. -/
def slitDiskClass : RectangleClass (edges 0) (edges 1) (edges 2) (edges 3) 1 (circlePoint 1)
    (circlePoint 2) 1 :=
  Quotient.mk _ ⟨rectangle 0, isWhitneyRectangle_rectangle 0⟩

/-- All of them are in this class. -/
theorem mk_rectangle (t : ℝ) :
    Quotient.mk _ ⟨rectangle t, isWhitneyRectangle_rectangle t⟩ = slitDiskClass := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined t 0
  let F : ℝ → WhitneyRectangle (edges 0) (edges 1) (edges 2) (edges 3) (1 : ℂ) (circlePoint 1)
      (circlePoint 2) 1 := fun k => ⟨rectangle k, isWhitneyRectangle_rectangle k⟩
  have hF : Continuous F := continuous_rectangle.subtype_mk _
  exact Quotient.sound ⟨γ.map hF⟩

/-- The points of the circle are different. -/
theorem injective_circlePoint : Function.Injective circlePoint := fun y y' h =>
  le_antisymm ((circlePoint_mem y' y).1.1 (h ▸ (circlePoint_mem y' y').1.2 le_rfl))
    ((circlePoint_mem y y').1.1 (h ▸ (circlePoint_mem y y).1.2 le_rfl))

/-- **The holomorphic rectangles** in this class. -/
theorem rectangleModuli_slitDiskClass :
    rectangleModuli 𝓘(ℝ, ℂ) (fun _ _ => rotation) slitDiskClass = range rectangle := by
  ext ⟨h, u⟩
  constructor
  · rintro ⟨hu, -, hs⟩
    obtain ⟨hh, ⟨v1, v2, v3, v4⟩, -, e0, e1, e2, e3⟩ := isWhitneyRectangle_iff_stripArc.1 hu
    have ht : IsWhitneyTriangle diameter (lowerArc 1) (upperArc 1) 1 (circlePoint 1) 1 u := by
      refine isWhitneyTriangle_iff_stripArc.2 ⟨⟨v1, v2, v4⟩, ⟨⟨(one_mem 1).1, (one_mem 1).2.1⟩,
        (one_mem 1).1, (one_mem 1).2.2⟩, e0, e1, fun t ht => ?_⟩
      rcases le_total t h with h1 | h1
      · obtain ⟨y, hy, hyt⟩ := e2 t ht h1
        rw [← hyt]
        exact (circlePoint_mem _ _).2.1.2 hy.1
      · obtain ⟨h2, h3⟩ : stripArc u t 0 ∈ upperArc 2 := e3 t h1
        refine ⟨h2, ?_⟩
        have := (re_le_norm (stripArc u t 0)).trans h2.le
        linarith
    obtain ⟨α, β, rfl⟩ := exists_eq_slitMap ht (isHolomorphic_rotation_iff.1 hs)
    rw [stripArc_slitMap_zero] at v2 v3
    have h1 := injective_circlePoint v2
    have h2 := injective_circlePoint v3
    rw [mul_zero, zero_div, add_zero, sub_zero] at h1
    have h3 : Real.exp α = 1 + Real.exp β := by linarith
    rw [Real.exp_add, sub_eq_add_neg β, Real.exp_add β, h3] at h2
    refine ⟨-β, Prod.ext ?_ ?_⟩
    · rw [rectangle, neg_neg]
      exact (eq_height (Real.exp_pos β).le h2).symm
    · rw [rectangle, neg_neg, ← h3, Real.log_exp]
  · rintro ⟨t, ht⟩
    rw [← ht]
    exact ⟨isWhitneyRectangle_rectangle t, mk_rectangle t,
      isHolomorphic_rotation_iff.2 (diffContOnCl_slitMap _ _)⟩

/-- The end of the slit determines the parameter. -/
theorem stripArc_rectangle (t : ℝ) : 0 < (stripArc (rectangle t).2 0 1).re ∧
    (1 - (stripArc (rectangle t).2 0 1).re) / (stripArc (rectangle t).2 0 1).re = Real.exp t := by
  have h0 : 0 < 1 + Real.exp (-t) := by positivity
  have h1 : (stripArc (rectangle t).2 0 1).re = Real.exp (-t) / (1 + Real.exp (-t)) := by
    rw [rectangle, stripArc_slitMap_one, ofReal_re]
    simp only [mul_zero, zero_div, add_zero, sub_zero, Real.exp_log h0]
    field_simp
    ring
  rw [h1]
  refine ⟨by positivity, ?_⟩
  rw [Real.exp_neg]
  field_simp
  ring

/-- The space of these rectangles is a line. -/
def rectangleLine : ℝ ≃ₜ ↥(rectangleModuli 𝓘(ℝ, ℂ) (fun _ _ => rotation) slitDiskClass) where
  toFun t := ⟨rectangle t, rectangleModuli_slitDiskClass.superset (mem_range_self t)⟩
  invFun p := Real.log ((1 - (stripArc p.1.2 0 1).re) / (stripArc p.1.2 0 1).re)
  left_inv t := (congrArg Real.log (stripArc_rectangle t).2).trans (Real.log_exp t)
  right_inv p := by
    obtain ⟨t, ht⟩ := rectangleModuli_slitDiskClass.subset p.2
    refine Subtype.ext ((congrArg rectangle ?_).trans ht)
    beta_reduce
    rw [← ht, (stripArc_rectangle t).2, Real.log_exp]
  continuous_toFun := continuous_rectangle.subtype_mk _
  continuous_invFun := by
    have h1 : Continuous fun p : ↥(rectangleModuli 𝓘(ℝ, ℂ) (fun _ _ => rotation) slitDiskClass) =>
        (stripArc p.1.2 0 1).re :=
      continuous_re.comp ((continuous_eval_const (stripPoint (0, 1))).comp
        (continuous_snd.comp continuous_subtype_val))
    refine Continuous.log (Continuous.div (by fun_prop) h1 fun p => ?_) fun p => ?_ <;>
      obtain ⟨t, ht⟩ := rectangleModuli_slitDiskClass.subset p.2 <;> rw [← ht]
    · exact (stripArc_rectangle t).1.ne'
    · rw [(stripArc_rectangle t).2]
      exact (Real.exp_pos t).ne'

end SlitDisk

end Published5
