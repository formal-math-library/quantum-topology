/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.HalfDisc.Plane
import Canon.Skein.MullerBasis

/-!
# A corner chart from three pieces of the half-disc

The rectangle `[0, 3] × [-3, 3]` without the origin is cut into the small half-disc
`‖z‖ ≤ 1 / 8` without the origin, the ring between it and the parabola `4 x = 1 - y²`, and the
margin beyond the parabola.  The ring and the margin are homeomorphic images of rectangles.  A
closed embedding of the small half-disc and continuous injective maps of the two other pieces
which fit together give a chart at a boundary puncture, which carries the standard curve onto the
image of the parabola.

## Main definitions

* `Skein.MullerBasisProof.innerPiece`, `ringPiece`, `marginPiece`: the three pieces.
* `Skein.MullerBasisProof.ringPoint`, `marginPoint`: the rectangles over the last two pieces.

## Main statements

* `Skein.MullerBasisProof.exists_isCornerChart_of_pieces`: the chart.
-/

open scoped Manifold Topology ComplexConjugate
open Set Metric Complex

noncomputable section

namespace Skein.MullerBasisProof

/-! ### The pieces -/

/-- The small half-disc without its centre. -/
def innerPiece : Set ℂ := {z | z ≠ 0 ∧ 0 ≤ z.re ∧ ‖z‖ ≤ 1 / 8}

/-- The ring between the small half-disc and the parabola. -/
def ringPiece : Set ℂ := {z | 0 ≤ z.re ∧ 1 / 8 ≤ ‖z‖ ∧ 4 * z.re ≤ 1 - z.im ^ 2}

/-- The part of the rectangle beyond the parabola. -/
def marginPiece : Set ℂ := halfRect ∩ {z | 1 - z.im ^ 2 ≤ 4 * z.re}

/-- A point on the parabola or beyond it is at a distance of at least `1 / 4` from the origin. -/
theorem quarter_le_norm {z : ℂ} (h0 : 0 ≤ z.re) (h : 1 - z.im ^ 2 ≤ 4 * z.re) : 1 / 4 ≤ ‖z‖ := by
  have h1 : z.re ≤ ‖z‖ := re_le_norm z
  have h2 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  by_contra hc
  rw [not_le] at hc
  nlinarith [norm_nonneg z]

/-- The ring lies in the rectangle. -/
theorem ringPiece_subset_halfRect : ringPiece ⊆ halfRect := by
  rintro z ⟨h0, -, h2⟩
  refine mem_halfRect.2 ⟨⟨h0, by nlinarith [sq_nonneg z.im]⟩, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (z.im - 1), sq_nonneg (z.im + 1)]

/-- The three pieces cover the rectangle without the origin. -/
theorem mem_pieces {z : ℂ} (hz : z ∈ halfRect) (h0 : z ≠ 0) :
    z ∈ innerPiece ∨ z ∈ ringPiece ∨ z ∈ marginPiece := by
  rcases le_total ‖z‖ (1 / 8) with h | h
  · exact Or.inl ⟨h0, (mem_halfRect.1 hz).1.1, h⟩
  rcases le_total (4 * z.re) (1 - z.im ^ 2) with h' | h'
  · exact Or.inr (Or.inl ⟨(mem_halfRect.1 hz).1.1, h, h'⟩)
  · exact Or.inr (Or.inr ⟨hz, h'⟩)

/-- The ring is compact. -/
theorem isCompact_ringPiece : IsCompact ringPiece :=
  isCompact_halfRect.of_isClosed_subset ((isClosed_le continuous_const continuous_re).inter
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le
      (continuous_const.mul continuous_re) (continuous_const.sub (continuous_im.pow 2)))))
    ringPiece_subset_halfRect

/-- The margin is compact. -/
theorem isCompact_marginPiece : IsCompact marginPiece :=
  isCompact_halfRect.inter_right (isClosed_le (continuous_const.sub (continuous_im.pow 2))
    (continuous_const.mul continuous_re))

/-! ### The ring as a rectangle -/

/-- The rectangle over the ring. -/
def ringRect : Set ℂ := Icc (-(Real.pi / 2)) (Real.pi / 2) ×ℂ Icc (0 : ℝ) 1

/-- The distance from the origin of the point of the parabola in the direction `θ`. -/
def parabolaRadius (θ : ℝ) : ℝ :=
  1 / (2 * Real.cos θ + √(4 * Real.cos θ ^ 2 + Real.sin θ ^ 2))

/-- The point `(θ, s)` of the rectangle goes to the direction `θ`, at the part `s` of the way from
the small circle to the parabola. -/
def ringPoint (w : ℂ) : ℂ :=
  ((1 - w.im) / 8 + w.im * parabolaRadius w.re : ℝ) * exp (w.re * I)

private theorem sqrt_term_pos (θ : ℝ) : 0 < 4 * Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]

private theorem parabolaDen_pos {θ : ℝ} (h : 0 ≤ Real.cos θ) :
    0 < 2 * Real.cos θ + √(4 * Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
  have := Real.sqrt_pos.2 (sqrt_term_pos θ)
  linarith

private theorem cos_nonneg_of_mem {θ : ℝ} (h : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    0 ≤ Real.cos θ :=
  Real.cos_nonneg_of_mem_Icc h

/-- The parabola is at a distance of at least `1 / 4` from the origin in every direction. -/
theorem quarter_le_parabolaRadius {θ : ℝ} (h : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    1 / 4 ≤ parabolaRadius θ := by
  have hC := cos_nonneg_of_mem h
  have h2 : √(4 * Real.cos θ ^ 2 + Real.sin θ ^ 2) ≤ 2 :=
    (Real.sqrt_le_left two_pos.le).2 (by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)])
  refine one_div_le_one_div_of_le (parabolaDen_pos hC) ?_
  linarith [Real.cos_le_one θ]

/-- The point of the parabola in the direction `θ` satisfies its equation. -/
private theorem parabolaRadius_root {θ : ℝ} (h : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    4 * (parabolaRadius θ * Real.cos θ) = 1 - (parabolaRadius θ * Real.sin θ) ^ 2 := by
  have hC := cos_nonneg_of_mem h
  set r := parabolaRadius θ with hr
  set q := √(4 * Real.cos θ ^ 2 + Real.sin θ ^ 2) with hq
  have hq2 : q ^ 2 = 4 * Real.cos θ ^ 2 + Real.sin θ ^ 2 := Real.sq_sqrt (sqrt_term_pos θ).le
  have hden : r * (2 * Real.cos θ + q) = 1 := by
    rw [hr, parabolaRadius, ← hq]
    exact one_div_mul_cancel (parabolaDen_pos hC).ne'
  linear_combination (r * (q - 2 * Real.cos θ) + 1) * hden - r ^ 2 * hq2

private theorem parabola_sub_eq {θ : ℝ} (h : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) (t : ℝ) :
    4 * (t * Real.cos θ) + (t * Real.sin θ) ^ 2 - 1 = (t - parabolaRadius θ) *
      (4 * Real.cos θ + (t + parabolaRadius θ) * Real.sin θ ^ 2) := by
  linear_combination parabolaRadius_root h

private theorem parabola_factor_pos {θ t : ℝ} (h : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (ht : 0 ≤ t) : 0 < 4 * Real.cos θ + (t + parabolaRadius θ) * Real.sin θ ^ 2 := by
  have hr0 : 0 < parabolaRadius θ := by linarith [quarter_le_parabolaRadius h]
  rcases (cos_nonneg_of_mem h).eq_or_lt with e | e
  · have : Real.sin θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [this, ← e]
    linarith
  · nlinarith [sq_nonneg (Real.sin θ)]

private theorem parabolaRadius_le {θ t : ℝ} (h : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (ht : 0 ≤ t) (h' : 1 - (t * Real.sin θ) ^ 2 ≤ 4 * (t * Real.cos θ)) :
    parabolaRadius θ ≤ t := by
  have h1 := parabola_sub_eq h t
  nlinarith [parabola_factor_pos h ht]

private theorem le_parabolaRadius_iff {θ t : ℝ} (h : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (ht : 0 ≤ t) :
    4 * (t * Real.cos θ) ≤ 1 - (t * Real.sin θ) ^ 2 ↔ t ≤ parabolaRadius θ := by
  have key := parabola_sub_eq h t
  have hpos := parabola_factor_pos h ht
  constructor <;> intro h' <;> nlinarith

private theorem ringCoord {w : ℂ} (hw : w ∈ ringRect) :
    (1 - w.im) / 8 + w.im * parabolaRadius w.re ∈ Icc (1 / 8 : ℝ) (parabolaRadius w.re) := by
  have := quarter_le_parabolaRadius hw.1
  constructor <;> nlinarith [hw.2.1, hw.2.2]

/-- A point of the ring rectangle gives the norm and the argument of its image. -/
theorem norm_ringPoint {w : ℂ} (hw : w ∈ ringRect) :
    ‖ringPoint w‖ = (1 - w.im) / 8 + w.im * parabolaRadius w.re := by
  rw [ringPoint, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [(ringCoord hw).1])]

private theorem re_im_ringPoint (w : ℂ) :
    (ringPoint w).re = ((1 - w.im) / 8 + w.im * parabolaRadius w.re) * Real.cos w.re ∧
      (ringPoint w).im = ((1 - w.im) / 8 + w.im * parabolaRadius w.re) * Real.sin w.re := by
  constructor
  · rw [ringPoint, re_ofReal_mul, exp_ofReal_mul_I_re]
  · rw [ringPoint, im_ofReal_mul, exp_ofReal_mul_I_im]

/-- The ring rectangle goes into the ring. -/
theorem ringPoint_mem {w : ℂ} (hw : w ∈ ringRect) : ringPoint w ∈ ringPiece := by
  obtain ⟨h1, h2⟩ := ringCoord hw
  obtain ⟨e1, e2⟩ := re_im_ringPoint w
  refine ⟨?_, by rw [norm_ringPoint hw]; exact h1, ?_⟩
  · rw [e1]
    exact mul_nonneg (by linarith) (cos_nonneg_of_mem hw.1)
  · rw [e1, e2]
    exact (le_parabolaRadius_iff hw.1 (by linarith)).2 h2

/-- The map of the ring rectangle is injective. -/
theorem injOn_ringPoint : InjOn ringPoint ringRect := by
  intro v hv w hw h
  have hθ : v.re = w.re := by
    have harg : ∀ u ∈ ringRect, arg (ringPoint u) = u.re := fun u hu => by
      rw [ringPoint, arg_real_mul _ (by linarith [(ringCoord hu).1]), arg_exp_mul_I,
        toIocMod_eq_self]
      exact ⟨by linarith [hu.1.1, Real.pi_pos], by linarith [hu.1.2, Real.pi_pos]⟩
    rw [← harg v hv, ← harg w hw, h]
  refine Complex.ext hθ ?_
  have hn := congrArg (‖·‖) h
  simp only [norm_ringPoint hv, norm_ringPoint hw, ← hθ] at hn
  have := quarter_le_parabolaRadius hv.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h' <;>
    nlinarith [mul_lt_mul_of_pos_right h' (by linarith : 0 < parabolaRadius v.re - 1 / 8)]

/-- The map of the ring rectangle is continuous. -/
theorem continuousOn_ringPoint : ContinuousOn ringPoint ringRect := by
  have hr : ContinuousOn parabolaRadius (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    continuousOn_const.div (by fun_prop) fun θ hθ => (parabolaDen_pos (cos_nonneg_of_mem hθ)).ne'
  unfold ringPoint
  exact (continuous_ofReal.comp_continuousOn (((continuous_const.sub continuous_im).div_const 8
    |>.continuousOn).add (continuous_im.continuousOn.mul
      (hr.comp continuous_re.continuousOn fun w hw => hw.1)))).mul
        ((continuous_exp.comp ((continuous_ofReal.comp continuous_re).mul continuous_const))
          |>.continuousOn)

/-- The ring rectangle covers the ring. -/
theorem image_ringPoint : ringPoint '' ringRect = ringPiece := by
  refine Subset.antisymm (image_subset_iff.2 fun w hw => ringPoint_mem hw) ?_
  rintro z ⟨h0, h1, h2⟩
  have hθ : arg z ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_le.1 (abs_arg_le_pi_div_two_iff.2 h0)
  have hle : ‖z‖ ≤ parabolaRadius (arg z) := by
    refine (le_parabolaRadius_iff hθ (norm_nonneg z)).1 ?_
    rwa [norm_mul_cos_arg, norm_mul_sin_arg]
  have hd : 0 < parabolaRadius (arg z) - 1 / 8 := by linarith [quarter_le_parabolaRadius hθ]
  refine ⟨⟨arg z, (‖z‖ - 1 / 8) / (parabolaRadius (arg z) - 1 / 8)⟩, ⟨hθ,
    div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩
  conv_rhs => rw [← norm_mul_exp_arg_mul_I z]
  simp only [ringPoint]
  congr 2
  set d := parabolaRadius (arg z) - 1 / 8 with hd'
  have hR : parabolaRadius (arg z) = d + 1 / 8 := by rw [hd']; ring
  have hd0 := hd.ne'
  rw [hR]
  field_simp
  ring

/-- The lower side of the ring rectangle is the small circle, the upper one the parabola, and
the two vertical sides lie on the axis. -/
theorem ringPoint_sides {w : ℂ} (hw : w ∈ ringRect) :
    (‖ringPoint w‖ = 1 / 8 ↔ w.im = 0) ∧
      (ringPoint w ∈ rectParabola ↔ w.im = 1) ∧
      ((ringPoint w).re = 0 ↔ |w.re| = Real.pi / 2) := by
  obtain ⟨e1, e2⟩ := re_im_ringPoint w
  have hr := quarter_le_parabolaRadius hw.1
  obtain ⟨h1, h2⟩ := ringCoord hw
  set t := (1 - w.im) / 8 + w.im * parabolaRadius w.re with ht
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_ringPoint hw, ← ht]
    constructor <;> intro h <;> nlinarith
  · constructor
    · rintro ⟨h, -⟩
      rw [e1, e2] at h
      by_contra hne
      have hlt : w.im < 1 := lt_of_le_of_ne hw.2.2 hne
      have h' : t < parabolaRadius w.re := by rw [ht]; nlinarith
      exact absurd h' (not_lt.2 (parabolaRadius_le hw.1 (by linarith) h.ge))
    · intro h
      have ht' : t = parabolaRadius w.re := by rw [ht, h]; ring
      have hle := (le_parabolaRadius_iff hw.1 (t := t) (by linarith)).2 ht'.le
      have hge : 1 - (t * Real.sin w.re) ^ 2 ≤ 4 * (t * Real.cos w.re) :=
        ht' ▸ parabolaRadius_root hw.1 |>.ge
      refine ⟨by rw [e1, e2]; linarith, ?_⟩
      rw [abs_le]
      rw [e2]
      have := cos_nonneg_of_mem hw.1
      constructor <;> nlinarith [mul_nonneg (show (0 : ℝ) ≤ t by linarith) this,
        sq_nonneg (t * Real.sin w.re - 1), sq_nonneg (t * Real.sin w.re + 1)]
  · rw [e1, mul_eq_zero, or_iff_right (by linarith : t ≠ 0)]
    constructor
    · intro h
      by_contra hne
      have hlt : |w.re| < Real.pi / 2 := lt_of_le_of_ne (abs_le.2 hw.1) hne
      exact (Real.cos_pos_of_mem_Ioo (abs_lt.1 hlt)).ne' h
    · intro h
      rcases abs_choice w.re with e | e <;> rw [e] at h
      · rw [h, Real.cos_pi_div_two]
      · rw [show w.re = -(Real.pi / 2) by linarith, Real.cos_neg, Real.cos_pi_div_two]

/-! ### The margin as a rectangle -/

/-- The rectangle over the margin. -/
def marginRect : Set ℂ := Icc (-3 : ℝ) 3 ×ℂ Icc (0 : ℝ) 1

/-- The least first coordinate in the margin at the height `y`. -/
def baseHeight (y : ℝ) : ℝ := max 0 ((1 - y ^ 2) / 4)

/-- The point `(y, s)` of the rectangle goes to the height `y`, at the part `s` of the way from
the base of the margin to the far side. -/
def marginPoint (w : ℂ) : ℂ := ⟨baseHeight w.re + w.im * (3 - baseHeight w.re), w.re⟩

theorem baseHeight_mem (y : ℝ) : baseHeight y ∈ Icc (0 : ℝ) (1 / 4) :=
  ⟨le_max_left _ _, max_le (by norm_num) (by nlinarith [sq_nonneg y])⟩

/-- The map of the margin rectangle is continuous. -/
theorem continuous_marginPoint : Continuous marginPoint := by
  have h : Continuous baseHeight := by unfold baseHeight; fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (((h.comp continuous_re).add (continuous_im.mul
      (continuous_const.sub (h.comp continuous_re)))).prodMk continuous_re)

/-- The map of the margin rectangle is injective. -/
theorem injOn_marginPoint : InjOn marginPoint marginRect := by
  intro v _ w _ h
  have hy : v.re = w.re := congrArg Complex.im h
  refine Complex.ext hy ?_
  have h' := congrArg Complex.re h
  simp only [marginPoint, ← hy] at h'
  have := (baseHeight_mem v.re).2
  nlinarith

/-- The margin rectangle covers the margin. -/
theorem image_marginPoint : marginPoint '' marginRect = marginPiece := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, ⟨hy, hs⟩, rfl⟩
    obtain ⟨h0, h1⟩ := baseHeight_mem w.re
    refine ⟨mem_halfRect.2 ⟨⟨?_, ?_⟩, hy⟩, ?_⟩
    · simp only [marginPoint]
      nlinarith [hs.1]
    · simp only [marginPoint]
      nlinarith [hs.2]
    · have h2 : (1 - w.re ^ 2) / 4 ≤ baseHeight w.re := le_max_right _ _
      simp only [marginPoint, mem_ofPred_eq]
      nlinarith [hs.1]
  · rintro z ⟨hz, h⟩
    obtain ⟨⟨h0, h3⟩, hy⟩ := mem_halfRect.1 hz
    have hp : baseHeight z.im ≤ z.re := max_le h0 (by
      have h' : 1 - z.im ^ 2 ≤ 4 * z.re := h
      linarith)
    have hd : 0 < 3 - baseHeight z.im := by linarith [(baseHeight_mem z.im).2]
    refine ⟨⟨z.im, (z.re - baseHeight z.im) / (3 - baseHeight z.im)⟩, ⟨hy,
      div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩
    refine Complex.ext ?_ rfl
    simp only [marginPoint]
    field_simp
    ring

/-- The margin lies on the axis exactly over the two ends of the base. -/
theorem marginPoint_re_eq_zero_iff {w : ℂ} (hw : w ∈ marginRect) :
    (marginPoint w).re = 0 ↔ w.im = 0 ∧ 1 ≤ |w.re| := by
  obtain ⟨h0, h1⟩ := baseHeight_mem w.re
  have hs := hw.2.1
  simp only [marginPoint]
  constructor
  · intro h
    have hs0 : w.im = 0 := by nlinarith
    have hb : baseHeight w.re ≤ 0 := by nlinarith
    refine ⟨hs0, ?_⟩
    have h2 : (1 - w.re ^ 2) / 4 ≤ baseHeight w.re := le_max_right _ _
    by_contra hc
    rw [not_le] at hc
    nlinarith [sq_abs w.re, abs_nonneg w.re]
  · rintro ⟨hs0, h⟩
    have : baseHeight w.re = 0 := max_eq_left (by nlinarith [sq_abs w.re, abs_nonneg w.re])
    rw [hs0, this]
    ring

/-! ### The chart -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]

/-- The complex coordinate of a point of the half-plane brought into the rectangle. -/
def clampCoord (x : EuclideanHalfSpace 2) : ℂ := ⟨min (x.1 0) 3, max (-3) (min (x.1 1) 3)⟩

theorem continuous_clampCoord : Continuous clampCoord := by
  have h : ∀ i : Fin 2, Continuous fun x : EuclideanHalfSpace 2 => x.1 i := fun i => by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (((h 0).min continuous_const).prodMk (continuous_const.max ((h 1).min continuous_const)))

theorem clampCoord_mem (x : EuclideanHalfSpace 2) : clampCoord x ∈ halfRect :=
  mem_halfRect.2 ⟨⟨le_min x.2 (by norm_num), min_le_right _ _⟩, le_max_left _ _,
    max_le (by norm_num) (min_le_right _ _)⟩

theorem clampCoord_re_eq_zero_iff (x : EuclideanHalfSpace 2) :
    (clampCoord x).re = 0 ↔ x.1 0 = 0 := by
  have h0 := x.2
  show min (x.1 0) 3 = 0 ↔ _
  rcases le_total (x.1 0) 3 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    constructor <;> intro e <;> linarith

theorem clampCoord_eq_zero_iff (x : EuclideanHalfSpace 2) : clampCoord x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : x.1 0 = 0 := (clampCoord_re_eq_zero_iff x).1 (by rw [h]; rfl)
    have h1 : max (-3) (min (x.1 1) 3) = 0 := congrArg Complex.im h
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact h0
    · show x.1 1 = 0
      rcases le_total (x.1 1) 3 with e | e
      · rw [min_eq_left e] at h1
        rcases le_total (-3) (x.1 1) with e' | e'
        · rwa [max_eq_right e'] at h1
        · rw [max_eq_left e'] at h1
          norm_num at h1
      · rw [min_eq_right e] at h1
        norm_num at h1
  · rintro rfl
    have h : ∀ i : Fin 2, (0 : EuclideanHalfSpace 2).1 i = 0 := fun _ => rfl
    refine Complex.ext ?_ ?_ <;> simp [clampCoord, h]

theorem clampCoord_of_mem {x : EuclideanHalfSpace 2} (hx : x ∈ standardHalfDisc) :
    clampCoord x = ⟨x.1 0, x.1 1⟩ := by
  obtain ⟨h0, h0'⟩ := abs_le.1 (hx 0)
  obtain ⟨h1, h1'⟩ := abs_le.1 (hx 1)
  exact Complex.ext (min_eq_left h0') (by
    show max (-3) (min (x.1 1) 3) = x.1 1
    rw [min_eq_left h1', max_eq_right h1])

/-- The coordinate carries the standard curve onto the parabola. -/
theorem image_clampCoord_cornerCurve : clampCoord '' cornerCurve = rectParabola := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
    have h0 := x.2
    have h1 : |x.1 1| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hmem : x ∈ standardHalfDisc := fun i => by
      fin_cases i
      · show |x.1 0| ≤ 3
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (x.1 1)]
      · exact h1.trans (by norm_num)
    rw [clampCoord_of_mem hmem]
    exact ⟨hx', h1⟩
  · rintro z ⟨h, h1⟩
    have hsq : z.im ^ 2 ≤ 1 := by nlinarith [sq_abs z.im, abs_nonneg z.im]
    let x : EuclideanHalfSpace 2 := ⟨!₂[z.re, z.im], by
      show 0 ≤ z.re
      linarith⟩
    have hmem : x ∈ standardHalfDisc := fun i => by
      fin_cases i
      · show |z.re| ≤ 3
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg z.im]
      · exact h1.trans (by norm_num)
    exact ⟨x, h, clampCoord_of_mem hmem⟩

omit [FiniteDimensional ℝ E] in
/-- **A corner chart from three pieces.**  A closed embedding of the small half-disc without its
centre and continuous injective maps of the ring and of the margin which agree on the common
points and take no other value twice give a chart at a boundary puncture, if they send exactly
the points of the axis to the boundary. -/
theorem exists_isCornerChart_of_pieces {f₀ f₁ f₂ : ℂ → S}
    (h₀ : Topology.IsClosedEmbedding (innerPiece.domRestrict f₀))
    (h₁ : ContinuousOn f₁ ringPiece) (h₁i : InjOn f₁ ringPiece)
    (h₂ : ContinuousOn f₂ marginPiece) (h₂i : InjOn f₂ marginPiece)
    (e₀₁ : EqOn f₀ f₁ (innerPiece ∩ ringPiece)) (e₁₂ : EqOn f₁ f₂ (ringPiece ∩ marginPiece))
    (c₀₁ : ∀ z ∈ innerPiece, ∀ w ∈ ringPiece, f₀ z = f₁ w → z = w)
    (c₀₂ : ∀ z ∈ innerPiece, ∀ w ∈ marginPiece, f₀ z ≠ f₂ w)
    (c₁₂ : ∀ z ∈ ringPiece, ∀ w ∈ marginPiece, f₁ z = f₂ w → z = w)
    (b₀ : ∀ z ∈ innerPiece, (f₀ z ∈ I.boundary S ↔ z.re = 0))
    (b₁ : ∀ z ∈ ringPiece, (f₁ z ∈ I.boundary S ↔ z.re = 0))
    (b₂ : ∀ z ∈ marginPiece, (f₂ z ∈ I.boundary S ↔ z.re = 0)) :
    ∃ ψ : EuclideanHalfSpace 2 → S, IsCornerChart I ψ ∧
      (∀ x ≠ 0, clampCoord x ∈ innerPiece → ψ x = f₀ (clampCoord x)) ∧
      ψ '' cornerCurve = f₂ '' rectParabola := by
  classical
  set F : ℂ → S := fun z => if z ∈ marginPiece then f₂ z else if z ∈ ringPiece then f₁ z else f₀ z
    with hF
  have hdisj : ∀ z ∈ innerPiece, z ∉ marginPiece := fun z hz hz' => by
    linarith [quarter_le_norm (mem_halfRect.1 hz'.1).1.1 hz'.2, hz.2.2]
  have E₂ : EqOn F f₂ marginPiece := fun z hz => if_pos hz
  have E₁ : EqOn F f₁ ringPiece := fun z hz => by
    by_cases h : z ∈ marginPiece
    · rw [E₂ h, e₁₂ ⟨hz, h⟩]
    · simp only [hF, if_neg h, if_pos hz]
  have E₀ : EqOn F f₀ innerPiece := fun z hz => by
    by_cases h : z ∈ ringPiece
    · rw [E₁ h, e₀₁ ⟨hz, h⟩]
    · simp only [hF, if_neg (hdisj z hz), if_neg h]
  set D := halfRect \ {0} with hD
  have hcases : ∀ z ∈ D, z ∈ innerPiece ∨ z ∈ ringPiece ∨ z ∈ marginPiece := fun z hz =>
    mem_pieces hz.1 hz.2
  have hFc : ContinuousOn F D := by
    intro z hz
    have hsub : D ⊆ innerPiece ∪ ringPiece ∪ marginPiece := fun w hw => by
      rcases hcases w hw with h | h | h
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
    refine ContinuousWithinAt.mono ?_ hsub
    have h0c : ContinuousOn f₀ innerPiece := continuousOn_iff_continuous_domRestrict.2 h₀.continuous
    refine (ContinuousWithinAt.union ?_ ?_).union ?_
    · by_cases h : z ∈ innerPiece
      · exact (h0c z h).congr (fun w hw => E₀ hw) (E₀ h)
      · refine continuousWithinAt_of_notMem_closure fun hc => h ?_
        have hcl : IsClosed {w : ℂ | 0 ≤ w.re ∧ ‖w‖ ≤ 1 / 8} :=
          (isClosed_le continuous_const continuous_re).inter
            (isClosed_le continuous_norm continuous_const)
        exact ⟨hz.2, closure_minimal (fun w hw => hw.2) hcl hc⟩
    · by_cases h : z ∈ ringPiece
      · exact (h₁ z h).congr (fun w hw => E₁ hw) (E₁ h)
      · exact continuousWithinAt_of_notMem_closure fun hc =>
          h (isCompact_ringPiece.isClosed.closure_subset hc)
    · by_cases h : z ∈ marginPiece
      · exact (h₂ z h).congr (fun w hw => E₂ hw) (E₂ h)
      · exact continuousWithinAt_of_notMem_closure fun hc =>
          h (isCompact_marginPiece.isClosed.closure_subset hc)
  have hFi : InjOn F D := by
    intro z hz w hw e
    rcases hcases z hz with a | a | a <;> rcases hcases w hw with b | b | b
    · rw [E₀ a, E₀ b] at e
      exact congrArg Subtype.val (h₀.injective (a₁ := ⟨z, a⟩) (a₂ := ⟨w, b⟩) e)
    · exact c₀₁ z a w b (by rwa [E₀ a, E₁ b] at e)
    · exact absurd (by rwa [E₀ a, E₂ b] at e) (c₀₂ z a w b)
    · exact (c₀₁ w b z a (by rw [E₁ a, E₀ b] at e; exact e.symm)).symm
    · exact h₁i a b (by rwa [E₁ a, E₁ b] at e)
    · exact c₁₂ z a w b (by rwa [E₁ a, E₂ b] at e)
    · exact absurd (by rw [E₂ a, E₀ b] at e; exact e.symm) (c₀₂ w b z a)
    · exact (c₁₂ w b z a (by rw [E₂ a, E₁ b] at e; exact e.symm)).symm
    · exact h₂i a b (by rwa [E₂ a, E₂ b] at e)
  have hmaps : ∀ x : EuclideanHalfSpace 2, x ≠ 0 → clampCoord x ∈ D := fun x hx =>
    ⟨clampCoord_mem x, mt (clampCoord_eq_zero_iff x).1 hx⟩
  refine ⟨F ∘ clampCoord, ⟨hFc.comp continuous_clampCoord.continuousOn fun x hx => hmaps x hx,
    ?_, fun x hx => ?_⟩, fun x _ hx' => E₀ hx', ?_⟩
  · have hψc : Continuous ((standardHalfDisc \ {0}).domRestrict (F ∘ clampCoord)) :=
      continuousOn_iff_continuous_domRestrict.1
        (hFc.comp continuous_clampCoord.continuousOn fun x hx => hmaps x hx.2)
    refine .of_continuous_injective_isClosedMap hψc (fun x y e => ?_) fun C hC => ?_
    · have e' := hFi (hmaps x x.2.2) (hmaps y y.2.2) e
      rw [clampCoord_of_mem x.2.1, clampCoord_of_mem y.2.1] at e'
      refine Subtype.ext (Subtype.ext ?_)
      ext i
      fin_cases i
      exacts [congrArg Complex.re e', congrArg Complex.im e']
    · obtain ⟨K, hK, rfl⟩ := isClosed_induced_iff.1 hC
      -- the closed set of the rectangle under the coordinate
      let toHalf : ℂ → EuclideanHalfSpace 2 := fun z => ⟨!₂[max z.re 0, z.im], by simp⟩
      have hth : Continuous toHalf := by
        refine Continuous.subtype_mk ?_ _
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i
        exacts [continuous_re.max continuous_const, continuous_im]
      have hinv : ∀ z ∈ halfRect, clampCoord (toHalf z) = z ∧ toHalf z ∈ standardHalfDisc := by
        intro z hz
        obtain ⟨⟨a0, a1⟩, b0, b1⟩ := mem_halfRect.1 hz
        have hm : toHalf z ∈ standardHalfDisc := fun i => by
          fin_cases i
          · show |max z.re 0| ≤ 3
            rw [max_eq_left a0, abs_of_nonneg a0]
            exact a1
          · exact abs_le.2 ⟨b0, b1⟩
        exact ⟨(clampCoord_of_mem hm).trans (Complex.ext (max_eq_left a0) rfl), hm⟩
      have e : (standardHalfDisc \ {0}).domRestrict (F ∘ clampCoord) '' (Subtype.val ⁻¹' K) =
          innerPiece.domRestrict f₀ '' (Subtype.val ⁻¹' (toHalf ⁻¹' K)) ∪
            f₁ '' (ringPiece ∩ toHalf ⁻¹' K) ∪ f₂ '' (marginPiece ∩ toHalf ⁻¹' K) := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨⟨x, hx, hx0⟩, hxK, rfl⟩
          have hback : toHalf (clampCoord x) = x := by
            rw [clampCoord_of_mem hx]
            refine Subtype.ext ?_
            ext i
            fin_cases i
            exacts [max_eq_left x.2, rfl]
          have hmK : clampCoord x ∈ toHalf ⁻¹' K := by
            show toHalf (clampCoord x) ∈ K
            rw [hback]
            exact hxK
          show F (clampCoord x) ∈ _
          rcases hcases _ (hmaps x hx0) with h | h | h
          · exact Or.inl (Or.inl ⟨⟨_, h⟩, hmK, (E₀ h).symm⟩)
          · exact Or.inl (Or.inr ⟨_, ⟨h, hmK⟩, (E₁ h).symm⟩)
          · exact Or.inr ⟨_, ⟨h, hmK⟩, (E₂ h).symm⟩
        · have key : ∀ z ∈ D, z ∈ toHalf ⁻¹' K →
              F z ∈ (standardHalfDisc \ {0}).domRestrict (F ∘ clampCoord) ''
                  (Subtype.val ⁻¹' K) := by
            intro z hz hzK
            obtain ⟨e1, e2⟩ := hinv z hz.1
            refine ⟨⟨toHalf z, e2, fun h => hz.2 ?_⟩, hzK, ?_⟩
            · rw [← e1]
              exact (clampCoord_eq_zero_iff _).2 h
            · show F (clampCoord (toHalf z)) = F z
              rw [e1]
          rintro _ ((⟨⟨z, h⟩, hzK, rfl⟩ | ⟨z, ⟨h, hzK⟩, rfl⟩) | ⟨z, ⟨h, hzK⟩, rfl⟩)
          · have hzD : z ∈ D := ⟨mem_halfRect.2 ⟨⟨h.2.1, by linarith [re_le_norm z, h.2.2]⟩,
              by linarith [(abs_le.1 (abs_im_le_norm z)).1, h.2.2],
              by linarith [(abs_le.1 (abs_im_le_norm z)).2, h.2.2]⟩, h.1⟩
            show f₀ z ∈ _
            rw [← E₀ h]
            exact key z hzD hzK
          · have hz0 : z ≠ 0 := fun e => by
              have := h.2.1
              rw [e, norm_zero] at this
              linarith
            rw [← E₁ h]
            exact key z ⟨ringPiece_subset_halfRect h, hz0⟩ hzK
          · have hz0 : z ≠ 0 := fun e => by
              have := quarter_le_norm (mem_halfRect.1 h.1).1.1 h.2
              rw [e, norm_zero] at this
              linarith
            rw [← E₂ h]
            exact key z ⟨h.1, hz0⟩ hzK
      rw [e]
      exact ((h₀.isClosedMap _ (hK.preimage (hth.comp continuous_subtype_val))).union
        ((isCompact_ringPiece.inter_right (hK.preimage hth)).image_of_continuousOn
          (h₁.mono inter_subset_left)).isClosed).union
        ((isCompact_marginPiece.inter_right (hK.preimage hth)).image_of_continuousOn
          (h₂.mono inter_subset_left)).isClosed
  · rw [← clampCoord_re_eq_zero_iff]
    show F (clampCoord x) ∈ _ ↔ _
    rcases hcases _ (hmaps x hx) with h | h | h
    · rw [E₀ h]; exact b₀ _ h
    · rw [E₁ h]; exact b₁ _ h
    · rw [E₂ h]; exact b₂ _ h
  · rw [image_comp, image_clampCoord_cornerCurve]
    refine EqOn.image_eq (E₂.mono fun z hz => ?_)
    obtain ⟨h, h1⟩ := hz
    have hsq : z.im ^ 2 ≤ 1 := by nlinarith [sq_abs z.im, abs_nonneg z.im]
    obtain ⟨a, b⟩ := abs_le.1 h1
    exact ⟨mem_halfRect.2 ⟨⟨by linarith, by linarith [sq_nonneg z.im]⟩, by linarith, by linarith⟩,
      show 1 - z.im ^ 2 ≤ 4 * z.re by linarith⟩

end Chart

end Skein.MullerBasisProof
