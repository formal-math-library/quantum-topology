/-
The squeeze of the standard ball onto the box of half-side `5/2`, in one variable, and the
standard arcs of the two smoothings under it.
-/
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Analysis.SmoothReparam

/-!
# The squeeze of a coordinate

The standard pictures of a crossing and of its two smoothings are straight along the first two
coordinate axes outside the box of half-side `2`.  An increasing function `k` of the line which
is the identity on `[-2, 2]` and the multiplication by `5 / 6` far out therefore maps, coordinate
by coordinate, each of the pictures in the standard ball onto the same picture in the box of
half-side `5 / 2`.  This file contains the function `k` and the facts on the arcs of the two
smoothings which are used for this.

## Main results

* `Skein.Bridge.exists_squeeze`: a smooth function with positive derivative which is the identity
  on `[-2, 2]` and `x ↦ 5 / 6 * x` where `14 / 5 ≤ |x|`.
* `Skein.Bridge.zeroArc_squeeze_iff`, `Skein.Bridge.inftyArc_squeeze_iff`: the equations of the
  arcs of the two smoothings are invariant under such a function, applied to both coordinates.
* `Skein.Bridge.zeroArc_off_middle`, `Skein.Bridge.inftyArc_off_middle`: a point of an arc of a
  smoothing with `|x| < 1` has `1 / 4 ≤ |y|`, and conversely.
* `Skein.Bridge.three_quarters_le_hill`: the hill is higher than `3 / 4` over `[-1/4, 1/4]`.
-/

open scoped ContDiff

noncomputable section

namespace Skein.Bridge

/-- **The squeeze.**  A smooth function of the line with positive derivative which is the
identity on `[-2, 2]` and the multiplication by `5 / 6` where `14 / 5 ≤ |x|`. -/
theorem exists_squeeze : ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ x, 0 < deriv k x) ∧
    (∀ x, |x| ≤ 2 → k x = x) ∧ ∀ x, 14 / 5 ≤ |x| → k x = 5 / 6 * x := by
  obtain ⟨f, hf, hf', hf2, hf3⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := 2) (b := 14 / 5) (α₀ := 1) (β₀ := 0) (α₁ := 5 / 6) (β₁ := 0) (by norm_num)
    one_pos (by norm_num) (by norm_num)
  obtain ⟨g, hg, hg', hg3, hg2⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := -(14 / 5)) (b := -2) (α₀ := 5 / 6) (β₀ := 0) (α₁ := 1) (β₁ := 0) (by norm_num)
    (by norm_num) one_pos (by norm_num)
  have hkf : ∀ x, -2 ≤ x → f x + g x - x = f x := fun x hx => by rw [hg2 x hx]; ring
  have hkg : ∀ x, x ≤ 2 → f x + g x - x = g x := fun x hx => by rw [hf2 x hx]; ring
  refine ⟨fun x => f x + g x - x, (hf.add hg).sub contDiff_id, fun x => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · rcases lt_or_ge x 0 with h | h
    · have : (fun x => f x + g x - x) =ᶠ[nhds x] g := by
        filter_upwards [Iio_mem_nhds (show x < 2 by linarith)] with y hy
        exact hkg y (le_of_lt hy)
      rw [this.deriv_eq]
      exact hg' x
    · have : (fun x => f x + g x - x) =ᶠ[nhds x] f := by
        filter_upwards [Ioi_mem_nhds (show -2 < x by linarith)] with y hy
        exact hkf y (le_of_lt hy)
      rw [this.deriv_eq]
      exact hf' x
  · have h := abs_le.1 hx
    show f x + g x - x = x
    rw [hkf x h.1, hf2 x h.2]
    ring
  · show f x + g x - x = 5 / 6 * x
    rcases le_abs'.1 hx with h | h
    · rw [hkg x (by linarith), hg3 x h]
      ring
    · rw [hkf x (by linarith), hf3 x h]
      ring

section Squeeze

variable {k : ℝ → ℝ}

/-- A differentiable function with positive derivative which is the identity on `[-2, 2]` maps
the complement of `[-2, 2]` into itself. -/
theorem abs_squeeze_le_two_iff (hk : ∀ x, 0 < deriv k x) (h2 : ∀ x, |x| ≤ 2 → k x = x) {x : ℝ} :
    |k x| ≤ 2 ↔ |x| ≤ 2 := by
  have hmono : StrictMono k := strictMono_of_deriv_pos hk
  have hp : k 2 = 2 := h2 2 (by norm_num)
  have hm : k (-2) = -2 := h2 (-2) (by norm_num)
  constructor
  · intro h
    by_contra hx
    rcases lt_abs.1 (not_le.1 hx) with h' | h'
    · have := hmono h'
      rw [hp] at this
      linarith [(abs_le.1 h).2]
    · have := hmono (show x < -2 by linarith)
      rw [hm] at this
      linarith [(abs_le.1 h).1]
  · intro h
    rwa [h2 x h]

/-- A function as in `Skein.Bridge.exists_squeeze` maps `[-3, 3]` onto `[-5/2, 5/2]` and the
complement to the complement. -/
theorem abs_squeeze_le_iff (hk : ∀ x, 0 < deriv k x)
    (h3 : ∀ x, 14 / 5 ≤ |x| → k x = 5 / 6 * x) {x : ℝ} : |k x| ≤ 5 / 2 ↔ |x| ≤ 3 := by
  have hmono : StrictMono k := strictMono_of_deriv_pos hk
  have hp : k 3 = 5 / 2 := by rw [h3 3 (by norm_num)]; norm_num
  have hm : k (-3) = -(5 / 2) := by rw [h3 (-3) (by norm_num)]; norm_num
  have hm' : k (-3) = -k 3 := by rw [hm, hp]
  rw [abs_le, abs_le, ← hp, ← hmono.le_iff_le (a := x) (b := 3), ← hm',
    ← hmono.le_iff_le (a := -3) (b := x)]

/-- A function as in `Skein.Bridge.exists_squeeze` vanishes at the origin only. -/
theorem squeeze_eq_zero_iff (hk : ∀ x, 0 < deriv k x) (h2 : ∀ x, |x| ≤ 2 → k x = x) {x : ℝ} :
    k x = 0 ↔ x = 0 := by
  have h0 : k 0 = 0 := h2 0 (by norm_num)
  constructor
  · intro h
    exact (strictMono_of_deriv_pos hk).injective (h.trans h0.symm)
  · rintro rfl
    exact h0

/-- The hill is invariant under a function as in `Skein.Bridge.exists_squeeze`. -/
theorem hill_squeeze (hk : ∀ x, 0 < deriv k x) (h2 : ∀ x, |x| ≤ 2 → k x = x) (x : ℝ) :
    hill (k x) = hill x := by
  by_cases hx : |x| ≤ 2
  · rw [h2 x hx]
  · have hx' : ¬ |k x| ≤ 2 := fun h => hx ((abs_squeeze_le_two_iff hk h2).1 h)
    rw [hill_of_one_le (by linarith [not_le.1 hx]), hill_of_one_le (by linarith [not_le.1 hx'])]

end Squeeze

/-! ### The arcs of the smoothings -/

/-- On the arcs `|v| = smoothAbs u` the square of `v` exceeds the square of `u` by a value of
the smooth transition function. -/
theorem arc_mul_self {u v : ℝ} (h : |v| = smoothAbs u) :
    v * v = u * u + Real.smoothTransition (2 - u * u) := by
  rw [← abs_mul_abs_self v, h, smoothAbs_mul_self]

/-- A point of an arc of the standard `0`-smoothing lies in the square of half-side `2` or on
one of the two coordinate axes. -/
theorem zeroArc_cases {x y : ℝ} (h : |y - x| = smoothAbs (x + y)) :
    (|x| ≤ 2 ∧ |y| ≤ 2) ∨ (y = 0 ∧ 2 < |x|) ∨ (x = 0 ∧ 2 < |y|) := by
  have h1 := arc_mul_self h
  rcases le_or_gt 2 ((x + y) * (x + y)) with hu | hu
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), add_zero] at h1
    have hxy : x * y = 0 := by nlinarith
    rcases mul_eq_zero.1 hxy with rfl | rfl
    · rcases le_or_gt |y| 2 with hy | hy
      · exact Or.inl ⟨by norm_num, hy⟩
      · exact Or.inr (Or.inr ⟨rfl, hy⟩)
    · rcases le_or_gt |x| 2 with hx | hx
      · exact Or.inl ⟨hx, by norm_num⟩
      · exact Or.inr (Or.inl ⟨rfl, hx⟩)
  · have h2 := Real.smoothTransition.le_one (2 - (x + y) * (x + y))
    have hxy : x * x + y * y ≤ 5 / 2 := by nlinarith
    exact Or.inl ⟨abs_le.2 ⟨by nlinarith [mul_self_nonneg y], by nlinarith [mul_self_nonneg y]⟩,
      abs_le.2 ⟨by nlinarith [mul_self_nonneg x], by nlinarith [mul_self_nonneg x]⟩⟩

/-- A point of the first or of the second coordinate axis at distance more than `2` from the
origin lies on an arc of the standard `0`-smoothing. -/
theorem zeroArc_of_axis {x y : ℝ} (h : (y = 0 ∧ 2 < |x|) ∨ (x = 0 ∧ 2 < |y|)) :
    |y - x| = smoothAbs (x + y) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [zero_sub, abs_neg, add_zero, smoothAbs_eq_abs_of_le (by linarith)]
  · rw [sub_zero, zero_add, smoothAbs_eq_abs_of_le (by linarith)]

/-- A point of an arc of the standard `∞`-smoothing lies in the square of half-side `2` or on
one of the two coordinate axes. -/
theorem inftyArc_cases {x y : ℝ} (h : |x + y| = smoothAbs (y - x)) :
    (|x| ≤ 2 ∧ |y| ≤ 2) ∨ (y = 0 ∧ 2 < |x|) ∨ (x = 0 ∧ 2 < |y|) := by
  have h' : |y - -x| = smoothAbs (-x + y) := by
    rw [sub_neg_eq_add, add_comm y x, neg_add_eq_sub]
    exact h
  simpa [abs_neg] using zeroArc_cases h'

/-- A point of the first or of the second coordinate axis at distance more than `2` from the
origin lies on an arc of the standard `∞`-smoothing. -/
theorem inftyArc_of_axis {x y : ℝ} (h : (y = 0 ∧ 2 < |x|) ∨ (x = 0 ∧ 2 < |y|)) :
    |x + y| = smoothAbs (y - x) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [add_zero, zero_sub, smoothAbs_neg, smoothAbs_eq_abs_of_le (by linarith)]
  · rw [zero_add, sub_zero, smoothAbs_eq_abs_of_le (by linarith)]

section Squeeze

variable {k : ℝ → ℝ}

/-- A function as in `Skein.Bridge.exists_squeeze` keeps the three cases of
`Skein.Bridge.zeroArc_cases`. -/
theorem squeeze_cases_iff (hk : ∀ x, 0 < deriv k x) (h2 : ∀ x, |x| ≤ 2 → k x = x) {x y : ℝ} :
    ((k y = 0 ∧ 2 < |k x|) ∨ (k x = 0 ∧ 2 < |k y|)) ↔ ((y = 0 ∧ 2 < |x|) ∨ (x = 0 ∧ 2 < |y|)) := by
  rw [squeeze_eq_zero_iff hk h2, squeeze_eq_zero_iff hk h2, ← not_le, ← not_le,
    abs_squeeze_le_two_iff hk h2, abs_squeeze_le_two_iff hk h2, not_le, not_le]

/-- The equation of the arcs of the standard `0`-smoothing is invariant under a function as in
`Skein.Bridge.exists_squeeze`, applied to both coordinates. -/
theorem zeroArc_squeeze_iff (hk : ∀ x, 0 < deriv k x) (h2 : ∀ x, |x| ≤ 2 → k x = x) {x y : ℝ} :
    |k y - k x| = smoothAbs (k x + k y) ↔ |y - x| = smoothAbs (x + y) := by
  constructor
  · intro h
    rcases zeroArc_cases h with ⟨hx, hy⟩ | h'
    · rw [abs_squeeze_le_two_iff hk h2] at hx hy
      rwa [h2 x hx, h2 y hy] at h
    · exact zeroArc_of_axis ((squeeze_cases_iff hk h2).1 h')
  · intro h
    rcases zeroArc_cases h with ⟨hx, hy⟩ | h'
    · rwa [h2 x hx, h2 y hy]
    · exact zeroArc_of_axis ((squeeze_cases_iff hk h2).2 h')

/-- The equation of the arcs of the standard `∞`-smoothing is invariant under a function as in
`Skein.Bridge.exists_squeeze`, applied to both coordinates. -/
theorem inftyArc_squeeze_iff (hk : ∀ x, 0 < deriv k x) (h2 : ∀ x, |x| ≤ 2 → k x = x) {x y : ℝ} :
    |k x + k y| = smoothAbs (k y - k x) ↔ |x + y| = smoothAbs (y - x) := by
  constructor
  · intro h
    rcases inftyArc_cases h with ⟨hx, hy⟩ | h'
    · rw [abs_squeeze_le_two_iff hk h2] at hx hy
      rwa [h2 x hx, h2 y hy] at h
    · exact inftyArc_of_axis ((squeeze_cases_iff hk h2).1 h')
  · intro h
    rcases inftyArc_cases h with ⟨hx, hy⟩ | h'
    · rwa [h2 x hx, h2 y hy]
    · exact inftyArc_of_axis ((squeeze_cases_iff hk h2).2 h')

end Squeeze

/-- On an arc of the standard `0`-smoothing, a point with `|x| < 1` has `1 / 4 ≤ |y|`, and a
point with `|y| < 1` has `1 / 4 ≤ |x|`: the arcs stay away from the middle parts of the two
axes. -/
theorem zeroArc_off_middle {x y : ℝ} (h : |y - x| = smoothAbs (x + y)) :
    (1 ≤ |x| ∨ 1 / 4 ≤ |y|) ∧ (1 ≤ |y| ∨ 1 / 4 ≤ |x|) := by
  have h1 := arc_mul_self h
  have h0 := Real.smoothTransition.nonneg (2 - (x + y) * (x + y))
  have hxy : x * y ≤ 0 := by nlinarith
  -- in the unit square the arcs are the hyperbola `x y = - 1 / 4`
  have key : |x| < 1 → |y| < 1 → |x| * |y| = 1 / 4 := by
    intro hx hy
    rw [abs_lt] at hx hy
    have hu : (x + y) * (x + y) ≤ 1 := by
      rcases mul_nonpos_iff.1 hxy with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩
      · exact abs_le_one_iff_mul_self_le_one.1 (abs_le.2 ⟨by linarith, by linarith⟩)
      · exact abs_le_one_iff_mul_self_le_one.1 (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [Real.smoothTransition.one_of_one_le (by linarith)] at h1
    rw [← abs_mul, abs_of_nonpos hxy]
    linarith
  refine ⟨?_, ?_⟩
  · by_contra hc
    rw [not_or, not_le, not_le] at hc
    have := key hc.1 (by linarith)
    nlinarith [abs_nonneg x, abs_nonneg y]
  · by_contra hc
    rw [not_or, not_le, not_le] at hc
    have := key (by linarith) hc.1
    nlinarith [abs_nonneg x, abs_nonneg y]

/-- On an arc of the standard `∞`-smoothing, a point with `|x| < 1` has `1 / 4 ≤ |y|`, and a
point with `|y| < 1` has `1 / 4 ≤ |x|`. -/
theorem inftyArc_off_middle {x y : ℝ} (h : |x + y| = smoothAbs (y - x)) :
    (1 ≤ |x| ∨ 1 / 4 ≤ |y|) ∧ (1 ≤ |y| ∨ 1 / 4 ≤ |x|) := by
  have h' : |y - -x| = smoothAbs (-x + y) := by
    rw [sub_neg_eq_add, add_comm y x, neg_add_eq_sub]
    exact h
  simpa [abs_neg] using zeroArc_off_middle h'

/-- The hill is higher than `3 / 4` over the interval `[-1/4, 1/4]`. -/
theorem three_quarters_le_hill {x : ℝ} (hx : |x| ≤ 1 / 4) : 3 / 4 ≤ hill x := by
  have hx2 : x * x ≤ 1 / 16 := by
    have := abs_mul_abs_self x
    nlinarith [abs_nonneg x]
  have ha : expNegInvGlue (1 - x * x) = Real.exp (-(1 - x * x)⁻¹) := by
    rw [expNegInvGlue, if_neg (by linarith)]
  have hb : expNegInvGlue (1 - (1 - x * x)) ≤ Real.exp (-16) := by
    rw [show 1 - (1 - x * x) = x * x by ring]
    rcases eq_or_lt_of_le (mul_self_nonneg x) with h0 | h0
    · rw [← h0, expNegInvGlue.zero_of_nonpos le_rfl]
      exact (Real.exp_pos _).le
    · rw [expNegInvGlue, if_neg (not_le.2 h0)]
      have : 16 ≤ (x * x)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) h0]
        linarith
      exact Real.exp_le_exp.2 (by linarith)
  have ha' : 3 * Real.exp (-16) ≤ expNegInvGlue (1 - x * x) := by
    rw [ha]
    have h1 : (1 - x * x)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have h2 : Real.exp (-16) * Real.exp 14 ≤ Real.exp (-(1 - x * x)⁻¹) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 14 := by linarith [Real.add_one_le_exp (14 : ℝ)]
    nlinarith [Real.exp_pos (-16)]
  unfold hill Real.smoothTransition
  rw [le_div_iff₀ (Real.smoothTransition.pos_denom _)]
  linarith

end Skein.Bridge
