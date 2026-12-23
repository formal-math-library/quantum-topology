/-
The regions on the two sides of the imaginary axis in the picture of the multiplication tangle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
# The two sides of the imaginary axis in the unit disc with two discs removed

The picture of the multiplication `1`-tangle has two discs of radius `1 / 4` about the points
`i / 2` and `-i / 2` inside the unit disc, and strings on the imaginary axis.  This file has the
plane geometry of that picture, with no reference to tangles.

* `PlanarCurve.axisPt y` is the point `y i` of the imaginary axis and `PlanarCurve.xy x y` is
  the point `x + y i`.
* `PlanarCurve.mulSide ε` is the part of the open unit disc outside the two discs on the side
  `0 < ε re z` of the imaginary axis.  The sides `ε = 1` and `ε = -1` are connected
  (`isPreconnected_mulSide_one`, `isPreconnected_mulSide_neg_one`): a point of the right side
  is joined to the real axis by a horizontal segment followed by an arc of a circle about the
  origin, and the left side is the mirror image of the right one.
* The left halves of the unit circle and of the circles of the two discs lie in the closure of
  the left side (`mem_closure_left_outer`, `mem_closure_left_inner`), and the left half of a
  circle about a point of the imaginary axis is connected (`isPreconnected_leftHalf`).
* `connectedComponentIn_eq_inter_of_isPreconnected`: the trace of one of two disjoint open
  sets that cover a set is a connected component of it as soon as it is connected.
-/

open Set Metric Complex

noncomputable section

namespace PlanarCurve

/-- A set split by two disjoint open sets: when the trace of the first is preconnected, it is
the connected component of each of its points. -/
theorem connectedComponentIn_eq_inter_of_isPreconnected {C U V : Set ℂ} (hC : C ⊆ U ∪ V)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) (hp : IsPreconnected (C ∩ U)) {x : ℂ}
    (hx : x ∈ C ∩ U) : connectedComponentIn C x = C ∩ U := by
  refine Subset.antisymm (subset_inter (connectedComponentIn_subset C x) ?_)
    (hp.subset_connectedComponentIn hx inter_subset_left)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hUV
    ((connectedComponentIn_subset C x).trans hC) ⟨x, mem_connectedComponentIn hx.1, hx.2⟩

/-- The point `y i` of the imaginary axis. -/
noncomputable def axisPt (y : ℝ) : ℂ := (y : ℂ) * I

/-- The real part of `axisPt y` is `0`. -/
theorem axisPt_re (y : ℝ) : (axisPt y).re = 0 := by simp [axisPt]

/-- The imaginary part of `axisPt y` is `y`. -/
theorem axisPt_im (y : ℝ) : (axisPt y).im = y := by simp [axisPt]

/-- The map `axisPt` is injective. -/
theorem axisPt_injective : Function.Injective axisPt := fun x y h => by
  simpa [axisPt_im] using congrArg Complex.im h

/-- The norm of `axisPt y` is `|y|`. -/
theorem norm_axisPt (y : ℝ) : ‖axisPt y‖ = |y| := by simp [axisPt]

/-- A complex number with real part `0` is the point `axisPt` of its imaginary part. -/
theorem eq_axisPt {z : ℂ} (h : z.re = 0) : z = axisPt z.im :=
  Complex.ext (by simp [axisPt, h]) (by simp [axisPt])

/-- The distance between `axisPt x` and `axisPt y` is `|x - y|`. -/
theorem dist_axisPt (x y : ℝ) : dist (axisPt x) (axisPt y) = |x - y| := by
  rw [dist_eq_norm, axisPt, axisPt, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The difference of two points of the imaginary axis is the point of the difference. -/
theorem axisPt_sub (x y : ℝ) : axisPt x - axisPt y = axisPt (x - y) := by
  simp [axisPt, sub_mul]

/-- A real multiple of `axisPt x` is `axisPt (r * x)`. -/
theorem ofReal_mul_axisPt (r x : ℝ) : (r : ℂ) * axisPt x = axisPt (r * x) := by
  simp [axisPt, mul_assoc]

/-- The real part of the conjugate of `axisPt u` times `axisPt v` is `u * v`. -/
theorem conj_axisPt_mul_re (u v : ℝ) : (starRingEnd ℂ (axisPt u) * axisPt v).re = u * v := by
  simp [axisPt]

/-- A point `z` is at distance more than `1 / 4` from `axisPt c` exactly when `1 / 16 < z.re ^ 2 +
(z.im - c) ^ 2`. -/
theorem lt_dist_axisPt_iff (z : ℂ) (c : ℝ) :
    1 / 4 < dist z (axisPt c) ↔ 1 / 16 < z.re ^ 2 + (z.im - c) ^ 2 := by
  rw [dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.lt_sqrt (by norm_num)]
  simp [axisPt]
  norm_num

/-- A complex number has norm less than `1` exactly when the sum of the squares of its real and
imaginary parts is less than `1`. -/
theorem norm_lt_one_iff (z : ℂ) : ‖z‖ < 1 ↔ z.re ^ 2 + z.im ^ 2 < 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' one_pos, one_pow]

/-- The part of the open unit disc outside the closed discs of radius `1 / 4` about `i / 2` and
`-i / 2`, on the side `0 < ε re z` of the imaginary axis. -/
def mulSide (ε : ℝ) : Set ℂ :=
  {z | z.re ^ 2 + z.im ^ 2 < 1 ∧ 0 < ε * z.re ∧ 1 / 16 < z.re ^ 2 + (z.im - 1 / 2) ^ 2 ∧
    1 / 16 < z.re ^ 2 + (z.im - -1 / 2) ^ 2}

/-- The point `x + y i`. -/
noncomputable def xy (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

/-- The real part of `xy x y` is `x`. -/
theorem xy_re (x y : ℝ) : (xy x y).re = x := by simp [xy]

/-- The imaginary part of `xy x y` is `y`. -/
theorem xy_im (x y : ℝ) : (xy x y).im = y := by simp [xy]

/-- Every complex number `z` is `xy z.re z.im`. -/
theorem xy_re_im (z : ℂ) : xy z.re z.im = z := Complex.re_add_im z

/-- The map `t ↦ xy (f t) (g t)` is continuous when `f` and `g` are. -/
theorem continuous_xy {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => xy (f t) (g t) :=
  (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)

/-- The point `xy x y` lies in `mulSide 1` exactly when it lies in the open unit disc, `0 < x`, and
it lies outside the closed discs of radius `1 / 4` about `i / 2` and `-i / 2`. -/
theorem mem_mulSide_one_xy (x y : ℝ) :
    xy x y ∈ mulSide 1 ↔ x ^ 2 + y ^ 2 < 1 ∧ 0 < x ∧ 1 / 16 < x ^ 2 + (y - 1 / 2) ^ 2 ∧
      1 / 16 < x ^ 2 + (y - -1 / 2) ^ 2 := by
  simp only [mulSide, mem_ofPred_eq, xy_re, xy_im, one_mul]

/-- For `y` strictly between `-ρ` and `ρ`, the square root of `ρ ^ 2 - y ^ 2` is positive and its
square is `ρ ^ 2 - y ^ 2`. -/
theorem sqrt_sq_sub {ρ y : ℝ} (hy : y ∈ Ioo (-ρ) ρ) :
    Real.sqrt (ρ ^ 2 - y ^ 2) ^ 2 = ρ ^ 2 - y ^ 2 ∧ 0 < Real.sqrt (ρ ^ 2 - y ^ 2) := by
  have h : 0 < ρ ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
  exact ⟨Real.sq_sqrt h.le, Real.sqrt_pos.2 h⟩

/-- The horizontal segment from a point of the right region to the circle of radius `ρ`. -/
theorem seg_subset_mulSide {z : ℂ} (hz : z ∈ mulSide 1) {ρ : ℝ} (hρ1 : ρ < 1)
    (himρ : z.im ∈ Ioo (-ρ) ρ) :
    (fun x => xy x z.im) '' Icc z.re (Real.sqrt (ρ ^ 2 - z.im ^ 2)) ⊆ mulSide 1 := by
  rintro w ⟨x, hx, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := hz
  rw [one_mul] at h2
  rw [mem_mulSide_one_xy]
  obtain ⟨e1, e2⟩ := sqrt_sq_sub himρ
  have hx0 : 0 < x := lt_of_lt_of_le h2 hx.1
  have hx2 : x ^ 2 ≤ ρ ^ 2 - z.im ^ 2 := by nlinarith [hx.2]
  have hx3 : z.re ^ 2 ≤ x ^ 2 := by nlinarith [hx.1]
  have hρ0 : 0 < ρ := by linarith [himρ.1, himρ.2]
  exact ⟨by nlinarith, hx0, by linarith, by linarith⟩

/-- The right half of the circle of radius `ρ`, for `3 / 4 < ρ < 1`. -/
theorem arc_subset_mulSide {ρ : ℝ} (hρ34 : 3 / 4 < ρ) (hρ1 : ρ < 1) :
    (fun y => xy (Real.sqrt (ρ ^ 2 - y ^ 2)) y) '' Ioo (-ρ) ρ ⊆ mulSide 1 := by
  rintro w ⟨y, hy, rfl⟩
  rw [mem_mulSide_one_xy]
  obtain ⟨e1, e2⟩ := sqrt_sq_sub hy
  exact ⟨by nlinarith, e2, by nlinarith [hy.1, hy.2], by nlinarith [hy.1, hy.2]⟩

/-- The open unit interval of the real axis. -/
theorem ray_subset_mulSide : (fun x => xy x 0) '' Ioo (0 : ℝ) 1 ⊆ mulSide 1 := by
  rintro w ⟨x, hx, rfl⟩
  rw [mem_mulSide_one_xy]
  exact ⟨by nlinarith [hx.1, hx.2], hx.1, by nlinarith [hx.1], by nlinarith [hx.1]⟩

/-- A point of the open unit disc lies in the open disc of some radius `ρ` with `3 / 4 < ρ < 1`, and
its imaginary part lies strictly between `-ρ` and `ρ`. -/
theorem exists_radius {z : ℂ} (h1 : z.re ^ 2 + z.im ^ 2 < 1) :
    ∃ ρ : ℝ, 3 / 4 < ρ ∧ ρ < 1 ∧ z.re ^ 2 + z.im ^ 2 < ρ ^ 2 ∧ z.im ∈ Ioo (-ρ) ρ := by
  have hn0 : 0 ≤ Real.sqrt (z.re ^ 2 + z.im ^ 2) := Real.sqrt_nonneg _
  have hn2 : Real.sqrt (z.re ^ 2 + z.im ^ 2) ^ 2 = z.re ^ 2 + z.im ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hn1 : Real.sqrt (z.re ^ 2 + z.im ^ 2) < 1 := by nlinarith
  have hm : max (Real.sqrt (z.re ^ 2 + z.im ^ 2)) (3 / 4) < 1 := max_lt hn1 (by norm_num)
  have hl := le_max_left (Real.sqrt (z.re ^ 2 + z.im ^ 2)) (3 / 4)
  have hr := le_max_right (Real.sqrt (z.re ^ 2 + z.im ^ 2)) (3 / 4)
  have ha : |z.im| ≤ Real.sqrt (z.re ^ 2 + z.im ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg z.re])
  refine ⟨(max (Real.sqrt (z.re ^ 2 + z.im ^ 2)) (3 / 4) + 1) / 2, by linarith, by linarith,
    by nlinarith, abs_lt.1 (by linarith)⟩

/-- The region to the right of the imaginary axis is connected: a point of it is joined to the
real axis by a horizontal segment followed by a circle about the origin. -/
theorem isPreconnected_mulSide_one : IsPreconnected (mulSide 1) := by
  refine isPreconnected_of_forall (xy (1 / 2) 0) fun z hz => ?_
  obtain ⟨ρ, hρ34, hρ1, hzρ, himρ⟩ := exists_radius hz.1
  have h2 : 0 < z.re := by simpa using hz.2.1
  have hle : z.re ≤ Real.sqrt (ρ ^ 2 - z.im ^ 2) := (Real.le_sqrt' h2).2 (by linarith)
  have hsegc : IsPreconnected ((fun x => xy x z.im) '' Icc z.re (Real.sqrt (ρ ^ 2 - z.im ^ 2))) :=
    isPreconnected_Icc.image _ (continuous_xy continuous_id continuous_const).continuousOn
  have harcc : IsPreconnected ((fun y => xy (Real.sqrt (ρ ^ 2 - y ^ 2)) y) '' Ioo (-ρ) ρ) :=
    isPreconnected_Ioo.image _ (continuous_xy (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_id.pow 2))) continuous_id).continuousOn
  have hrayc : IsPreconnected ((fun x => xy x 0) '' Ioo (0 : ℝ) 1) :=
    isPreconnected_Ioo.image _ (continuous_xy continuous_id continuous_const).continuousOn
  have hmid : xy (Real.sqrt (ρ ^ 2 - z.im ^ 2)) z.im ∈
      (fun y => xy (Real.sqrt (ρ ^ 2 - y ^ 2)) y) '' Ioo (-ρ) ρ := ⟨z.im, himρ, rfl⟩
  have hρ : xy ρ 0 ∈ (fun y => xy (Real.sqrt (ρ ^ 2 - y ^ 2)) y) '' Ioo (-ρ) ρ := by
    refine ⟨0, ⟨by linarith, by linarith⟩, ?_⟩
    show xy (Real.sqrt (ρ ^ 2 - 0 ^ 2)) 0 = xy ρ 0
    rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq (by linarith)]
  have hz' : z ∈ (fun x => xy x z.im) '' Icc z.re (Real.sqrt (ρ ^ 2 - z.im ^ 2)) :=
    ⟨z.re, ⟨le_rfl, hle⟩, xy_re_im z⟩
  exact ⟨_, union_subset (union_subset (seg_subset_mulSide hz hρ1 himρ)
      (arc_subset_mulSide hρ34 hρ1)) ray_subset_mulSide,
    Or.inr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, Or.inl (Or.inl hz'),
    IsPreconnected.union (xy ρ 0) (Or.inr hρ) ⟨ρ, ⟨by linarith, hρ1⟩, rfl⟩
      (IsPreconnected.union _ ⟨_, ⟨hle, le_rfl⟩, rfl⟩ hmid hsegc harcc) hrayc⟩

/-- The set `mulSide (-1)` is the image of `mulSide 1` under the reflection `z ↦ -conj z` in the
imaginary axis. -/
theorem mulSide_neg_one : mulSide (-1) = (fun z => -(starRingEnd ℂ) z) '' mulSide 1 := by
  ext z
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨-(starRingEnd ℂ) z, ⟨?_, ?_, ?_, ?_⟩, by simp⟩ <;> simp <;> linarith
  · rintro ⟨w, ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

/-- The region to the left of the imaginary axis is connected: it is the mirror image of the
region to the right. -/
theorem isPreconnected_mulSide_neg_one : IsPreconnected (mulSide (-1)) := by
  rw [mulSide_neg_one]
  exact isPreconnected_mulSide_one.image _ (Complex.continuous_conj.neg).continuousOn

/-- The open right half-plane and the open left half-plane are disjoint. -/
theorem disjoint_pos_neg : Disjoint {z : ℂ | 0 < z.re} {z | z.re < 0} :=
  Set.disjoint_left.2 fun z (h1 : 0 < z.re) (h2 : z.re < 0) => lt_asymm h1 h2

/-- A point of `mulSide (-1)` does not lie in `mulSide 1`. -/
theorem notMem_mulSide_one {x : ℂ} (hx : x ∈ mulSide (-1)) : x ∉ mulSide 1 := fun h => by
  have h1 := h.2.1
  have h2 := hx.2.1
  linarith

/-- The left half of the unit circle lies in the closure of the left region. -/
theorem mem_closure_left_outer {w : ℂ} (hw : w.re ^ 2 + w.im ^ 2 = 1) (hre : w.re < 0) :
    w ∈ closure (mulSide (-1)) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ0, hδε, hδ8⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ ≤ 1 / 16 :=
    ⟨min ε (1 / 8) / 2, by positivity, by linarith [min_le_left ε (1 / 8)],
      by linarith [min_le_right ε (1 / 8)]⟩
  have hv : w.im ≤ 1 ∧ -1 ≤ w.im := by constructor <;> nlinarith [sq_nonneg w.re]
  have ht0 : 0 ≤ 1 - δ := by linarith
  have h16 : (1 - δ) ^ 2 * (w.re ^ 2 + w.im ^ 2) = (1 - δ) ^ 2 := by rw [hw, mul_one]
  have hδδ : δ * δ ≤ δ * (1 / 16) := mul_le_mul_of_nonneg_left hδ8 hδ0.le
  have hm1 := mul_le_mul_of_nonneg_left hv.1 ht0
  have hm2 := mul_le_mul_of_nonneg_left hv.2 ht0
  refine ⟨((1 - δ : ℝ) : ℂ) * w, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    nlinarith
  · simp only [Complex.re_ofReal_mul]
    nlinarith
  · simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    nlinarith
  · simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    nlinarith
  · have hn : ‖w‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hw, Real.sqrt_one]
    have : w - ((1 - δ : ℝ) : ℂ) * w = (δ : ℂ) * w := by push_cast; ring
    rw [dist_eq_norm, this, norm_mul, hn, mul_one, Complex.norm_of_nonneg hδ0.le]
    exact hδε

/-- The left half of the circle of the internal disc about `c i`, `c = ± 1 / 2`, lies in the
closure of the left region. -/
theorem mem_closure_left_inner {c : ℝ} (hc : c = 1 / 2 ∨ c = -1 / 2) {w : ℂ}
    (hw : w.re ^ 2 + (w.im - c) ^ 2 = 1 / 16) (hre : w.re < 0) :
    w ∈ closure (mulSide (-1)) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ0, hδε, hδ8⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 4 * ε ∧ δ ≤ 1 / 4 :=
    ⟨min ε (1 / 2) / 2, by positivity, by linarith [min_le_left ε (1 / 2)],
      by linarith [min_le_right ε (1 / 2)]⟩
  have hp : w.im - c ≤ 1 / 4 ∧ -(1 / 4) ≤ w.im - c := by
    constructor <;> nlinarith [sq_nonneg w.re]
  have hs0 : 0 ≤ 1 + δ := by linarith
  have h16 : (1 + δ) ^ 2 * (w.re ^ 2 + (w.im - c) ^ 2) = (1 + δ) ^ 2 * (1 / 16) := by rw [hw]
  have hδδ : δ * δ ≤ δ * (1 / 4) := mul_le_mul_of_nonneg_left hδ8 hδ0.le
  have hm1 := mul_le_mul_of_nonneg_left hp.1 hs0
  have hm2 := mul_le_mul_of_nonneg_left hp.2 hs0
  refine ⟨axisPt c + ((1 + δ : ℝ) : ℂ) * (w - axisPt c), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.sub_re, Complex.sub_im, axisPt_re, axisPt_im, sub_zero, zero_add]
    rcases hc with rfl | rfl <;> nlinarith
  · simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, axisPt_re, sub_zero,
      zero_add]
    nlinarith
  · simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.sub_re, Complex.sub_im, axisPt_re, axisPt_im, sub_zero, zero_add]
    rcases hc with rfl | rfl <;> nlinarith
  · simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.sub_re, Complex.sub_im, axisPt_re, axisPt_im, sub_zero, zero_add]
    rcases hc with rfl | rfl <;> nlinarith
  · have hn : ‖w - axisPt c‖ = 1 / 4 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only [Complex.sub_re, Complex.sub_im, axisPt_re, axisPt_im, sub_zero]
      rw [hw, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have : w - (axisPt c + ((1 + δ : ℝ) : ℂ) * (w - axisPt c)) = -((δ : ℂ) * (w - axisPt c)) := by
      push_cast
      ring
    rw [dist_eq_norm, this, norm_neg, norm_mul, hn, Complex.norm_of_nonneg hδ0.le]
    linarith

/-- The point `-1 / 2` of the real axis lies in `mulSide (-1)`. -/
theorem xy_mem_mulSide_neg_one : xy (-(1 / 2)) 0 ∈ mulSide (-1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [xy_re, xy_im] <;> norm_num

/-- The point `axisPt 1` is `I`. -/
theorem axisPt_one : axisPt 1 = I := by simp [axisPt]

/-- The point `axisPt (-1)` is `-I`. -/
theorem axisPt_neg_one : axisPt (-1) = -I := by simp [axisPt]

/-- The left half of the circle of radius `r` about the point `c i` is connected. -/
theorem isPreconnected_leftHalf (c : ℝ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected {z : ℂ | z.re ^ 2 + (z.im - c) ^ 2 = r ^ 2 ∧ z.re < 0} := by
  have h : {z : ℂ | z.re ^ 2 + (z.im - c) ^ 2 = r ^ 2 ∧ z.re < 0} =
      (fun y => xy (-Real.sqrt (r ^ 2 - y ^ 2)) (c + y)) '' Ioo (-r) r := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have habs : |z.im - c| < r := abs_lt_of_sq_lt_sq (by nlinarith [sq_pos_of_neg h2]) hr.le
      have hs : Real.sqrt (r ^ 2 - (z.im - c) ^ 2) = -z.re := by
        rw [show r ^ 2 - (z.im - c) ^ 2 = (-z.re) ^ 2 by linarith [neg_sq z.re]]
        exact Real.sqrt_sq (by linarith)
      refine ⟨z.im - c, abs_lt.1 habs, ?_⟩
      show xy (-Real.sqrt (r ^ 2 - (z.im - c) ^ 2)) (c + (z.im - c)) = z
      rw [hs, neg_neg, add_sub_cancel, xy_re_im]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨e1, e2⟩ := sqrt_sq_sub hy
      refine ⟨?_, ?_⟩
      · simp only [xy_re, xy_im]
        rw [neg_sq, e1]
        ring
      · simp only [xy_re]
        linarith
  rw [h]
  exact isPreconnected_Ioo.image _ (continuous_xy (Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_id.pow 2))).neg
    (continuous_const.add continuous_id)).continuousOn

/-- The point `axisPt y` is `y * I`. -/
theorem axisPt_eq (y : ℝ) : axisPt y = y * I := rfl

end PlanarCurve
