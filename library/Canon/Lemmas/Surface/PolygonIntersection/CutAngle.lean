/-
The angle under which a segment of the plane is seen, and its branch on the disc.
-/
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The angle at which a segment is seen

For `z` off the segment from `a` to `b` the argument of `(z - a) / (z - b)` is the continuous
angle at which the segment is seen from `z`.  Damped by a function that is `1` on the segment it
gives a continuous circle-valued function.  For three points it is additive off their convex hull,
and for a chord of the unit disc the corrected argument is continuous on the disc.
-/

open Set Topology Complex Real

noncomputable section

namespace Surface.PolygonIntersection

/-- The ratio whose argument is the angle at which the segment from `a` to `b` is seen. -/
def ratio (a b z : ℂ) : ℂ := (z - a) / (z - b)

theorem ratio_ne_zero {a b z : ℂ} (ha : z ≠ a) (hb : z ≠ b) : ratio a b z ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 ha) (sub_ne_zero.2 hb)

theorem mem_segment_of_ratio_nonpos {a b z : ℂ} (hb : z ≠ b) (hi : (ratio a b z).im = 0)
    (hr : (ratio a b z).re ≤ 0) : z ∈ segment ℝ a b := by
  set r : ℝ := (ratio a b z).re with hr'
  have e : z - a = (r : ℂ) * (z - b) := by
    have : ratio a b z = (r : ℂ) := Complex.ext (by simp [hr']) (by simpa using hi)
    rw [← this, ratio, div_mul_cancel₀ _ (sub_ne_zero.2 hb)]
  have h1 : (0 : ℝ) < 1 - r := by linarith
  refine ⟨1 / (1 - r), -r / (1 - r), by positivity, div_nonneg (by linarith) h1.le,
    by field_simp; ring, ?_⟩
  have h1' : (1 : ℂ) - r ≠ 0 := by exact_mod_cast h1.ne'
  simp only [Complex.real_smul]
  push_cast
  field_simp
  linear_combination -e

theorem ratio_mem_slitPlane {a b z : ℂ} (hb : z ≠ b) (h : z ∉ segment ℝ a b) :
    ratio a b z ∈ slitPlane := by
  by_contra hs
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
  exact h (mem_segment_of_ratio_nonpos hb hs.2 hs.1)

/-- The exponential of the argument is the direction. -/
theorem continuousAt_exp_arg {w : ℂ} (hw : w ≠ 0) :
    ContinuousAt (fun u => Circle.exp (arg u)) w := by
  refine (IsInducing.continuousAt_iff (g := ((↑) : Circle → ℂ)) ⟨rfl⟩).2 ?_
  have h : (fun u : ℂ => (Circle.exp (arg u) : ℂ)) =ᶠ[𝓝 w] fun u => u / ‖u‖ := by
    filter_upwards [isOpen_ne.mem_nhds hw] with u hu
    rw [Circle.coe_exp, eq_div_iff (by exact_mod_cast norm_ne_zero_iff.2 hu), mul_comm,
      norm_mul_exp_arg_mul_I]
  exact (continuousAt_id.div (continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))).congr h.symm

theorem tendsto_sub_one_mul_arg {A : Type*} [TopologicalSpace A] {c : A → ℝ} {w : A → ℂ}
    (hc : Continuous c) {p : A} (h1 : c p = 1) :
    Filter.Tendsto (fun q => (c q - 1) * arg (w q)) (𝓝 p) (𝓝 0) := by
  have h0 : Filter.Tendsto (fun q => |c q - 1| * π) (𝓝 p) (𝓝 0) := by
    have h := ((hc.sub continuous_const).abs.mul continuous_const).tendsto p (f := fun q => |c q - 1| * π)
    simpa [h1] using h
  refine squeeze_zero_norm (fun q => ?_) h0
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (abs_nonneg _)

/-- The damped angle gives a continuous circle-valued function if the damping is `1` on the
segment. -/
theorem continuous_exp_mul_arg {A : Type*} [TopologicalSpace A] {a b z : A → ℂ} {c : A → ℝ}
    (hac : Continuous a) (hbc : Continuous b) (hzc : Continuous z) (hc : Continuous c)
    (ha : ∀ p, z p ≠ a p) (hb : ∀ p, z p ≠ b p)
    (h : ∀ p, z p ∈ segment ℝ (a p) (b p) → c p = 1) :
    Continuous fun p => Circle.exp (c p * arg (ratio (a p) (b p) (z p))) := by
  have hr : Continuous fun p => ratio (a p) (b p) (z p) :=
    (hzc.sub hac).div (hzc.sub hbc) fun p => sub_ne_zero.2 (hb p)
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : z p ∈ segment ℝ (a p) (b p)
  · have e : (fun q => Circle.exp (c q * arg (ratio (a q) (b q) (z q)))) = fun q =>
        Circle.exp (arg (ratio (a q) (b q) (z q))) *
          Circle.exp ((c q - 1) * arg (ratio (a q) (b q) (z q))) :=
      funext fun q => by rw [← Circle.exp_add]; ring_nf
    rw [e]
    refine ((continuousAt_exp_arg (ratio_ne_zero (ha p) (hb p))).comp
      (f := fun q => ratio (a q) (b q) (z q)) hr.continuousAt).mul
      (Circle.exp.continuous.continuousAt.comp (f := fun q => (c q - 1) * arg (ratio (a q) (b q) (z q))) ?_)
    rw [ContinuousAt, h p hp, sub_self, zero_mul]
    exact tendsto_sub_one_mul_arg hc (h p hp)
  · exact Circle.exp.continuous.continuousAt.comp (hc.continuousAt.mul
      ((continuousAt_arg (ratio_mem_slitPlane (hb p) hp)).comp
        (f := fun q => ratio (a q) (b q) (z q)) hr.continuousAt))

/-- The open disc with any points of the circle added is convex. -/
theorem convex_ball_union {s : Set ℂ} (hs : s ⊆ Metric.closedBall 0 1) :
    Convex ℝ (Metric.ball (0 : ℂ) 1 ∪ s) := by
  intro x hx y hy a b ha hb hab
  have hle : ∀ w ∈ Metric.ball (0 : ℂ) 1 ∪ s, ‖w‖ ≤ 1 := fun w hw => hw.elim
    (fun h => (mem_ball_zero_iff.1 h).le) fun h => mem_closedBall_zero_iff.1 (hs h)
  rcases ha.eq_or_lt' with rfl | ha'
  · rw [show b = 1 by linarith]; simpa using hy
  rcases hb.eq_or_lt' with rfl | hb'
  · rw [show a = 1 by linarith]; simpa using hx
  rcases eq_or_ne x y with rfl | hne
  · rwa [← add_smul, hab, one_smul]
  exact Or.inl (mem_ball_zero_iff.2 (norm_combo_lt_of_ne (hle x hx) (hle y hy) hne ha' hb' hab))

/-- A point of the circle in the convex hull of points of the disc is one of them. -/
theorem mem_of_mem_convexHull_of_norm_eq_one {s : Set ℂ} (hs : s ⊆ Metric.closedBall 0 1)
    {z : ℂ} (hz : z ∈ convexHull ℝ s) (h1 : ‖z‖ = 1) : z ∈ s :=
  (convexHull_min subset_union_right (convex_ball_union hs) hz).resolve_left fun h =>
    ((mem_ball_zero_iff.1 h).trans_eq h1.symm).false

theorem mem_or_mem_of_mem_segment_of_norm_eq_one {a b z : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hz : z ∈ segment ℝ a b) (h1 : ‖z‖ = 1) : z = a ∨ z = b := by
  rw [← convexHull_pair] at hz
  exact mem_of_mem_convexHull_of_norm_eq_one (by
    rintro w (rfl | rfl)
    · exact mem_closedBall_zero_iff.2 ha
    · exact mem_closedBall_zero_iff.2 hb) hz h1

/-- The exponentials of the arguments multiply. -/
theorem exp_arg_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Circle.exp (arg (x * y)) = Circle.exp (arg x) * Circle.exp (arg y) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    ((arg_mul_coe_angle hx hy).trans (Real.Angle.coe_add _ _).symm)
  rw [← Circle.exp_add]
  exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩

theorem exp_arg_ratio_mul {a b c z : ℂ} (ha : z ≠ a) (hb : z ≠ b) (hc : z ≠ c) :
    Circle.exp (arg (ratio a c z)) =
      Circle.exp (arg (ratio a b z)) * Circle.exp (arg (ratio b c z)) := by
  rw [← exp_arg_mul (ratio_ne_zero ha hb) (ratio_ne_zero hb hc)]
  have h := sub_ne_zero.2 hb
  simp only [ratio]
  rw [div_mul_div_cancel₀ h]

/-- Off the convex hull of three points the angles add. -/
theorem arg_ratio_add {a b c z : ℂ} (h : z ∉ convexHull ℝ ({a, b, c} : Set ℂ)) :
    arg (ratio a c z) = arg (ratio a b z) + arg (ratio b c z) := by
  obtain ⟨f, u, hlo, hhi⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ ({a, b, c} : Set ℂ))
    ((Set.toFinite {a, b, c}).isCompact_convexHull (𝕜 := ℝ)).isClosed h
  set ω : ℂ := -((f 1 : ℂ) - I * (f I : ℂ)) with hω
  have hf : ∀ w : ℂ, f w = w.re * f 1 + w.im * f I := fun w => by
    have e : w = w.re • (1 : ℂ) + w.im • I := by simp [Complex.real_smul, Complex.re_add_im]
    rw [congrArg f e, map_add, map_smul, map_smul]
    rfl
  have hre : ∀ w ∈ ({a, b, c} : Set ℂ), 0 < (ω * (z - w)).re := fun w hw => by
    have h1 := hhi w (subset_convexHull ℝ _ hw)
    rw [hf] at h1 hlo
    simp [hω]
    linarith
  have key : ∀ p ∈ ({a, b, c} : Set ℂ), ∀ q ∈ ({a, b, c} : Set ℂ),
      arg (ratio p q z) = arg (ω * (z - p)) - arg (ω * (z - q)) := fun p hp q hq => by
    have hp0 : ω * (z - p) ≠ 0 := fun e => (hre p hp).ne' (by simp [e])
    have hq0 : ω * (z - q) ≠ 0 := fun e => (hre q hq).ne' (by simp [e])
    have e : ratio p q z = ω * (z - p) / (ω * (z - q)) := by
      rw [ratio, mul_div_mul_left _ _ (left_ne_zero_of_mul hp0)]
    have h1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre p hp)))
    have h2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre q hq)))
    rw [← arg_coe_angle_toReal_eq_arg (ratio p q z), e, arg_div_coe_angle hp0 hq0,
      ← Real.Angle.coe_sub, Real.Angle.toReal_coe_eq_self_iff]
    exact ⟨by linarith, by linarith⟩
  rw [key a (by simp) c (by simp), key a (by simp) b (by simp), key b (by simp) c (by simp)]
  ring

/-- `1` on one side of the line through `a` and `b`. -/
def side (a b z : ℂ) : ℝ := if (ratio a b z).im < 0 then 1 else 0

/-- The ratio is never a positive number inside the disc if the segment is a chord. -/
theorem ratio_not_nonneg {a b z : ℂ} (hab : a ≠ b) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hz : ‖z‖ ≤ 1)
    (hza : z ≠ a) (hzb : z ≠ b) : ¬((ratio a b z).im = 0 ∧ 0 ≤ (ratio a b z).re) := by
  rintro ⟨hi, hr⟩
  set r : ℝ := (ratio a b z).re with hr'
  have hrr : ratio a b z = (r : ℂ) := Complex.ext (by simp [hr']) (by simpa using hi)
  have e : z - a = (r : ℂ) * (z - b) := by
    rw [← hrr, ratio, div_mul_cancel₀ _ (sub_ne_zero.2 hzb)]
  have hr0 : 0 < r := hr.lt_of_ne fun e0 => hza (sub_eq_zero.1 (by rw [e, ← e0]; simp))
  rcases lt_trichotomy r 1 with h | h | h
  · have : a = (1 - r) • z + r • b := by
      simp only [Complex.real_smul]; push_cast; linear_combination -e
    have hlt := norm_combo_lt_of_ne hz hb.le hzb (sub_pos.2 h) hr0 (sub_add_cancel 1 r)
    rw [← this, ha] at hlt
    exact hlt.false
  · rw [h, Complex.ofReal_one, one_mul] at e
    exact hab (sub_right_injective e)
  · have h1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have : b = (1 - 1 / r) • z + (1 / r) • a := by
      simp only [Complex.real_smul]; push_cast; field_simp; linear_combination e
    have hr1 : 1 / r < 1 := (div_lt_one hr0).2 h
    have hlt := norm_combo_lt_of_ne hz ha.le hza (sub_pos.2 hr1) (by positivity)
      (sub_add_cancel 1 (1 / r))
    rw [← this, hb] at hlt
    exact hlt.false

theorem arg_add_side {r : ℂ} (h : ¬(r.im = 0 ∧ 0 ≤ r.re)) :
    arg r + 2 * π * (if r.im < 0 then 1 else 0) = arg (-r) + π := by
  rcases lt_trichotomy r.im 0 with hi | hi | hi
  · rw [if_pos hi, arg_neg_eq_arg_add_pi_of_im_neg hi]; ring
  · rw [if_neg hi.not_lt]
    have hre : r.re < 0 := not_le.1 fun h' => h ⟨hi, h'⟩
    rw [arg_eq_pi_iff.2 ⟨hre, hi⟩,
      arg_eq_zero_iff.2 ⟨by rw [Complex.neg_re]; linarith, by rw [Complex.neg_im, hi, neg_zero]⟩]
    ring
  · rw [if_neg hi.not_gt, arg_neg_eq_arg_sub_pi_of_im_pos hi]; ring

theorem neg_mem_slitPlane {r : ℂ} (h : ¬(r.im = 0 ∧ 0 ≤ r.re)) : -r ∈ slitPlane := by
  rw [mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_ne_zero, neg_pos]
  by_cases hi : r.im = 0
  · exact Or.inl (not_le.1 fun h' => h ⟨hi, h'⟩)
  · exact Or.inr hi

/-- On the disc the angle of a chord, corrected by the side and damped, is continuous. -/
theorem continuous_mul_arg_add_side {A : Type*} [TopologicalSpace A] {a b : ℂ} {z : A → ℂ}
    {c : A → ℝ} (hab : a ≠ b) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hzc : Continuous z) (hc : Continuous c)
    (hz : ∀ p, ‖z p‖ ≤ 1) (hza : ∀ p, z p ≠ a) (hzb : ∀ p, z p ≠ b)
    (h : ∀ p, z p ∈ segment ℝ a b → c p = 1) :
    Continuous fun p => c p * arg (ratio a b (z p)) + 2 * π * side a b (z p) := by
  have hn := fun p => ratio_not_nonneg hab ha hb (hz p) (hza p) (hzb p)
  have hr : Continuous fun p => ratio a b (z p) :=
    (hzc.sub continuous_const).div (hzc.sub continuous_const) fun p => sub_ne_zero.2 (hzb p)
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : z p ∈ segment ℝ a b
  · have e : (fun q => c q * arg (ratio a b (z q)) + 2 * π * side a b (z q)) = fun q =>
        (arg (-ratio a b (z q)) + π) + (c q - 1) * arg (ratio a b (z q)) :=
      funext fun q => by rw [← arg_add_side (hn q), side]; ring
    rw [e]
    refine (((continuousAt_arg (neg_mem_slitPlane (hn p))).comp
      (f := fun q => -ratio a b (z q)) hr.neg.continuousAt).add continuousAt_const).add ?_
    rw [ContinuousAt, h p hp, sub_self, zero_mul]
    exact tendsto_sub_one_mul_arg hc (h p hp)
  · have hs := ratio_mem_slitPlane (hzb p) hp
    refine (hc.continuousAt.mul ((continuousAt_arg hs).comp
      (f := fun q => ratio a b (z q)) hr.continuousAt)).add ?_
    have him : (ratio a b (z p)).im ≠ 0 := fun h0 => by
      rcases mem_slitPlane_iff.1 hs with h1 | h1
      · exact hn p ⟨h0, h1.le⟩
      · exact h1 h0
    have hev : (fun q => side a b (z q)) =ᶠ[𝓝 p] fun _ => side a b (z p) := by
      have hcont : Continuous fun q => (ratio a b (z q)).im := Complex.continuous_im.comp hr
      rcases lt_or_gt_of_ne him with h1 | h1
      · filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds h1] with q hq
        rw [side, side, if_pos hq, if_pos h1]
      · filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds h1] with q hq
        rw [side, side, if_neg hq.not_gt, if_neg h1.not_gt]
    exact continuousAt_const.mul (continuousAt_const.congr hev.symm)

end Surface.PolygonIntersection
