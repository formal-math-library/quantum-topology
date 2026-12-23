/-
Circles and arcs of circles in the plane, for the examples of planar networks.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
# Circles and arcs of circles in the plane

The curve `PlanarCurve.circleArc c ρ θ w` runs on the circle with centre `c` and radius `ρ`,
starting at the angle `θ`, with angular speed `w`: anticlockwise when `w > 0`, clockwise when
`w < 0`.  This file has what is needed to use it as a curve of a picture in the plane: it is
smooth and regular, it is injective on `[0, 1]` when `|w| < 2π` and on `[0, 1)` when
`|w| ≤ 2π`, it has period `1` and fills the circle when `|w| = 2π`, and the points just to its
left and just to its right lie on the two sides of the circle.  It also has the topology of
the two sides of a circle: connected components of a complement that start inside stay inside,
and the outside is connected.
-/

open Set Metric Filter Topology Complex
open scoped ContDiff Real

noncomputable section

namespace PlanarCurve

/-- The curve on the circle with centre `c` and radius `ρ` that starts at the angle `θ` and
turns with angular speed `w`. -/
def circleArc (c : ℂ) (ρ θ w : ℝ) (t : ℝ) : ℂ :=
  c + ρ * exp (((θ + w * t : ℝ) : ℂ) * I)

variable {c : ℂ} {ρ θ w : ℝ}

/-- The velocity of the curve on a circle. -/
theorem hasDerivAt_circleArc (c : ℂ) (ρ θ w t : ℝ) :
    HasDerivAt (circleArc c ρ θ w) (ρ * (w * I) * exp (((θ + w * t : ℝ) : ℂ) * I)) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((θ + w * t : ℝ) : ℂ) * I) ((w : ℂ) * I) t := by
    have : HasDerivAt (fun t : ℝ => ((θ + w * t : ℝ) : ℂ)) ((w : ℂ)) t := by
      have h := ((hasDerivAt_id t).const_mul w).const_add θ
      simpa using h.ofReal_comp
    simpa using this.mul_const I
  have h2 := (h1.cexp.const_mul (ρ : ℂ)).const_add c
  have h3 : (ρ : ℂ) * (w * I) * exp (((θ + w * t : ℝ) : ℂ) * I) =
      ρ * (exp (((θ + w * t : ℝ) : ℂ) * I) * (w * I)) := by ring
  rw [h3]
  exact h2

/-- The velocity of the curve on a circle. -/
theorem deriv_circleArc (c : ℂ) (ρ θ w t : ℝ) :
    deriv (circleArc c ρ θ w) t = ρ * (w * I) * exp (((θ + w * t : ℝ) : ℂ) * I) :=
  (hasDerivAt_circleArc c ρ θ w t).deriv

/-- The curve on a circle is smooth. -/
theorem contDiff_circleArc (c : ℂ) (ρ θ w : ℝ) : ContDiff ℝ ∞ (circleArc c ρ θ w) := by
  unfold circleArc
  have h : ContDiff ℝ ∞ fun t : ℝ => ((θ + w * t : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  exact contDiff_const.add (contDiff_const.mul ((h.mul contDiff_const).cexp))

/-- The curve on a circle of nonzero radius with nonzero angular speed is regular. -/
theorem deriv_circleArc_ne_zero (c : ℂ) (θ : ℝ) (hρ : ρ ≠ 0) (hw : w ≠ 0) (t : ℝ) :
    deriv (circleArc c ρ θ w) t ≠ 0 := by
  rw [deriv_circleArc]
  exact mul_ne_zero
    (mul_ne_zero (ofReal_ne_zero.2 hρ) (mul_ne_zero (ofReal_ne_zero.2 hw) I_ne_zero))
    (exp_ne_zero _)

/-- The curve stays at distance `|ρ|` from the centre. -/
theorem norm_circleArc_sub (c : ℂ) (ρ θ w t : ℝ) : ‖circleArc c ρ θ w t - c‖ = |ρ| := by
  rw [circleArc, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_eq_abs]

/-- With angular speed `2π` the curve has period `1`. -/
theorem circleArc_periodic (c : ℂ) (ρ θ : ℝ) : Function.Periodic (circleArc c ρ θ (2 * π)) 1 := by
  intro t
  unfold circleArc
  have : (((θ + 2 * π * (t + 1) : ℝ) : ℂ) * I) = ((θ + 2 * π * t : ℝ) : ℂ) * I + 2 * π * I := by
    push_cast; ring
  rw [this, exp_add, exp_two_pi_mul_I, mul_one]

/-- With angular speed `-2π` the curve has period `1`. -/
theorem circleArc_periodic_neg (c : ℂ) (ρ θ : ℝ) :
    Function.Periodic (circleArc c ρ θ (-(2 * π))) 1 := by
  intro t
  unfold circleArc
  have : (((θ + -(2 * π) * (t + 1) : ℝ) : ℂ) * I) =
      ((θ + -(2 * π) * t : ℝ) : ℂ) * I - 2 * π * I := by
    push_cast; ring
  rw [this, exp_sub, exp_two_pi_mul_I, div_one]

/-- Two parameters with the same point on the circle differ by a multiple of the period. -/
theorem circleArc_eq_iff (c : ℂ) (θ : ℝ) (hρ : ρ ≠ 0) {s t : ℝ} :
    circleArc c ρ θ w s = circleArc c ρ θ w t ↔ ∃ n : ℤ, w * (s - t) = n * (2 * π) := by
  unfold circleArc
  rw [add_right_inj, mul_right_inj' (ofReal_ne_zero.2 hρ), exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h4 : (((θ + w * s : ℝ) : ℂ)) = ((θ + w * t + n * (2 * π) : ℝ) : ℂ) := by
      have h5 : ((θ + w * s : ℝ) : ℂ) * I = ((θ + w * t + n * (2 * π) : ℝ) : ℂ) * I := by
        rw [hn]; push_cast; ring
      exact mul_right_cancel₀ I_ne_zero h5
    have h6 := ofReal_injective h4
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : ((θ + w * s : ℝ) : ℂ) = ((θ + w * t : ℝ) : ℂ) + ((n * (2 * π) : ℝ) : ℂ) := by
      rw [← ofReal_add]; congr 1; linarith
    rw [this]; push_cast; ring


/-- Two parameters with the same point on the circle are equal when the angle between them is
less than a full turn. -/
theorem circleArc_inj (c : ℂ) (θ : ℝ) (hρ : ρ ≠ 0) (hw : w ≠ 0) {s t : ℝ}
    (hst : |w * (s - t)| < 2 * π) (h : circleArc c ρ θ w s = circleArc c ρ θ w t) : s = t := by
  obtain ⟨n, hn⟩ := (circleArc_eq_iff c θ hρ).1 h
  have h3 : |(n : ℝ)| * (2 * π) < 1 * (2 * π) := by
    rw [one_mul]
    calc |(n : ℝ)| * (2 * π) = |(n : ℝ) * (2 * π)| := by
          rw [abs_mul, abs_of_pos Real.two_pi_pos]
      _ = |w * (s - t)| := by rw [hn]
      _ < 2 * π := hst
  have h4 : |(n : ℝ)| < 1 := lt_of_mul_lt_mul_right h3 Real.two_pi_pos.le
  have h5 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h4
    exact Int.abs_lt_one_iff.1 this
  rw [h5, Int.cast_zero, zero_mul] at hn
  rcases mul_eq_zero.1 hn with h0 | h0
  · exact absurd h0 hw
  · linarith

/-- With angular speed at most `2π` in absolute value, the curve is injective on `[0, 1)`. -/
theorem injOn_circleArc_Ico (c : ℂ) (θ : ℝ) (hρ : ρ ≠ 0) (hw : w ≠ 0) (hw' : |w| ≤ 2 * π) :
    InjOn (circleArc c ρ θ w) (Ico 0 1) := by
  intro s hs t ht h
  refine circleArc_inj c θ hρ hw ?_ h
  have h1 : |s - t| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  rw [abs_mul]
  calc |w| * |s - t| < |w| * 1 := mul_lt_mul_of_pos_left h1 (abs_pos.2 hw)
    _ ≤ 2 * π := by linarith

/-- With angular speed less than `2π` in absolute value, the curve is injective on `[0, 1]`. -/
theorem injOn_circleArc_Icc (c : ℂ) (θ : ℝ) (hρ : ρ ≠ 0) (hw : w ≠ 0) (hw' : |w| < 2 * π) :
    InjOn (circleArc c ρ θ w) (Icc 0 1) := by
  intro s hs t ht h
  refine circleArc_inj c θ hρ hw ?_ h
  have h1 : |s - t| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  rw [abs_mul]
  calc |w| * |s - t| ≤ |w| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg w)
    _ < 2 * π := by linarith

/-- The curve lies on the circle with centre `c` and radius `|ρ|`. -/
theorem circleArc_mem_sphere (c : ℂ) (ρ θ w t : ℝ) : circleArc c ρ θ w t ∈ sphere c |ρ| := by
  rw [mem_sphere, dist_eq_norm, norm_circleArc_sub]

/-- With angular speed `2π` the curve reaches every angle within one period. -/
theorem exists_circleArc_eq (c : ℂ) (ρ θ φ : ℝ) :
    ∃ t ∈ Ico (0 : ℝ) 1, circleArc c ρ θ (2 * π) t = c + ρ * exp ((φ : ℂ) * I) := by
  refine ⟨Int.fract ((φ - θ) / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  unfold circleArc
  have hpi : (2 * π) ≠ 0 := Real.two_pi_pos.ne'
  have h1 : θ + 2 * π * Int.fract ((φ - θ) / (2 * π)) =
      φ - ⌊(φ - θ) / (2 * π)⌋ * (2 * π) := by
    rw [Int.fract]
    field_simp
    ring
  have h2 : (((θ + 2 * π * Int.fract ((φ - θ) / (2 * π)) : ℝ) : ℂ)) * I =
      (φ : ℂ) * I + ((-⌊(φ - θ) / (2 * π)⌋ : ℤ) : ℂ) * (2 * π * I) := by
    rw [h1]
    push_cast
    ring
  rw [h2, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- With angular speed `-2π` the curve reaches every angle within one period. -/
theorem exists_circleArc_neg_eq (c : ℂ) (ρ θ φ : ℝ) :
    ∃ t ∈ Ico (0 : ℝ) 1, circleArc c ρ θ (-(2 * π)) t = c + ρ * exp ((φ : ℂ) * I) := by
  refine ⟨Int.fract ((θ - φ) / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  unfold circleArc
  have hpi : (2 * π) ≠ 0 := Real.two_pi_pos.ne'
  have h1 : θ + -(2 * π) * Int.fract ((θ - φ) / (2 * π)) =
      φ + ⌊(θ - φ) / (2 * π)⌋ * (2 * π) := by
    rw [Int.fract]
    field_simp
    ring
  have h2 : (((θ + -(2 * π) * Int.fract ((θ - φ) / (2 * π)) : ℝ) : ℂ)) * I =
      (φ : ℂ) * I + ((⌊(θ - φ) / (2 * π)⌋ : ℤ) : ℂ) * (2 * π * I) := by
    rw [h1]
    push_cast
    ring
  rw [h2, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- A point of the circle with centre `c` and radius `ρ ≥ 0` is `c + ρ e^{iφ}` for an angle
`φ`. -/
theorem exists_angle_of_mem_sphere {c : ℂ} {ρ : ℝ} {z : ℂ} (hz : z ∈ sphere c ρ) :
    z = c + ρ * exp ((arg (z - c) : ℂ) * I) := by
  rw [mem_sphere, dist_eq_norm] at hz
  have h := norm_mul_exp_arg_mul_I (z - c)
  rw [hz] at h
  rw [h]
  ring

/-- With angular speed `2π`, the curve covers the circle during `[0, 1]`. -/
theorem image_circleArc_Icc (c : ℂ) (θ : ℝ) (hρ : 0 ≤ ρ) :
    circleArc c ρ θ (2 * π) '' Icc 0 1 = sphere c ρ := by
  apply Subset.antisymm
  · rintro _ ⟨t, -, rfl⟩
    simpa [abs_of_nonneg hρ] using circleArc_mem_sphere c ρ θ (2 * π) t
  · intro z hz
    obtain ⟨t, ht, h⟩ := exists_circleArc_eq c ρ θ (arg (z - c))
    exact ⟨t, Ico_subset_Icc_self ht, h.trans (exists_angle_of_mem_sphere hz).symm⟩

/-- With angular speed `-2π`, the curve covers the circle during `[0, 1]`. -/
theorem image_circleArc_neg_Icc (c : ℂ) (θ : ℝ) (hρ : 0 ≤ ρ) :
    circleArc c ρ θ (-(2 * π)) '' Icc 0 1 = sphere c ρ := by
  apply Subset.antisymm
  · rintro _ ⟨t, -, rfl⟩
    simpa [abs_of_nonneg hρ] using circleArc_mem_sphere c ρ θ (-(2 * π)) t
  · intro z hz
    obtain ⟨t, ht, h⟩ := exists_circleArc_neg_eq c ρ θ (arg (z - c))
    exact ⟨t, Ico_subset_Icc_self ht, h.trans (exists_angle_of_mem_sphere hz).symm⟩

/-! ### The two sides of the curve -/

/-- The point at distance `r` times the speed to the left of the curve. -/
theorem circleArc_add_normal (c : ℂ) (ρ θ w t r : ℝ) :
    circleArc c ρ θ w t + r * I * deriv (circleArc c ρ θ w) t =
      c + ((ρ * (1 - r * w) : ℝ) : ℂ) * exp (((θ + w * t : ℝ) : ℂ) * I) := by
  rw [deriv_circleArc, circleArc]
  have h : (r : ℂ) * I * (ρ * (w * I) * exp (((θ + w * t : ℝ) : ℂ) * I)) =
      -(r * ρ * w * exp (((θ + w * t : ℝ) : ℂ) * I)) := by
    calc (r : ℂ) * I * (ρ * (w * I) * exp (((θ + w * t : ℝ) : ℂ) * I))
        = (I * I) * (r * ρ * w * exp (((θ + w * t : ℝ) : ℂ) * I)) := by ring
      _ = -(r * ρ * w * exp (((θ + w * t : ℝ) : ℂ) * I)) := by rw [I_mul_I]; ring
  rw [h]
  push_cast
  ring

/-- The point at distance `r` times the speed to the right of the curve. -/
theorem circleArc_sub_normal (c : ℂ) (ρ θ w t r : ℝ) :
    circleArc c ρ θ w t - r * I * deriv (circleArc c ρ θ w) t =
      c + ((ρ * (1 + r * w) : ℝ) : ℂ) * exp (((θ + w * t : ℝ) : ℂ) * I) := by
  have h := circleArc_add_normal c ρ θ w t (-r)
  rw [ofReal_neg, neg_mul, neg_mul, ← sub_eq_add_neg] at h
  rw [h]
  congr 3
  ring

/-- The distance to the centre of the point to the left of the curve. -/
theorem dist_circleArc_add_normal (c : ℂ) (ρ θ w t r : ℝ) :
    dist (circleArc c ρ θ w t + r * I * deriv (circleArc c ρ θ w) t) c = |ρ * (1 - r * w)| := by
  rw [circleArc_add_normal, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I,
    mul_one, norm_real, Real.norm_eq_abs]

/-- The distance to the centre of the point to the right of the curve. -/
theorem dist_circleArc_sub_normal (c : ℂ) (ρ θ w t r : ℝ) :
    dist (circleArc c ρ θ w t - r * I * deriv (circleArc c ρ θ w) t) c = |ρ * (1 + r * w)| := by
  rw [circleArc_sub_normal, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I,
    mul_one, norm_real, Real.norm_eq_abs]

/-- The points near a point `p` on the line through `p` in the direction `v` avoid a closed set
that does not contain `p`. -/
theorem eventually_add_mul_notMem {B : Set ℂ} (hB : IsClosed B) {p : ℂ} (hp : p ∉ B) (v : ℂ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, p + r * v ∉ B ∧ p - r * v ∉ B := by
  have h1 : ContinuousAt (fun r : ℝ => p + r * v) 0 := by fun_prop
  have h2 : ContinuousAt (fun r : ℝ => p - r * v) 0 := by fun_prop
  have e1 : ∀ᶠ r : ℝ in 𝓝 0, p + r * v ∉ B :=
    h1.eventually (hB.isOpen_compl.mem_nhds (by simpa using hp))
  have e2 : ∀ᶠ r : ℝ in 𝓝 0, p - r * v ∉ B :=
    h2.eventually (hB.isOpen_compl.mem_nhds (by simpa using hp))
  exact (e1.and e2).filter_mono nhdsWithin_le_nhds

/-- Around an anticlockwise circle, the points just to the left of the curve are inside and
those just to the right are outside; both avoid a closed set that misses the point. -/
theorem eventually_circleArc_sides (c : ℂ) (θ : ℝ) (hρ : 0 < ρ) (hw : 0 < w) {B : Set ℂ}
    (hB : IsClosed B) {t : ℝ} (ht : circleArc c ρ θ w t ∉ B) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      circleArc c ρ θ w t + r * I * deriv (circleArc c ρ θ w) t ∈ ball c ρ \ B ∧
        circleArc c ρ θ w t - r * I * deriv (circleArc c ρ θ w) t ∈ (closedBall c ρ)ᶜ \ B := by
  have e0 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0 : ℝ) (1 / w) :=
    Ioo_mem_nhdsGT (one_div_pos.2 hw)
  have e1 := eventually_add_mul_notMem hB ht (I * deriv (circleArc c ρ θ w) t)
  filter_upwards [e0, e1] with r hr hB'
  have hrw : r * w < 1 := by
    have := hr.2
    rwa [lt_div_iff₀ hw] at this
  have hrw0 : 0 < r * w := mul_pos hr.1 hw
  simp only [← mul_assoc] at hB'
  refine ⟨⟨?_, hB'.1⟩, ?_, hB'.2⟩
  · rw [mem_ball, dist_circleArc_add_normal, abs_of_pos (mul_pos hρ (by linarith))]
    nlinarith
  · rw [mem_compl_iff, mem_closedBall, dist_circleArc_sub_normal,
      abs_of_pos (mul_pos hρ (by linarith)), not_le]
    nlinarith

/-- Around a clockwise circle, the points just to the left of the curve are outside and those
just to the right are inside; both avoid a closed set that misses the point. -/
theorem eventually_circleArc_sides_neg (c : ℂ) (θ : ℝ) (hρ : 0 < ρ) (hw : w < 0) {B : Set ℂ}
    (hB : IsClosed B) {t : ℝ} (ht : circleArc c ρ θ w t ∉ B) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      circleArc c ρ θ w t + r * I * deriv (circleArc c ρ θ w) t ∈ (closedBall c ρ)ᶜ \ B ∧
        circleArc c ρ θ w t - r * I * deriv (circleArc c ρ θ w) t ∈ ball c ρ \ B := by
  have e0 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0 : ℝ) (1 / (-w)) :=
    Ioo_mem_nhdsGT (one_div_pos.2 (neg_pos.2 hw))
  have e1 := eventually_add_mul_notMem hB ht (I * deriv (circleArc c ρ θ w) t)
  filter_upwards [e0, e1] with r hr hB'
  have hrw : r * (-w) < 1 := by
    have := hr.2
    rwa [lt_div_iff₀ (neg_pos.2 hw)] at this
  have hrw0 : 0 < r * (-w) := mul_pos hr.1 (neg_pos.2 hw)
  simp only [← mul_assoc] at hB'
  refine ⟨⟨?_, hB'.1⟩, ?_, hB'.2⟩
  · rw [mem_compl_iff, mem_closedBall, dist_circleArc_add_normal,
      abs_of_pos (mul_pos hρ (by linarith)), not_le]
    nlinarith
  · rw [mem_ball, dist_circleArc_sub_normal, abs_of_pos (mul_pos hρ (by linarith))]
    nlinarith

/-! ### The two sides of a circle -/

/-- A connected component of the complement of a set containing a circle stays inside the
circle if it starts inside. -/
theorem connectedComponentIn_subset_ball {K : Set ℂ} {c : ℂ} {ρ : ℝ} (hK : sphere c ρ ⊆ K)
    {x : ℂ} (hx : x ∈ ball c ρ) : connectedComponentIn Kᶜ x ⊆ ball c ρ := by
  by_cases hxK : x ∈ Kᶜ
  · refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (u := ball c ρ)
      (v := (closedBall c ρ)ᶜ) isOpen_ball isClosed_closedBall.isOpen_compl ?_ ?_
      ⟨x, mem_connectedComponentIn hxK, hx⟩
    · exact disjoint_compl_right.mono_left ball_subset_closedBall
    · intro y hy
      have hyK : y ∉ K := connectedComponentIn_subset _ _ hy
      have hys : y ∉ sphere c ρ := fun h => hyK (hK h)
      rcases lt_trichotomy (dist y c) ρ with h | h | h
      · exact Or.inl h
      · exact absurd h hys
      · exact Or.inr (by simpa using h)
  · rw [connectedComponentIn_eq_empty hxK]
    exact empty_subset _

/-- A connected component of the complement of a set containing a circle stays outside the
circle if it starts outside. -/
theorem connectedComponentIn_subset_compl_closedBall {K : Set ℂ} {c : ℂ} {ρ : ℝ}
    (hK : sphere c ρ ⊆ K) {x : ℂ} (hx : x ∉ closedBall c ρ) :
    connectedComponentIn Kᶜ x ⊆ (closedBall c ρ)ᶜ := by
  by_cases hxK : x ∈ Kᶜ
  · refine isPreconnected_connectedComponentIn.subset_right_of_subset_union (u := ball c ρ)
      (v := (closedBall c ρ)ᶜ) isOpen_ball isClosed_closedBall.isOpen_compl ?_ ?_
      ⟨x, mem_connectedComponentIn hxK, hx⟩
    · exact disjoint_compl_right.mono_left ball_subset_closedBall
    · intro y hy
      have hyK : y ∉ K := connectedComponentIn_subset _ _ hy
      have hys : y ∉ sphere c ρ := fun h => hyK (hK h)
      rcases lt_trichotomy (dist y c) ρ with h | h | h
      · exact Or.inl h
      · exact absurd h hys
      · exact Or.inr (by simpa using h)
  · rw [connectedComponentIn_eq_empty hxK]
    exact empty_subset _

/-- The outside of a circle is connected. -/
theorem isPreconnected_compl_closedBall (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsPreconnected (closedBall c ρ)ᶜ := by
  have himg : (closedBall c ρ)ᶜ =
      (fun p : ℝ × ℝ => c + p.1 * exp ((p.2 : ℂ) * I)) '' (Ioi ρ ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      have hz' : ρ < ‖z - c‖ := by simpa [dist_eq_norm] using hz
      refine ⟨(‖z - c‖, arg (z - c)), ⟨hz', mem_univ _⟩, ?_⟩
      simp only
      rw [norm_mul_exp_arg_mul_I]
      ring
    · rintro ⟨⟨s, φ⟩, ⟨hs, -⟩, rfl⟩
      have hs' : ρ < s := hs
      simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
        norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, not_le]
      rw [abs_of_pos (hρ.trans_lt hs')]
      exact hs'
  rw [himg]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)

/-- The outside of a circle enclosing a set lies in one connected component of the complement
of that set. -/
theorem compl_closedBall_subset_connectedComponentIn {K : Set ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hK : K ⊆ closedBall c ρ) {x : ℂ} (hx : x ∉ closedBall c ρ) :
    (closedBall c ρ)ᶜ ⊆ connectedComponentIn Kᶜ x :=
  (isPreconnected_compl_closedBall c hρ).subset_connectedComponentIn hx (compl_subset_compl.2 hK)

/-- A union of connected components of the complement of a bounded set of the plane contains
all points far from the origin or none of them. -/
theorem forall_mem_or_forall_notMem_of_isBounded {K P : Set ℂ} (hK : Bornology.IsBounded K)
    (hP : ∀ x ∈ P, connectedComponentIn Kᶜ x ⊆ P) :
    ∃ R : ℝ, (∀ z : ℂ, R < ‖z‖ → z ∈ P) ∨ ∀ z : ℂ, R < ‖z‖ → z ∉ P := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : ℂ)
  have hR0 : K ⊆ closedBall (0 : ℂ) (max R 0) :=
    hR.trans (closedBall_subset_closedBall (le_max_left R 0))
  refine ⟨max R 0, ?_⟩
  by_cases h : ∃ z : ℂ, max R 0 < ‖z‖ ∧ z ∈ P
  · obtain ⟨z₀, hz₀, hz₀P⟩ := h
    refine Or.inl fun z hz => hP z₀ hz₀P ?_
    exact compl_closedBall_subset_connectedComponentIn (le_max_right R 0) hR0
      (by simpa using hz₀) (by simpa using hz)
  · exact Or.inr fun z hz hzP => h ⟨z, hz, hzP⟩

/-- Far from the origin there are points outside any given disc. -/
theorem exists_norm_gt_notMem_closedBall (R : ℝ) (c : ℂ) (ρ : ℝ) :
    ∃ z : ℂ, R < ‖z‖ ∧ z ∉ closedBall c ρ := by
  refine ⟨((|R| + ‖c‖ + |ρ| + 1 : ℝ) : ℂ), ?_, ?_⟩
  · rw [norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [le_abs_self R, norm_nonneg c, abs_nonneg ρ]
  · rw [mem_closedBall, not_le, dist_eq_norm]
    have h := norm_sub_norm_le ((|R| + ‖c‖ + |ρ| + 1 : ℝ) : ℂ) c
    rw [norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
    linarith [le_abs_self ρ, abs_nonneg R]

/-! ### The identity of the plane -/

/-- The identity of the plane is smooth. -/
theorem contDiff_refl : ContDiff ℝ ∞ (⇑(Homeomorph.refl ℂ)) :=
  contDiff_id

/-- The inverse of the identity of the plane is smooth. -/
theorem contDiff_refl_symm : ContDiff ℝ ∞ (⇑(Homeomorph.refl ℂ).symm) :=
  contDiff_id

/-- The derivative of the identity of the plane has determinant `1`. -/
theorem det_fderiv_refl (z : ℂ) :
    LinearMap.det (fderiv ℝ (⇑(Homeomorph.refl ℂ)) z : ℂ →ₗ[ℝ] ℂ) = 1 := by
  have h : fderiv ℝ (⇑(Homeomorph.refl ℂ)) z = ContinuousLinearMap.id ℝ ℂ :=
    (hasFDerivAt_id z).fderiv
  rw [h]
  exact LinearMap.det_id

/-- The derivative of the inverse of the identity of the plane is the identity. -/
theorem fderiv_refl_symm_apply (z v : ℂ) : fderiv ℝ (⇑(Homeomorph.refl ℂ).symm) z v = v := by
  have h : fderiv ℝ (⇑(Homeomorph.refl ℂ).symm) z = ContinuousLinearMap.id ℝ ℂ :=
    (hasFDerivAt_id z).fderiv
  rw [h]
  rfl

/-! ### An arc around the standard box with two marked points -/

/-- The centre of the circle of radius `1` through the points `(1, 1)` and `(1, 0)` that lies
to their left. -/
def boxArcCentre : ℂ := ⟨1 - √3 / 2, 1 / 2⟩

/-- The arc of the circle of radius `1` around `boxArcCentre` that runs anticlockwise from
`(1, 1)` to `(1, 0)`, the long way round. -/
def boxArc : ℝ → ℂ := circleArc boxArcCentre 1 (π / 6) (5 * π / 3)

/-- The coordinates of the points of the arc. -/
theorem boxArc_apply (t : ℝ) :
    boxArc t = ⟨1 - √3 / 2 + Real.cos (π / 6 + 5 * π / 3 * t),
      1 / 2 + Real.sin (π / 6 + 5 * π / 3 * t)⟩ := by
  unfold boxArc circleArc boxArcCentre
  apply Complex.ext
  · rw [add_re, re_ofReal_mul, exp_ofReal_mul_I_re, one_mul]
  · rw [add_im, im_ofReal_mul, exp_ofReal_mul_I_im, one_mul]

/-- The arc starts at `(1, 1)`. -/
theorem boxArc_zero : boxArc 0 = ⟨1, 1⟩ := by
  rw [boxArc_apply, mul_zero, add_zero, Real.cos_pi_div_six, Real.sin_pi_div_six]
  norm_num

/-- The arc ends at `(1, 0)`. -/
theorem boxArc_one : boxArc 1 = ⟨1, 0⟩ := by
  have h : π / 6 + 5 * π / 3 * 1 = 2 * π - π / 6 := by ring
  rw [boxArc_apply, h, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_six,
    Real.sin_pi_div_six]
  norm_num

/-- The vertical component of the velocity of the arc. -/
theorem deriv_boxArc_im (t : ℝ) :
    (deriv boxArc t).im = 5 * π / 3 * Real.cos (π / 6 + 5 * π / 3 * t) := by
  unfold boxArc
  rw [deriv_circleArc]
  have h : ((1 : ℝ) : ℂ) * (((5 * π / 3 : ℝ) : ℂ) * I) *
      exp (((π / 6 + 5 * π / 3 * t : ℝ) : ℂ) * I) =
      ((5 * π / 3 : ℝ) : ℂ) * (I * exp (((π / 6 + 5 * π / 3 * t : ℝ) : ℂ) * I)) := by
    push_cast
    ring
  rw [h, im_ofReal_mul, mul_im, I_re, I_im, exp_ofReal_mul_I_re, zero_mul, one_mul, zero_add]

/-- The arc leaves `(1, 1)` upwards: its velocity there is not horizontal. -/
theorem deriv_boxArc_zero_im : (deriv boxArc 0).im ≠ 0 := by
  rw [deriv_boxArc_im, mul_zero, add_zero, Real.cos_pi_div_six]
  positivity

/-- The arc reaches `(1, 0)` from below: its velocity there is not horizontal. -/
theorem deriv_boxArc_one_im : (deriv boxArc 1).im ≠ 0 := by
  have h : π / 6 + 5 * π / 3 * 1 = 2 * π - π / 6 := by ring
  rw [deriv_boxArc_im, h, Real.cos_two_pi_sub, Real.cos_pi_div_six]
  positivity

/-- The arc meets the rectangle `[0, 2] × [0, 1]` only at its two end points. -/
theorem eq_zero_or_eq_one_of_boxArc_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hre : 0 ≤ (boxArc t).re) (him : (boxArc t).im ∈ Icc (0 : ℝ) 1) : t = 0 ∨ t = 1 := by
  have hpi := Real.pi_pos
  rw [boxArc_apply] at hre him
  simp only at hre him
  set φ := π / 6 + 5 * π / 3 * t with hφ
  have hφ1 : π / 6 ≤ φ := by nlinarith [ht.1]
  have hφ2 : φ ≤ 2 * π - π / 6 := by nlinarith [ht.2]
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3' : 1 < √3 := by nlinarith [Real.sqrt_nonneg 3]
  have hsin : -(1 / 2) ≤ Real.sin φ ∧ Real.sin φ ≤ 1 / 2 :=
    ⟨by linarith [him.1], by linarith [him.2]⟩
  have hcos2 : 3 / 4 ≤ Real.cos φ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq φ]
  have hcos : √3 / 2 ≤ Real.cos φ := by
    by_contra h
    rw [not_le] at h
    nlinarith
  rcases le_total φ π with hπ | hπ
  · have hle : Real.cos φ ≤ Real.cos (π / 6) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hπ hφ1
    have heq : Real.cos φ = Real.cos (π / 6) := by
      rw [Real.cos_pi_div_six] at hle ⊢
      linarith
    have h := Real.injOn_cos ⟨by linarith, hπ⟩ ⟨by positivity, by linarith⟩ heq
    left
    have h0 : 5 * π / 3 * t = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linarith
    · exact h1
  · have hc : Real.cos (2 * π - φ) = Real.cos φ := Real.cos_two_pi_sub φ
    have hle : Real.cos (2 * π - φ) ≤ Real.cos (π / 6) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    have heq : Real.cos (2 * π - φ) = Real.cos (π / 6) := by
      rw [Real.cos_pi_div_six] at hle ⊢
      linarith
    have h := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith⟩ heq
    right
    have h0 : 5 * π / 3 * (t - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linarith
    · linarith

/-- The circle of the arc is covered by the arc and the rectangle `[0, 2] × [0, 1]`. -/
theorem sphere_subset_boxArc_union :
    sphere boxArcCentre 1 ⊆
      boxArc '' Icc 0 1 ∪ {z : ℂ | z.re ∈ Icc (0 : ℝ) 2 ∧ z.im ∈ Icc (0 : ℝ) 1} := by
  intro z hz
  have hpi := Real.pi_pos
  have hz' := exists_angle_of_mem_sphere hz
  set φ := arg (z - boxArcCentre) with hφ
  have hφ1 : -π < φ := neg_pi_lt_arg _
  have hφ2 : φ ≤ π := arg_le_pi _
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3' : 1 < √3 := by nlinarith [Real.sqrt_nonneg 3]
  have hs3'' : √3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  by_cases hc : √3 / 2 ≤ Real.cos φ
  · right
    have hre : z.re = 1 - √3 / 2 + Real.cos φ := by
      rw [hz']
      simp [boxArcCentre, exp_ofReal_mul_I_re]
    have him : z.im = 1 / 2 + Real.sin φ := by
      rw [hz']
      simp [boxArcCentre, exp_ofReal_mul_I_im]
    have h1 := Real.sin_sq_add_cos_sq φ
    have h2 := Real.cos_le_one φ
    have hsin : -(1 / 2) ≤ Real.sin φ ∧ Real.sin φ ≤ 1 / 2 := by
      constructor <;> nlinarith
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hre]; linarith
    · rw [hre]; linarith
    · rw [him]; linarith [hsin.1]
    · rw [him]; linarith [hsin.2]
  · left
    rw [not_le] at hc
    have habs : π / 6 < |φ| := by
      by_contra h
      rw [not_lt] at h
      have h3 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ) (by linarith) h
      rw [Real.cos_abs, Real.cos_pi_div_six] at h3
      linarith
    have hw : (0 : ℝ) < 5 * π / 3 := by positivity
    rcases lt_abs.1 habs with h | h
    · refine ⟨(φ - π / 6) / (5 * π / 3), ⟨div_nonneg (by linarith) hw.le, ?_⟩, ?_⟩
      · rw [div_le_one hw]
        linarith
      · have h4 : π / 6 + 5 * π / 3 * ((φ - π / 6) / (5 * π / 3)) = φ := by
          field_simp
          ring
        rw [hz']
        unfold boxArc circleArc
        rw [h4]
    · refine ⟨(φ + 2 * π - π / 6) / (5 * π / 3), ⟨div_nonneg (by linarith) hw.le, ?_⟩, ?_⟩
      · rw [div_le_one hw]
        linarith
      · have h4 : π / 6 + 5 * π / 3 * ((φ + 2 * π - π / 6) / (5 * π / 3)) = φ + 2 * π := by
          field_simp
          ring
        rw [hz']
        unfold boxArc circleArc
        rw [h4]
        push_cast
        rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]

end PlanarCurve
