/-
The Möbius band as a real line bundle over the circle.
-/
import Canon.Lemmas.RelativeCohomology.LineBundle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.VectorBundle.Basic

/-!
# The Möbius bundle

The Möbius band is the total space of a real line bundle over the circle.  It is given here by
two charts, over the complements of the points `-1` and `1` of the circle, with the change of
coordinates `v ↦ v` on the upper half of the circle and `v ↦ -v` on the lower half.

The set of its vectors other than zero is path-connected: it is the image of the plane under the
continuous map that sends `(θ, t)` to the vector of length `e^t` over the point of angle `2θ`
whose direction turns half as fast as the point; going once around the circle changes the sign
of the vector.

* `Bundle.moebiusCore`: the charts and the changes of coordinates.
* `Bundle.moebiusLift`: the map of the plane onto the vectors other than zero.
* `Bundle.pathConnectedSpace_deletedSpace_moebius`: the deleted space of the Möbius bundle is
  path-connected.
-/

namespace Bundle

/-- The sign of a real number as a real number: `x / |x|`, which is `1` for positive `x`, `-1`
for negative `x` and `0` for `x = 0`. -/
noncomputable def realSign (x : ℝ) : ℝ := x / |x|

/-- The square of the sign of a number other than zero is `1`. -/
theorem realSign_mul_self {x : ℝ} (hx : x ≠ 0) : realSign x * realSign x = 1 := by
  unfold realSign
  rw [div_mul_div_comm, abs_mul_abs_self, div_self (mul_self_ne_zero.2 hx)]

/-- The sign of a number other than zero is not zero. -/
theorem realSign_ne_zero {x : ℝ} (hx : x ≠ 0) : realSign x ≠ 0 :=
  div_ne_zero hx (abs_ne_zero.2 hx)

/-- The sign of the opposite number is the opposite sign. -/
theorem realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  unfold realSign
  rw [abs_neg, neg_div]

/-- The sign of a product is the product of the signs. -/
theorem realSign_mul (x y : ℝ) : realSign (x * y) = realSign x * realSign y := by
  unfold realSign
  rw [abs_mul, mul_div_mul_comm]

/-- The sign is continuous at every number other than zero. -/
theorem continuousAt_realSign {x : ℝ} (hx : x ≠ 0) : ContinuousAt realSign x :=
  continuousAt_id.div continuous_abs.continuousAt (abs_ne_zero.2 hx)

/-- The sign of a positive multiple: `realSign (2 * x) = realSign x`. -/
theorem realSign_two_mul (x : ℝ) : realSign (2 * x) = realSign x := by
  unfold realSign
  rw [abs_mul, abs_two, mul_div_mul_left _ _ (two_ne_zero)]

/-- A point of the circle other than `1` and `-1` has an imaginary part other than zero. -/
theorem _root_.Circle.im_ne_zero_of_ne {z : Circle} (h1 : (z : ℂ) ≠ 1) (h2 : (z : ℂ) ≠ -1) :
    (z : ℂ).im ≠ 0 := by
  intro h
  have hn := z.normSq_coe
  rw [Complex.normSq_apply, h, mul_zero, add_zero] at hn
  rcases mul_self_eq_one_iff.1 hn with hr | hr
  · exact h1 (Complex.ext hr h)
  · exact h2 (Complex.ext (by simpa using hr) (by simpa using h))

open scoped Classical in
/-- **The Möbius bundle**, as a vector bundle core over the circle with fibre `ℝ`: two charts,
over the complement of `-1` (the chart `false`) and over the complement of `1` (the chart
`true`); the change of coordinates between the two charts is the multiplication by the sign of
the imaginary part of the point, `1` on the upper half of the circle and `-1` on the lower
half. -/
noncomputable def moebiusCore : VectorBundleCore ℝ Circle ℝ Bool where
  baseSet i := if i then {z | (z : ℂ) ≠ 1} else {z | (z : ℂ) ≠ -1}
  isOpen_baseSet i := by
    cases i
    · exact isOpen_ne_fun continuous_subtype_val continuous_const
    · exact isOpen_ne_fun continuous_subtype_val continuous_const
  indexAt z := if (z : ℂ) = -1 then true else false
  mem_baseSet_at z := by
    by_cases h : (z : ℂ) = -1
    · rw [if_pos h, if_pos rfl]
      change (z : ℂ) ≠ 1
      rw [h]
      norm_num
    · rw [if_neg h]
      exact h
  coordChange i j z :=
    if i = j then ContinuousLinearMap.id ℝ ℝ
    else realSign (z : ℂ).im • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i x _ v := by rw [if_pos rfl, ContinuousLinearMap.id_apply]
  continuousOn_coordChange i j := by
    by_cases hij : i = j
    · simp only [if_pos hij]
      exact continuousOn_const
    · simp only [if_neg hij]
      refine ContinuousOn.smul (f := fun z : Circle => realSign (z : ℂ).im) (fun z hz => ?_)
        continuousOn_const
      have him : (z : ℂ).im ≠ 0 := by
        cases i <;> cases j
        · exact absurd rfl hij
        · exact Circle.im_ne_zero_of_ne hz.2 hz.1
        · exact Circle.im_ne_zero_of_ne hz.1 hz.2
        · exact absurd rfl hij
      exact (ContinuousAt.comp (f := fun z : Circle => (z : ℂ).im) (continuousAt_realSign him)
        (Complex.continuous_im.comp continuous_subtype_val).continuousAt).continuousWithinAt
  coordChange_comp i j k x hx v := by
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, ContinuousLinearMap.id_apply]
    · by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl, ContinuousLinearMap.id_apply]
      · have hik : i = k := by
          cases i <;> cases j <;> cases k <;> simp_all
        subst hik
        have him : (x : ℂ).im ≠ 0 := by
          cases i <;> cases j
          · exact absurd rfl hij
          · exact Circle.im_ne_zero_of_ne hx.1.2 hx.1.1
          · exact Circle.im_ne_zero_of_ne hx.1.1 hx.1.2
          · exact absurd rfl hij
        rw [if_neg hij, if_neg hjk, if_pos rfl]
        change realSign (x : ℂ).im * (realSign (x : ℂ).im * v) = v
        rw [← mul_assoc, realSign_mul_self him, one_mul]

/-- The direction, in the chart at the point of angle `2θ`, of the vector that turns half as
fast as the point: the sign of `cos θ` in the chart `false`, where `cos θ ≠ 0`, and the sign of
`sin θ` at the point `-1`, where `cos θ = 0`. -/
noncomputable def moebiusDirection (θ : ℝ) : ℝ :=
  if Real.cos θ = 0 then realSign (Real.sin θ) else realSign (Real.cos θ)

/-- The direction is not zero. -/
theorem moebiusDirection_ne_zero (θ : ℝ) : moebiusDirection θ ≠ 0 := by
  unfold moebiusDirection
  split_ifs with h
  · refine realSign_ne_zero fun hs => ?_
    have := Real.sin_sq_add_cos_sq θ
    rw [h, hs] at this
    norm_num at this
  · exact realSign_ne_zero h

/-- The direction is `1` or `-1`: its square is `1`. -/
theorem moebiusDirection_mul_self (θ : ℝ) : moebiusDirection θ * moebiusDirection θ = 1 := by
  unfold moebiusDirection
  split_ifs with h
  · refine realSign_mul_self fun hs => ?_
    have := Real.sin_sq_add_cos_sq θ
    rw [h, hs] at this
    norm_num at this
  · exact realSign_mul_self h

/-- Half a turn of the angle `θ`, a full turn of the point of angle `2θ`, reverses the
direction. -/
theorem moebiusDirection_add_pi (θ : ℝ) :
    moebiusDirection (θ + Real.pi) = -moebiusDirection θ := by
  unfold moebiusDirection
  simp only [Real.cos_add_pi, Real.sin_add_pi, neg_eq_zero]
  split_ifs <;> exact realSign_neg _

/-- The point of angle `2θ` is `-1` exactly when `cos θ = 0`. -/
theorem _root_.Circle.coe_exp_two_mul_eq_neg_one_iff (θ : ℝ) :
    (Circle.exp (2 * θ) : ℂ) = -1 ↔ Real.cos θ = 0 := by
  rw [Circle.coe_exp, Complex.ext_iff]
  have hre : (Complex.exp ((2 * θ : ℝ) * Complex.I)).re = Real.cos (2 * θ) := by
    rw [Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp ((2 * θ : ℝ) * Complex.I)).im = Real.sin (2 * θ) := by
    rw [Complex.exp_ofReal_mul_I_im]
  rw [hre, him, Real.cos_two_mul, Real.sin_two_mul]
  constructor
  · rintro ⟨h, -⟩
    have h2 : Real.cos θ ^ 2 = 0 := by
      have : (-1 : ℂ).re = -1 := by simp
      rw [this] at h
      linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  · intro h
    rw [h]
    simp

/-- The point of angle `2θ` is `1` exactly when `sin θ = 0`. -/
theorem _root_.Circle.coe_exp_two_mul_eq_one_iff (θ : ℝ) :
    (Circle.exp (2 * θ) : ℂ) = 1 ↔ Real.sin θ = 0 := by
  rw [Circle.coe_exp, Complex.ext_iff]
  have hre : (Complex.exp ((2 * θ : ℝ) * Complex.I)).re = Real.cos (2 * θ) := by
    rw [Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp ((2 * θ : ℝ) * Complex.I)).im = Real.sin (2 * θ) := by
    rw [Complex.exp_ofReal_mul_I_im]
  rw [hre, him, Real.cos_two_mul', Real.sin_two_mul]
  constructor
  · rintro ⟨h, -⟩
    have h2 : Real.sin θ ^ 2 = 0 := by
      have h1 : (1 : ℂ).re = 1 := by simp
      have h3 := Real.sin_sq_add_cos_sq θ
      rw [h1] at h
      linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  · intro h
    have h3 := Real.sin_sq_add_cos_sq θ
    rw [h] at h3 ⊢
    constructor
    · simp only [Complex.one_re]
      nlinarith
    · simp

/-- The imaginary part of the point of angle `2θ`. -/
theorem _root_.Circle.coe_exp_two_mul_im (θ : ℝ) :
    (Circle.exp (2 * θ) : ℂ).im = 2 * (Real.sin θ * Real.cos θ) := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_two_mul, mul_assoc]

/-- **The map of the plane onto the vectors other than zero of the Möbius bundle**: `(θ, t)`
goes to the vector over the point of angle `2θ` with the coordinate `e^t` times the direction
`moebiusDirection θ`, in the chart at that point. -/
noncomputable def moebiusLift (p : ℝ × ℝ) : TotalSpace ℝ moebiusCore.Fiber :=
  ⟨Circle.exp (2 * p.1), (Real.exp p.2 * moebiusDirection p.1 : ℝ)⟩

/-- The coordinate of `moebiusLift (θ, t)` in the chart `false`, for `cos θ ≠ 0`. -/
theorem moebiusCore_localTriv_false_moebiusLift {p : ℝ × ℝ} (h : Real.cos p.1 ≠ 0) :
    (moebiusCore.localTriv false (moebiusLift p)).2 =
      Real.exp p.2 * realSign (Real.cos p.1) := by
  have hidx : moebiusCore.indexAt (Circle.exp (2 * p.1)) = false :=
    if_neg fun h1 => h ((Circle.coe_exp_two_mul_eq_neg_one_iff p.1).1 h1)
  rw [VectorBundleCore.localTriv_apply]
  change moebiusCore.coordChange (moebiusCore.indexAt (Circle.exp (2 * p.1))) false
    (Circle.exp (2 * p.1)) (Real.exp p.2 * moebiusDirection p.1 : ℝ) = _
  rw [hidx, moebiusCore.coordChange_self false _ (by
    change Circle.exp (2 * p.1) ∈ {z : Circle | (z : ℂ) ≠ -1}
    exact fun h1 => h ((Circle.coe_exp_two_mul_eq_neg_one_iff p.1).1 h1)), moebiusDirection,
    if_neg h]

/-- The coordinate of `moebiusLift (θ, t)` in the chart `true`, for `sin θ ≠ 0`. -/
theorem moebiusCore_localTriv_true_moebiusLift {p : ℝ × ℝ} (h : Real.sin p.1 ≠ 0) :
    (moebiusCore.localTriv true (moebiusLift p)).2 =
      Real.exp p.2 * realSign (Real.sin p.1) := by
  rw [VectorBundleCore.localTriv_apply]
  change moebiusCore.coordChange (moebiusCore.indexAt (Circle.exp (2 * p.1))) true
    (Circle.exp (2 * p.1)) (Real.exp p.2 * moebiusDirection p.1 : ℝ) = _
  by_cases hc : Real.cos p.1 = 0
  · have hidx : moebiusCore.indexAt (Circle.exp (2 * p.1)) = true :=
      if_pos ((Circle.coe_exp_two_mul_eq_neg_one_iff p.1).2 hc)
    rw [hidx, moebiusCore.coordChange_self true _ (by
      change Circle.exp (2 * p.1) ∈ {z : Circle | (z : ℂ) ≠ 1}
      exact fun h1 => h ((Circle.coe_exp_two_mul_eq_one_iff p.1).1 h1)), moebiusDirection,
      if_pos hc]
  · have hidx : moebiusCore.indexAt (Circle.exp (2 * p.1)) = false :=
      if_neg fun h1 => hc ((Circle.coe_exp_two_mul_eq_neg_one_iff p.1).1 h1)
    rw [hidx]
    change (if false = true then ContinuousLinearMap.id ℝ ℝ
      else realSign (Circle.exp (2 * p.1) : ℂ).im • ContinuousLinearMap.id ℝ ℝ)
        (Real.exp p.2 * moebiusDirection p.1 : ℝ) = _
    rw [if_neg (by simp), moebiusDirection, if_neg hc, Circle.coe_exp_two_mul_im,
      realSign_two_mul, realSign_mul]
    change realSign (Real.sin p.1) * realSign (Real.cos p.1) *
      (Real.exp p.2 * realSign (Real.cos p.1)) = _
    rw [mul_comm (Real.exp p.2), ← mul_assoc, mul_assoc (realSign (Real.sin p.1)),
      realSign_mul_self hc, mul_one, mul_comm]

/-- The map of the plane to the Möbius bundle is continuous. -/
theorem continuous_moebiusLift : Continuous moebiusLift := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(Circle.exp.continuous.comp (continuous_const.mul continuous_fst)).continuousAt, ?_⟩
  rw [VectorBundleCore.trivializationAt, VectorBundleCore.localTrivAt]
  by_cases hc : Real.cos p₀.1 = 0
  · have hidx : moebiusCore.indexAt (moebiusLift p₀).proj = true :=
      if_pos ((Circle.coe_exp_two_mul_eq_neg_one_iff p₀.1).2 hc)
    have hs : Real.sin p₀.1 ≠ 0 := by
      intro hs
      have := Real.sin_sq_add_cos_sq p₀.1
      rw [hc, hs] at this
      norm_num at this
    rw [hidx]
    have hev : ∀ᶠ p : ℝ × ℝ in nhds p₀, Real.sin p.1 ≠ 0 :=
      (Real.continuous_sin.comp continuous_fst).continuousAt.eventually_ne hs
    refine ContinuousAt.congr ?_ (hev.mono fun p hp =>
      (moebiusCore_localTriv_true_moebiusLift hp).symm)
    exact (Real.continuous_exp.comp continuous_snd).continuousAt.mul
      (ContinuousAt.comp (f := fun p : ℝ × ℝ => Real.sin p.1) (continuousAt_realSign hs)
        (Real.continuous_sin.comp continuous_fst).continuousAt)
  · have hidx : moebiusCore.indexAt (moebiusLift p₀).proj = false :=
      if_neg fun h1 => hc ((Circle.coe_exp_two_mul_eq_neg_one_iff p₀.1).1 h1)
    rw [hidx]
    have hev : ∀ᶠ p : ℝ × ℝ in nhds p₀, Real.cos p.1 ≠ 0 :=
      (Real.continuous_cos.comp continuous_fst).continuousAt.eventually_ne hc
    refine ContinuousAt.congr ?_ (hev.mono fun p hp =>
      (moebiusCore_localTriv_false_moebiusLift hp).symm)
    exact (Real.continuous_exp.comp continuous_snd).continuousAt.mul
      (ContinuousAt.comp (f := fun p : ℝ × ℝ => Real.cos p.1) (continuousAt_realSign hc)
        (Real.continuous_cos.comp continuous_fst).continuousAt)

/-- The map of the plane to the Möbius bundle has the vectors other than zero as its image. -/
theorem range_moebiusLift : Set.range moebiusLift = deletedSpace ℝ moebiusCore.Fiber := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    change (Real.exp p.2 * moebiusDirection p.1 : ℝ) ≠ 0
    exact mul_ne_zero (Real.exp_ne_zero _) (moebiusDirection_ne_zero _)
  · intro hq
    obtain ⟨z, v⟩ := q
    change ℝ at v
    have hv : v ≠ 0 := hq
    obtain ⟨α, rfl⟩ := Circle.exp_surjective z
    have key : ∀ θ : ℝ, Circle.exp (2 * θ) = Circle.exp α → v * moebiusDirection θ > 0 →
        (⟨Circle.exp α, v⟩ : TotalSpace ℝ moebiusCore.Fiber) ∈ Set.range moebiusLift := by
      intro θ hθ hpos
      refine ⟨(θ, Real.log (v * moebiusDirection θ)), ?_⟩
      unfold moebiusLift
      simp only
      rw [Real.exp_log hpos, mul_assoc, moebiusDirection_mul_self, mul_one]
      exact congrArg (fun z : Circle => (⟨z, v⟩ : TotalSpace ℝ moebiusCore.Fiber)) hθ
    have h1 : Circle.exp (2 * (α / 2)) = Circle.exp α := by
      rw [mul_div_cancel₀ α two_ne_zero]
    have h2 : Circle.exp (2 * (α / 2 + Real.pi)) = Circle.exp α := by
      rw [mul_add, mul_div_cancel₀ α two_ne_zero, Circle.exp_add, Circle.exp_two_pi, mul_one]
    rcases lt_or_gt_of_ne (mul_ne_zero hv (moebiusDirection_ne_zero (α / 2))) with hneg | hpos
    · refine key (α / 2 + Real.pi) h2 ?_
      rw [moebiusDirection_add_pi, mul_neg]
      exact neg_pos.2 hneg
    · exact key (α / 2) h1 hpos

/-- **The deleted space of the Möbius bundle is path-connected**: it is the image of the plane
under a continuous map. -/
instance pathConnectedSpace_deletedSpace_moebius :
    PathConnectedSpace ↥(deletedSpace ℝ moebiusCore.Fiber) := by
  rw [← isPathConnected_iff_pathConnectedSpace, ← range_moebiusLift]
  exact isPathConnected_range continuous_moebiusLift

end Bundle
