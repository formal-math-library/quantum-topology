/-
Coordinates near the edge of an annulus in which the collar height is the second coordinate.
-/
import Canon.Lemmas.Sutured.BoundaryHeight
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Corner coordinates

In the collar coordinates `(x, t)` of an annulus, depth and position across, the levels of the
collar height run out of the annulus and out of the two sides.  The function `cornerPos x t`
completes the height to coordinates: on the boundary it is `max |t| 1`, it is `|t|` away from the
annulus and greater than one in the interior, and with the height it is injective and, off the
boundary, of invertible differential when `x` is small.  So a product surface times an interval,
with its corners, gets the height as the projection to the interval.

## Main definitions

* `Sutured.cornerPos x t`, `Sutured.bandHeight x t`

## Main results

* `Sutured.exists_pos_cornerCoordinates`
-/

open scoped ContDiff
open Set Filter Real
open Topology

noncomputable section

namespace Sutured

/-- The weight of the rounding: one for `u ≤ 3/2` and zero for `u ≥ 2`. -/
def cornerWeight (u : ℝ) : ℝ := 1 - smoothTransition (2 * u - 3)

/-- The square of the corner position, as a function of depth and of the square of the position
across: a rounding of `max u 1`. -/
def cornerRadius (x u : ℝ) : ℝ :=
  1 + ((u - 1) + √((u - 1) ^ 2 + x ^ 2 * cornerWeight u)) / 2

/-- The coordinate completing the height at depth `x` and position `t` across an annulus. -/
def cornerPos (x t : ℝ) : ℝ := √(cornerRadius x (t ^ 2))

/-- The height at depth `x` over the position `t` of a collar. -/
def bandHeight (x t : ℝ) : ℝ := collarHeight (x, Profile.saturate t)

theorem bandHeight_eq (x t : ℝ) :
    bandHeight x t =
      Profile.rise (Profile.saturate t) - x * Profile.slope (Profile.saturate t) := rfl

theorem contDiff_cornerWeight : ContDiff ℝ ∞ cornerWeight :=
  contDiff_const.sub (smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem cornerWeight_nonneg (u : ℝ) : 0 ≤ cornerWeight u :=
  sub_nonneg.2 (smoothTransition.le_one _)

theorem cornerWeight_le_one (u : ℝ) : cornerWeight u ≤ 1 :=
  sub_le_self _ (smoothTransition.nonneg _)

theorem cornerWeight_of_le {u : ℝ} (h : u ≤ 3 / 2) : cornerWeight u = 1 := by
  rw [cornerWeight, smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem cornerWeight_of_ge {u : ℝ} (h : 2 ≤ u) : cornerWeight u = 0 := by
  rw [cornerWeight, smoothTransition.one_of_one_le (by linarith), sub_self]

/-- The radicand is positive off the boundary. -/
theorem cornerRadicand_pos {x : ℝ} (hx : x ≠ 0) (u : ℝ) :
    0 < (u - 1) ^ 2 + x ^ 2 * cornerWeight u := by
  rcases le_or_gt u (3 / 2) with h | h
  · rw [cornerWeight_of_le h, mul_one]
    positivity
  · have := mul_nonneg (sq_nonneg x) (cornerWeight_nonneg u)
    nlinarith

theorem one_le_cornerRadius (x u : ℝ) : 1 ≤ cornerRadius x u := by
  have h := abs_le_sqrt (x := u - 1) (y := (u - 1) ^ 2 + x ^ 2 * cornerWeight u)
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg x) (cornerWeight_nonneg u)))
  rw [cornerRadius]
  linarith [neg_abs_le (u - 1)]

theorem one_lt_cornerRadius {x : ℝ} (hx : x ≠ 0) (u : ℝ) : 1 < cornerRadius x u := by
  rw [cornerRadius]
  rcases le_or_gt u (3 / 2) with h | h
  · have h' : √((u - 1) ^ 2) < √((u - 1) ^ 2 + x ^ 2 * cornerWeight u) :=
      sqrt_lt_sqrt (sq_nonneg _) (by rw [cornerWeight_of_le h, mul_one]; linarith [pow_two_pos_of_ne_zero hx])
    rw [sqrt_sq_eq_abs] at h'
    linarith [neg_abs_le (u - 1)]
  · linarith [sqrt_nonneg ((u - 1) ^ 2 + x ^ 2 * cornerWeight u)]

theorem cornerRadius_zero (u : ℝ) : cornerRadius 0 u = max u 1 := by
  rw [cornerRadius, zero_pow two_ne_zero, zero_mul, add_zero, sqrt_sq_eq_abs]
  rcases le_total u 1 with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
    ring

theorem cornerRadius_of_ge {x u : ℝ} (h : 2 ≤ u) : cornerRadius x u = u := by
  rw [cornerRadius, cornerWeight_of_ge h, mul_zero, add_zero, sqrt_sq (by linarith)]
  ring

theorem cornerRadius_le (x u : ℝ) : cornerRadius x u ≤ max u 1 + |x| := by
  have h : √((u - 1) ^ 2 + x ^ 2 * cornerWeight u) ≤ |u - 1| + |x| := by
    rw [sqrt_le_left (by positivity), add_sq, sq_abs, sq_abs]
    have : x ^ 2 * cornerWeight u ≤ x ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (cornerWeight_le_one u) (sq_nonneg x)
    nlinarith [mul_nonneg (abs_nonneg (u - 1)) (abs_nonneg x)]
  rw [cornerRadius]
  have hx := abs_nonneg x
  rcases le_total u 1 with hu | hu
  · rw [max_eq_right hu]
    rw [abs_of_nonpos (sub_nonpos.2 hu)] at h
    linarith
  · rw [max_eq_left hu]
    rw [abs_of_nonneg (sub_nonneg.2 hu)] at h
    linarith

theorem cornerRadius_mono {x x' : ℝ} (hx : 0 ≤ x) (h : x ≤ x') (u : ℝ) :
    cornerRadius x u ≤ cornerRadius x' u := by
  rw [cornerRadius, cornerRadius]
  have hsq : x ^ 2 ≤ x' ^ 2 := pow_le_pow_left₀ hx h 2
  linarith [sqrt_le_sqrt (add_le_add (le_refl ((u - 1) ^ 2))
    (mul_le_mul_of_nonneg_right hsq (cornerWeight_nonneg u)))]

theorem cornerRadius_lt {x x' u : ℝ} (hu : u ≤ 3 / 2) (hx : 0 ≤ x) (h : x < x') :
    cornerRadius x u < cornerRadius x' u := by
  rw [cornerRadius, cornerRadius, cornerWeight_of_le hu, mul_one, mul_one]
  have hsq : x ^ 2 < x' ^ 2 := pow_lt_pow_left₀ h hx two_ne_zero
  linarith [sqrt_lt_sqrt (x := (u - 1) ^ 2 + x ^ 2) (y := (u - 1) ^ 2 + x' ^ 2) (by positivity)
    (by linarith)]

theorem continuous_cornerPos : Continuous fun p : ℝ × ℝ => cornerPos p.1 p.2 := by
  unfold cornerPos cornerRadius
  have := contDiff_cornerWeight.continuous
  fun_prop

theorem continuous_bandHeight : Continuous fun p : ℝ × ℝ => bandHeight p.1 p.2 :=
  contDiff_collarHeight.continuous.comp
    (continuous_fst.prodMk (Profile.contDiff_saturate.continuous.comp continuous_snd))

theorem cornerPos_neg (x t : ℝ) : cornerPos x (-t) = cornerPos x t := by
  rw [cornerPos, cornerPos, neg_sq]

theorem one_le_cornerPos (x t : ℝ) : 1 ≤ cornerPos x t := by
  rw [cornerPos, one_le_sqrt]
  exact one_le_cornerRadius _ _

theorem one_lt_cornerPos {x : ℝ} (hx : x ≠ 0) (t : ℝ) : 1 < cornerPos x t := by
  rw [cornerPos, ← sqrt_one]
  exact sqrt_lt_sqrt zero_le_one (one_lt_cornerRadius hx _)

/-- On the boundary the position is `max |t| 1`. -/
theorem cornerPos_zero (t : ℝ) : cornerPos 0 t = max |t| 1 := by
  rw [cornerPos, cornerRadius_zero]
  rcases le_total |t| 1 with h | h
  · rw [max_eq_right h, max_eq_right ((sq_le_one_iff_abs_le_one t).2 h), sqrt_one]
  · rw [max_eq_left h, max_eq_left ((one_le_sq_iff_one_le_abs t).2 h), sqrt_sq_eq_abs]

theorem two_le_sq {t : ℝ} (h : 3 / 2 ≤ |t|) : 2 ≤ t ^ 2 := by
  rw [← sq_abs]
  nlinarith

/-- Away from the annulus the position is `|t|`. -/
theorem cornerPos_of_ge {x t : ℝ} (h : 3 / 2 ≤ |t|) : cornerPos x t = |t| := by
  rw [cornerPos, cornerRadius_of_ge (two_le_sq h), sqrt_sq_eq_abs]

theorem cornerPos_lt_three {x t : ℝ} (hx : |x| ≤ 1) (ht : |t| < 3) : cornerPos x t < 3 := by
  rcases le_or_gt (3 / 2) |t| with h | h
  · rw [cornerPos_of_ge h]
    exact ht
  · rw [cornerPos, sqrt_lt' (by norm_num)]
    refine lt_of_le_of_lt (cornerRadius_le x _) ?_
    have h2 : t ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ h (abs_nonneg t) two_ne_zero
    have : max (t ^ 2) 1 ≤ 9 / 4 := max_le (by linarith) (by norm_num)
    linarith

theorem bandHeight_of_abs_le {x t : ℝ} (h : |t| ≤ 3 / 2) :
    bandHeight x t = Profile.rise t - x * Profile.slope t := by
  rw [bandHeight_eq, Profile.saturate_of_abs_le h]

theorem rise_neg (t : ℝ) : Profile.rise (-t) = -Profile.rise t := by
  have h : ∀ a : ℝ, smoothTransition (1 - a) = 1 - smoothTransition a := fun a => by
    have := smoothTransition.pos_denom a
    rw [smoothTransition, smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq,
      add_comm (expNegInvGlue (1 - a)), ← add_div, add_comm, div_self this.ne']
  rw [Profile.rise, Profile.rise, show (-t + 1) / 2 = 1 - (t + 1) / 2 by ring, h]
  ring

theorem saturate_neg (t : ℝ) : Profile.saturate (-t) = -Profile.saturate t := by
  rw [Profile.saturate, Profile.saturate, neg_neg]
  ring

theorem bandHeight_neg (x t : ℝ) : bandHeight x (-t) = -bandHeight x t := by
  have hs : ∀ s : ℝ, Profile.slope (-s) = -Profile.slope s := fun s => by
    rw [Profile.slope, Profile.slope, neg_div, Even.neg_pow (by decide) s]
  rw [bandHeight_eq, bandHeight_eq, saturate_neg, rise_neg, hs]
  ring

theorem bandHeight_zero_right (x : ℝ) : bandHeight x 0 = 0 := by
  rw [bandHeight_of_abs_le (by norm_num), Profile.rise_zero]
  simp [Profile.slope]

theorem saturate_pos {t : ℝ} (h : 0 < t) : 0 < Profile.saturate t := by
  rcases le_or_gt t (3 / 2) with h' | h'
  · rwa [Profile.saturate_of_abs_le (by rwa [abs_of_pos h])]
  · linarith [Profile.three_halves_le_saturate h'.le]

theorem bandHeight_of_one_le {x t : ℝ} (h : 1 ≤ t) :
    bandHeight x t = 1 - x * Profile.slope (Profile.saturate t) := by
  rw [bandHeight_eq, Profile.rise_of_ge]
  rcases le_or_gt t (3 / 2) with h' | h'
  · rwa [Profile.saturate_of_abs_le (by rwa [abs_of_nonneg (zero_le_one.trans h)])]
  · linarith [Profile.three_halves_le_saturate h'.le]

/-- The position depends on `t` strictly through the square when the depth is small, and the
partial derivative in the square is positive. -/
theorem exists_pos_cornerRadius :
    ∃ ε > 0, ∀ x, 0 < x → x < ε → ∀ u, ∃ d > 0, HasDerivAt (cornerRadius x) d u := by
  have hc : Continuous (deriv cornerWeight) := contDiff_cornerWeight.continuous_deriv (by simp)
  obtain ⟨u₀, -, hmin⟩ := (isCompact_Icc (a := (5 / 4 : ℝ)) (b := 3)).exists_isMinOn
    ⟨2, by norm_num, by norm_num⟩ hc.continuousOn
  set B := max 1 (-deriv cornerWeight u₀)
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨(2 * B)⁻¹, inv_pos.2 (by linarith), fun x hx0 hx u => ?_⟩
  set R : ℝ → ℝ := fun v => (v - 1) ^ 2 + x ^ 2 * cornerWeight v
  have hR : 0 < R u := cornerRadicand_pos hx0.ne' u
  have hR' : HasDerivAt R (2 * (u - 1) + x ^ 2 * deriv cornerWeight u) u := by
    refine ((((hasDerivAt_id u).sub_const 1).fun_pow 2).add
      (((contDiff_cornerWeight.differentiable (by simp)) u).hasDerivAt.const_mul (x ^ 2))
      ).congr_deriv ?_
    simp
  refine ⟨_, ?_, (((hasDerivAt_id u).sub_const 1).add (hR'.sqrt hR.ne')).div_const 2
    |>.const_add 1⟩
  have hs : 0 < √(R u) := sqrt_pos.2 hR
  suffices h : 0 < 2 * √(R u) + (2 * (u - 1) + x ^ 2 * deriv cornerWeight u) by
    rw [show (1 + (2 * (u - 1) + x ^ 2 * deriv cornerWeight u) / (2 * √(R u))) / 2 =
      (2 * √(R u) + (2 * (u - 1) + x ^ 2 * deriv cornerWeight u)) / (4 * √(R u)) by
        field_simp; ring]
    positivity
  by_cases hu : 5 / 4 ≤ u
  · have hs' : u - 1 ≤ √(R u) := (le_abs_self _).trans (abs_le_sqrt
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg x) (cornerWeight_nonneg u))))
    have hd : -B ≤ deriv cornerWeight u := by
      rcases le_or_gt u 3 with h3 | h3
      · have h := hmin ⟨hu, h3⟩
        linarith [le_max_right 1 (-deriv cornerWeight u₀), show deriv cornerWeight u₀ ≤
          deriv cornerWeight u from h]
      · rw [show deriv cornerWeight u = 0 from ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
          (by filter_upwards [Ioi_mem_nhds (show 2 < u by linarith)] with v hv
              exact cornerWeight_of_ge (le_of_lt hv))).deriv]
        linarith
    have hxB : x * B < 1 / 2 := by
      rw [← one_div, lt_div_iff₀ (by linarith)] at hx
      linarith
    have hx1 : x < 1 := lt_of_le_of_lt (le_mul_of_one_le_right hx0.le hB) (by linarith)
    have h3 : x ^ 2 * B < 1 / 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg x)]
  · push Not at hu
    rw [show deriv cornerWeight u = 0 from ((hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds (show u < 3 / 2 by linarith)] with v hv
          exact cornerWeight_of_le (le_of_lt hv))).deriv, mul_zero, add_zero]
    have h' : √((u - 1) ^ 2) < √(R u) := sqrt_lt_sqrt (sq_nonneg _) (by
      simp only [R, cornerWeight_of_le (show u ≤ 3 / 2 by linarith), mul_one]
      linarith [pow_two_pos_of_ne_zero hx0.ne'])
    rw [sqrt_sq_eq_abs] at h'
    linarith [neg_abs_le (u - 1)]

/-- The depth up to which the height increases across the annulus. -/
theorem exists_pos_increase_across :
    ∃ ε > 0, (∀ x t, 0 < x → x < ε → |t| ≤ 3 / 2 →
      0 < deriv Profile.rise t - x * deriv Profile.slope t) := by
  obtain ⟨ε, hε, h⟩ := Profile.exists_pos_increase
  refine ⟨ε, hε, fun x t hx0 hx ht => ?_⟩
  rcases le_or_gt |t| 1 with h1 | h1
  · have := h x t hx0.le hx (Or.inl hx0.ne')
    rwa [Profile.outward_of_abs_le h1, Profile.band_of_abs_le h1, zero_mul, zero_add,
      one_mul] at this
  · have := mul_neg_of_pos_of_neg hx0 (Profile.deriv_slope_neg (t := t) (by linarith))
    linarith [Profile.deriv_rise_nonneg t]

theorem hasDerivAt_bandHeight (x t : ℝ) :
    HasDerivAt (bandHeight x) ((deriv Profile.rise (Profile.saturate t) -
      x * deriv Profile.slope (Profile.saturate t)) * deriv Profile.saturate t) t :=
  (((Profile.contDiff_rise.differentiable (by simp) _).hasDerivAt.sub
    ((Profile.contDiff_slope.differentiable (by simp) _).hasDerivAt.const_mul x)).comp t
      (Profile.contDiff_saturate.differentiable (by simp) t).hasDerivAt)

theorem deriv_saturate_eq_one {t : ℝ} (h : |t| < 3 / 2) : deriv Profile.saturate t = 1 :=
  ((hasDerivAt_id t).congr_of_eventuallyEq (by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with s hs
    exact Profile.saturate_of_abs_le (le_of_lt hs))).deriv

/-- The height determines the position across near the annulus at small positive depth. -/
theorem strictMonoOn_bandHeight {ε : ℝ} (hε : ∀ x t, 0 < x → x < ε → |t| ≤ 3 / 2 →
      0 < deriv Profile.rise t - x * deriv Profile.slope t) {x : ℝ} (hx0 : 0 < x) (hx : x < ε) :
    StrictMonoOn (bandHeight x) (Icc (-(3 / 2)) (3 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t _ => (hasDerivAt_bandHeight x t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  have h' : |t| < 3 / 2 := abs_lt.2 ht
  rw [(hasDerivAt_bandHeight x t).deriv, deriv_saturate_eq_one h', mul_one,
    Profile.saturate_of_abs_le h'.le]
  exact hε x t hx0 hx h'.le

theorem strictMonoOn_rise : StrictMonoOn Profile.rise (Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    Profile.contDiff_rise.continuous.continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  exact Profile.deriv_rise_pos ht.1 ht.2

theorem bandHeight_zero_left (t : ℝ) : bandHeight 0 t = Profile.rise (Profile.saturate t) := by
  rw [bandHeight_eq, zero_mul, sub_zero]

/-- The differential of a function on the plane by its two partial derivatives. -/
theorem fderiv_apply_eq_partial {F : ℝ × ℝ → ℝ} {x t a b : ℝ}
    (hF : DifferentiableAt ℝ F (x, t)) (ha : HasDerivAt (fun s => F (s, t)) a x)
    (hb : HasDerivAt (fun s => F (x, s)) b t) (v : ℝ × ℝ) :
    fderiv ℝ F (x, t) v = v.1 * a + v.2 * b := by
  have hA : fderiv ℝ F (x, t) (1, 0) = a :=
    (hF.hasFDerivAt.comp_hasDerivAt x
      (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x t))).unique ha
  have hB : fderiv ℝ F (x, t) (0, 1) = b :=
    (hF.hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id' t))).unique hb
  rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
    map_smul, hA, hB]
  simp

theorem contDiffAt_cornerPos {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => cornerPos p.1 p.2) (x, t) := by
  have hu : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.2 ^ 2) (x, t) := contDiffAt_snd.pow 2
  have hR : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ => (p.2 ^ 2 - 1) ^ 2 + p.1 ^ 2 * cornerWeight (p.2 ^ 2)) (x, t) :=
    ((hu.sub contDiffAt_const).pow 2).add ((contDiffAt_fst.pow 2).mul
      (contDiff_cornerWeight.contDiffAt.comp (x, t) hu))
  exact (contDiffAt_const.add (((hu.sub contDiffAt_const).add
    (hR.sqrt (cornerRadicand_pos hx _).ne')).div_const 2)).sqrt
      (zero_lt_one.trans_le (one_le_cornerRadius _ _)).ne'

theorem contDiff_bandHeight : ContDiff ℝ ∞ fun p : ℝ × ℝ => bandHeight p.1 p.2 :=
  contDiff_collarHeight.comp
    (contDiff_fst.prodMk (Profile.contDiff_saturate.comp contDiff_snd))

/-- **Corner coordinates.**  For small depth the corner position and the height determine depth
and position across, the height has the sign of the position across and, off the boundary, the
differential of the pair is injective. -/
theorem exists_pos_cornerCoordinates :
    ∃ ε > 0, ε ≤ 1 ∧
      (∀ x t, 0 ≤ x → x < ε → 0 < t → 0 < bandHeight x t) ∧
      InjOn (fun p : ℝ × ℝ => (cornerPos p.1 p.2, bandHeight p.1 p.2))
        (Ico 0 ε ×ˢ univ) ∧
      ∀ x t, 0 < x → x < ε → Function.Injective
        (fderiv ℝ (fun p : ℝ × ℝ => (cornerPos p.1 p.2, bandHeight p.1 p.2)) (x, t)) := by
  obtain ⟨ε₁, hε₁, hQ⟩ := exists_pos_cornerRadius
  obtain ⟨ε₂, hε₂, hH⟩ := exists_pos_increase_across
  set ε := min (min ε₁ ε₂) 1
  have h1 : ∀ {x : ℝ}, x < ε → x < ε₁ := fun h =>
    h.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : ∀ {x : ℝ}, x < ε → x < ε₂ := fun h =>
    h.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hQmono : ∀ {x : ℝ}, 0 < x → x < ε → StrictMono (cornerRadius x) := fun {x} h0 h =>
    strictMono_of_deriv_pos fun u => by
      obtain ⟨d, hd, hd'⟩ := hQ x h0 (h1 h) u
      rwa [hd'.deriv]
  have hpos : ∀ x t, 0 ≤ x → x < ε → 0 < t → 0 < bandHeight x t := by
    intro x t hx0 hx ht
    rcases le_or_gt 1 t with h | h
    · rw [bandHeight_of_one_le h, sub_pos]
      have hs : Profile.slope (Profile.saturate t) ≤ 1 :=
        (le_abs_self _).trans (Profile.abs_slope_le _)
      exact (mul_le_of_le_one_right hx0 hs).trans_lt (hx.trans_le (min_le_right _ _))
    · rcases hx0.eq_or_lt with rfl | hx0
      · rw [bandHeight_zero_left, Profile.saturate_of_abs_le (by rw [abs_of_pos ht]; linarith),
          ← Profile.rise_zero]
        exact strictMonoOn_rise ⟨by norm_num, by norm_num⟩ ⟨by linarith, h.le⟩ ht
      · rw [← bandHeight_zero_right x]
        exact strictMonoOn_bandHeight hH hx0 (h2 hx) ⟨by norm_num, by norm_num⟩
          ⟨by linarith, by linarith⟩ ht
  have hsign : ∀ {x t : ℝ}, 0 ≤ x → x < ε →
      (0 < bandHeight x t ↔ 0 < t) ∧ (bandHeight x t = 0 ↔ t = 0) := by
    intro x t hx0 hx
    rcases lt_trichotomy t 0 with h | rfl | h
    · have := hpos x (-t) hx0 hx (neg_pos.2 h)
      rw [bandHeight_neg] at this
      exact ⟨iff_of_false (by linarith) (by linarith), iff_of_false (by linarith) h.ne⟩
    · simp [bandHeight_zero_right]
    · have := hpos x t hx0 hx h
      exact ⟨iff_of_true this h, iff_of_false this.ne' h.ne'⟩
  -- the half `t ≥ 0`
  have key : ∀ x₁ t₁ x₂ t₂ : ℝ, 0 ≤ x₁ → x₁ ≤ x₂ → x₂ < ε → 0 ≤ t₁ → 0 ≤ t₂ →
      cornerPos x₁ t₁ = cornerPos x₂ t₂ → bandHeight x₁ t₁ = bandHeight x₂ t₂ →
      x₁ = x₂ ∧ t₁ = t₂ := by
    intro x₁ t₁ x₂ t₂ hx₁ hx hx₂ ht₁ ht₂ hP hB
    have hQeq : cornerRadius x₁ (t₁ ^ 2) = cornerRadius x₂ (t₂ ^ 2) :=
      (sqrt_inj (zero_le_one.trans (one_le_cornerRadius _ _))
        (zero_le_one.trans (one_le_cornerRadius _ _))).1 hP
    have hlt : ∀ {x t : ℝ}, 0 ≤ x → x < ε → t ^ 2 < 2 → cornerRadius x (t ^ 2) < 2 := by
      intro x t h0 hxε ht
      rcases h0.eq_or_lt with rfl | h0
      · rw [cornerRadius_zero]
        exact max_lt ht one_lt_two
      · exact (hQmono h0 hxε ht).trans_eq (cornerRadius_of_ge le_rfl)
    have h34 : ∀ {t : ℝ}, 0 ≤ t → t ^ 2 < 2 → t < 3 / 2 := fun h0 h => by
      by_contra h'
      exact absurd (two_le_sq (by rw [abs_of_nonneg h0]; linarith)) (not_le.2 h)
    by_cases hbig : 2 ≤ t₁ ^ 2
    · have h2' : 2 ≤ t₂ ^ 2 := by
        by_contra h
        have := hlt (hx₁.trans hx) hx₂ (not_le.1 h)
        rw [← hQeq, cornerRadius_of_ge hbig] at this
        linarith
      rw [cornerRadius_of_ge hbig, cornerRadius_of_ge h2'] at hQeq
      obtain rfl : t₁ = t₂ := (pow_left_inj₀ ht₁ ht₂ two_ne_zero).1 hQeq
      refine ⟨?_, rfl⟩
      have ht : 1 ≤ t₁ := by nlinarith
      rw [bandHeight_of_one_le ht, bandHeight_of_one_le ht, sub_right_inj] at hB
      exact mul_right_cancel₀ (Profile.slope_pos (saturate_pos (by linarith))).ne' hB
    · have h1' : t₁ ^ 2 < 2 := not_le.1 hbig
      have h2' : t₂ ^ 2 < 2 := by
        by_contra h
        have := hlt hx₁ (hx.trans_lt hx₂) h1'
        rw [hQeq, cornerRadius_of_ge (not_lt.1 h)] at this
        linarith [not_lt.1 h]
      have b1 := h34 ht₁ h1'
      have b2 := h34 ht₂ h2'
      rcases hx.eq_or_lt with rfl | hlt'
      · refine ⟨rfl, ?_⟩
        rcases hx₁.eq_or_lt with rfl | hx₁
        · rw [bandHeight_zero_left, bandHeight_zero_left,
            Profile.saturate_of_abs_le (by rw [abs_of_nonneg ht₁]; linarith),
            Profile.saturate_of_abs_le (by rw [abs_of_nonneg ht₂]; linarith)] at hB
          rw [cornerRadius_zero, cornerRadius_zero] at hQeq
          rcases le_or_gt t₁ 1 with a | a <;> rcases le_or_gt t₂ 1 with b | b
          · exact strictMonoOn_rise.injOn ⟨by linarith, a⟩ ⟨by linarith, b⟩ hB
          · rw [max_eq_right ((sq_le_one_iff₀ ht₁).2 a),
              max_eq_left ((one_le_sq_iff₀ ht₂).2 b.le)] at hQeq
            nlinarith
          · rw [max_eq_left ((one_le_sq_iff₀ ht₁).2 a.le),
              max_eq_right ((sq_le_one_iff₀ ht₂).2 b)] at hQeq
            nlinarith
          · rw [max_eq_left ((one_le_sq_iff₀ ht₁).2 a.le),
              max_eq_left ((one_le_sq_iff₀ ht₂).2 b.le)] at hQeq
            exact (pow_left_inj₀ ht₁ ht₂ two_ne_zero).1 hQeq
        · exact (strictMonoOn_bandHeight hH hx₁ (h2 hx₂)).injOn ⟨by linarith, b1.le⟩
            ⟨by linarith, b2.le⟩ hB
      · exfalso
        have hx2pos : 0 < x₂ := hx₁.trans_lt hlt'
        rcases ht₁.eq_or_lt with rfl | ht₁
        · rw [bandHeight_zero_right] at hB
          obtain rfl := (hsign (hx₁.trans hx) hx₂).2.1 hB.symm
          simp only [zero_pow two_ne_zero] at hQeq
          exact (cornerRadius_lt (by norm_num) hx₁ hlt').ne hQeq
        · have hdec : bandHeight x₂ t₁ < bandHeight x₁ t₁ := by
            rw [bandHeight_eq, bandHeight_eq]
            linarith [mul_lt_mul_of_pos_right hlt' (Profile.slope_pos (saturate_pos ht₁))]
          rw [hB] at hdec
          have htt : t₁ < t₂ := (strictMonoOn_bandHeight hH hx2pos (h2 hx₂)).lt_iff_lt
            ⟨by linarith, b1.le⟩ ⟨by linarith, b2.le⟩ |>.1 hdec
          have := ((cornerRadius_mono hx₁ hx (t₁ ^ 2)).trans_lt
            (hQmono hx2pos hx₂ (pow_lt_pow_left₀ htt ht₁.le two_ne_zero)))
          exact this.ne hQeq
  refine ⟨ε, lt_min (lt_min hε₁ hε₂) one_pos, min_le_right _ _, hpos, ?_, fun x t hx0 hx => ?_⟩
  · rintro ⟨x₁, t₁⟩ ⟨hx₁, -⟩ ⟨x₂, t₂⟩ ⟨hx₂, -⟩ h
    obtain ⟨hP, hB⟩ := Prod.ext_iff.1 h
    simp only at hP hB
    have sym : ∀ a s b r : ℝ, 0 ≤ a → a < ε → 0 ≤ b → b < ε → 0 ≤ s → 0 ≤ r →
        cornerPos a s = cornerPos b r → bandHeight a s = bandHeight b r → a = b ∧ s = r := by
      intro a s b r ha ha' hb hb' hs hr e1 e2
      rcases le_total a b with h | h
      · exact key a s b r ha h hb' hs hr e1 e2
      · obtain ⟨e, e'⟩ := key b r a s hb h ha' hr hs e1.symm e2.symm
        exact ⟨e.symm, e'.symm⟩
    have hs₁ := hsign (t := t₁) hx₁.1 hx₁.2
    have hs₂ := hsign (t := t₂) hx₂.1 hx₂.2
    rcases le_or_gt 0 t₁ with a | a
    · have b : 0 ≤ t₂ := by
        rcases a.eq_or_lt with rfl | a
        · exact (hs₂.2.1 (hB ▸ hs₁.2.2 rfl)).ge
        · exact (hs₂.1.1 (hB ▸ hs₁.1.2 a)).le
      obtain ⟨e, e'⟩ := sym _ _ _ _ hx₁.1 hx₁.2 hx₂.1 hx₂.2 a b hP hB
      exact Prod.ext e e'
    · have b : t₂ < 0 := by
        refine lt_of_not_ge fun b => ?_
        rcases b.eq_or_lt with rfl | b
        · exact a.ne (hs₁.2.1 (hB.trans (hs₂.2.2 rfl)))
        · exact absurd (hs₁.1.1 (hB ▸ hs₂.1.2 b)) a.not_gt
      obtain ⟨e, e'⟩ := sym x₁ (-t₁) x₂ (-t₂) hx₁.1 hx₁.2 hx₂.1 hx₂.2 (by linarith)
        (by linarith) (by rw [cornerPos_neg, cornerPos_neg, hP])
        (by rw [bandHeight_neg, bandHeight_neg, hB])
      exact Prod.ext e (neg_injective e')
  · -- the determinant
    obtain ⟨d, hd, hd'⟩ := hQ x hx0 (h1 hx) (t ^ 2)
    set P := cornerRadius x (t ^ 2) with hPdef
    have hP0 : 0 < P := zero_lt_one.trans_le (one_le_cornerRadius _ _)
    set w := cornerWeight (t ^ 2) with hw
    set s := √((t ^ 2 - 1) ^ 2 + x ^ 2 * w) with hs
    have hs0 : 0 < s := sqrt_pos.2 (cornerRadicand_pos hx0.ne' _)
    have hax : HasDerivAt (fun r => cornerPos r t) (x * w / (2 * s) / (2 * √P)) x := by
      have h := (((hasDerivAt_pow 2 x).mul_const w).const_add ((t ^ 2 - 1) ^ 2)).sqrt
        (cornerRadicand_pos hx0.ne' _).ne'
      refine (((h.const_add (t ^ 2 - 1)).div_const 2).const_add 1).sqrt hP0.ne' |>.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, hPdef, cornerRadius, hs, hw]
      ring
    have hat : HasDerivAt (fun r => cornerPos x r) (2 * t * d / (2 * √P)) t := by
      have h := (HasDerivAt.comp (h := fun r : ℝ => r ^ 2) t hd' (hasDerivAt_pow 2 t)).sqrt hP0.ne'
      refine h.congr_deriv ?_
      simp only [← hPdef, Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have hbx : HasDerivAt (fun r => bandHeight r t) (-Profile.slope (Profile.saturate t)) x := by
      have h : HasDerivAt (fun r => Profile.rise (Profile.saturate t) -
          r * Profile.slope (Profile.saturate t)) (-Profile.slope (Profile.saturate t)) x :=
        (((hasDerivAt_id' x).mul_const _).const_sub _).congr_deriv (by simp)
      exact h
    have hbt := hasDerivAt_bandHeight x t
    set e := (deriv Profile.rise (Profile.saturate t) -
      x * deriv Profile.slope (Profile.saturate t)) * deriv Profile.saturate t with he
    have hF₁ : DifferentiableAt ℝ (fun p : ℝ × ℝ => cornerPos p.1 p.2) (x, t) :=
      (contDiffAt_cornerPos hx0.ne' t).differentiableAt (by simp)
    have hF₂ : DifferentiableAt ℝ (fun p : ℝ × ℝ => bandHeight p.1 p.2) (x, t) :=
      contDiff_bandHeight.contDiffAt.differentiableAt (by simp)
    have hslope : ∀ {r : ℝ}, r ≠ 0 → 0 < r * Profile.slope (Profile.saturate r) := fun {r} hr => by
      rcases hr.lt_or_gt with h | h
      · have h' := saturate_pos (neg_pos.2 h)
        rw [saturate_neg, neg_pos] at h'
        exact mul_pos_of_neg_of_neg h (Profile.slope_neg h')
      · exact mul_pos h (Profile.slope_pos (saturate_pos h))
    have hdet : 0 < x * w / (2 * s) * e + 2 * d * (t * Profile.slope (Profile.saturate t)) := by
      by_cases hbig : 2 ≤ t ^ 2
      · rw [hw, cornerWeight_of_ge hbig]
        have h := hslope (show t ≠ 0 from fun h => by rw [h] at hbig; norm_num at hbig)
        simp only [mul_zero, zero_div, zero_mul, zero_add]
        positivity
      · have ht : |t| < 3 / 2 := by
          by_contra h'
          exact hbig (two_le_sq (not_lt.1 h'))
        have he' : 0 < e := by
          rw [he, deriv_saturate_eq_one ht, mul_one, Profile.saturate_of_abs_le ht.le]
          exact hH x t hx0 (h2 hx) ht.le
        rcases eq_or_ne t 0 with rfl | ht0
        · rw [hw, cornerWeight_of_le (by norm_num)]
          simp only [zero_mul, mul_zero, add_zero, mul_one]
          positivity
        · have := hslope ht0
          have hw0 : 0 ≤ w := cornerWeight_nonneg _
          positivity
    intro v v' hv
    rw [← sub_eq_zero] at hv ⊢
    rw [← map_sub, hF₁.fderiv_prodMk hF₂, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero,
      fderiv_apply_eq_partial hF₁ hax hat, fderiv_apply_eq_partial hF₂ hbx hbt] at hv
    obtain ⟨e1, e2⟩ := hv
    set a := (v - v').1
    set b := (v - v').2
    have hs2 : 0 < 2 * √P := by positivity
    have e1' : a * (x * w / (2 * s)) + b * (2 * t * d) = 0 := by
      field_simp at e1 ⊢
      linarith
    have hb : b = 0 := by
      have h : b * (x * w / (2 * s) * e + 2 * d * (t * Profile.slope (Profile.saturate t))) = 0 := by
        linear_combination (x * w / (2 * s)) * e2 + Profile.slope (Profile.saturate t) * e1'
      exact (mul_eq_zero.1 h).resolve_right hdet.ne'
    have ha : a = 0 := by
      have h : a * (x * w / (2 * s) * e + 2 * d * (t * Profile.slope (Profile.saturate t))) = 0 := by
        linear_combination e * e1' - 2 * t * d * e2
      exact (mul_eq_zero.1 h).resolve_right hdet.ne'
    exact Prod.ext ha hb

end Sutured
