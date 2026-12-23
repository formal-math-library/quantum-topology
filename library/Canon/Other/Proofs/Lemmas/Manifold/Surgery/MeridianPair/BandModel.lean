import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSquare
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# An explicit band from a line to a circle beside it

In coordinates `(y, w, x)` the band lies in the plane `x = 0` on the rays from `(0, -1)`, between
the line `w = 3` and the circle of radius two. The band sum of the line with the circle follows
the detour: the line outside `|y| ≤ 2`, the lower half of the circle within.

## Main definitions

* `Canon.SlideModel.box`, `baseCircle`, `detour`, `detourLine`
* `Canon.SlideModel.bandMap`: the chart of the band.

## Main results

* `Canon.SlideModel.bandMap_line_iff`, `bandMap_circle_iff`, `ne_zero_of_bandMap_eq_detour`: what
  the cube of the band holds of the line, the circle and the detour.
* `Canon.SlideModel.exists_bandMap_eq_line`, `exists_bandMap_eq_detour`, `circle_cases`: what of
  them the cube covers.
-/

noncomputable section

open Set Function Real
open scoped ContDiff

namespace Canon.SlideModel

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The part of the coordinates in use: a box without a thin rod about the axis. -/
def box : Set E3 := {q | |q 0| < 400 ∧ |q 1| < 50 ∧ |q 2| < 1 ∧ 1 / 100 < q 0 ^ 2 + q 1 ^ 2}

/-- The unit circle in the plane of the band. -/
def baseCircle (t : ℝ) : E3 := !₂[cos (2 * π * t), sin (2 * π * t), 0]

/-- The cut-off of the detour. -/
def detourStep (y : ℝ) : ℝ :=
  smoothTransition ((y ^ 2 - (19 / 10) ^ 2) / ((39 / 20) ^ 2 - (19 / 10) ^ 2))

/-- The height of the detour: three, but the lower half of the circle within `|y| ≤ 1.9`. -/
def detour (y : ℝ) : ℝ := detourStep y * 3 + (1 - detourStep y) * -√(4 - y ^ 2)

/-- The detour in the box. -/
def detourLine : Set E3 := {q | |q 0| < 400 ∧ q 1 = detour (q 0) ∧ q 2 = 0}

lemma detourStep_eq_zero {y : ℝ} (h : |y| ≤ 19 / 10) : detourStep y = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [sq_abs y, abs_nonneg y]) (by norm_num))

lemma detourStep_eq_one {y : ℝ} (h : 39 / 20 ≤ |y|) : detourStep y = 1 :=
  smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by norm_num)]; nlinarith [sq_abs y, abs_nonneg y])

lemma detour_eq_neg_sqrt {y : ℝ} (h : |y| ≤ 19 / 10) : detour y = -√(4 - y ^ 2) := by
  simp [detour, detourStep_eq_zero h]

lemma detour_of_le {y : ℝ} (h : 39 / 20 ≤ |y|) : detour y = 3 := by
  simp [detour, detourStep_eq_one h]

lemma detour_zero : detour 0 = -2 := by
  rw [detour_eq_neg_sqrt (by norm_num), show (4 : ℝ) - 0 ^ 2 = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

lemma contDiff_detour : ContDiff ℝ ∞ detour := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : |y| < 2
  · have hs : ContDiff ℝ ∞ detourStep := smoothTransition.contDiff.comp
      (((contDiff_id.pow 2).sub contDiff_const).div_const _)
    exact (hs.mul contDiff_const).contDiffAt.add ((contDiff_const.sub hs).contDiffAt.mul
      (((contDiff_const.sub (contDiff_id.pow 2)).contDiffAt.sqrt
        (show 4 - y ^ 2 ≠ 0 by nlinarith [sq_abs y, abs_nonneg y])).neg))
  · refine contDiffAt_const (c := (3 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually_const_lt
      (show (39 / 20 : ℝ) < |y| by linarith)] with z hz
    exact detour_of_le hz.le

lemma abs_detour_le (y : ℝ) : |detour y| ≤ 3 := by
  have h0 : 0 ≤ detourStep y := smoothTransition.nonneg _
  have h1 : detourStep y ≤ 1 := smoothTransition.le_one _
  have h2 : √(4 - y ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have h3 := Real.sqrt_nonneg (4 - y ^ 2)
  rw [abs_le, detour]
  constructor <;> nlinarith

/-- The detour runs outside the unit circle. -/
lemma one_lt_sq_add_sq_detour (y : ℝ) : 1 < y ^ 2 + detour y ^ 2 := by
  rcases le_or_gt |y| (19 / 10) with h | h
  · rw [detour_eq_neg_sqrt h, neg_sq, Real.sq_sqrt (by nlinarith [sq_abs y, abs_nonneg y])]
    linarith
  · nlinarith [sq_abs y, sq_nonneg (detour y)]

lemma detourLine_subset_box : detourLine ⊆ box := fun q hq => by
  refine ⟨hq.1, hq.2.1 ▸ (abs_detour_le _).trans_lt (by norm_num), by simp [hq.2.2], ?_⟩
  rw [hq.2.1]
  linarith [one_lt_sq_add_sq_detour (q 0)]

/-- The squashing of the line onto the open unit interval. -/
def squash (k u : ℝ) : ℝ := u / √(k + u ^ 2)

/-- Its inverse. -/
def unsquash (k v : ℝ) : ℝ := √k * v / √(1 - v ^ 2)

lemma contDiff_squash {k : ℝ} (hk : 0 < k) : ContDiff ℝ ∞ (squash k) :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun u => by positivity)
    fun u => by positivity

lemma squash_sq_lt_one {k : ℝ} (hk : 0 < k) (u : ℝ) : squash k u ^ 2 < 1 := by
  rw [squash, div_pow, Real.sq_sqrt (by positivity), div_lt_one (by positivity)]
  linarith

lemma unsquash_squash {k : ℝ} (hk : 0 < k) (u : ℝ) : unsquash k (squash k u) = u := by
  have h : (0 : ℝ) < k + u ^ 2 := by positivity
  rw [unsquash, show 1 - squash k u ^ 2 = k / (k + u ^ 2) by
    rw [squash, div_pow, Real.sq_sqrt h.le]; field_simp; ring, Real.sqrt_div hk.le, squash]
  field_simp

lemma squash_unsquash {k : ℝ} (hk : 0 < k) {v : ℝ} (hv : v ^ 2 < 1) :
    squash k (unsquash k v) = v := by
  have h : (0 : ℝ) < 1 - v ^ 2 := sub_pos.2 hv
  rw [squash, show k + unsquash k v ^ 2 = k / (1 - v ^ 2) by
    rw [unsquash, div_pow, mul_pow, Real.sq_sqrt hk.le, Real.sq_sqrt h.le]; field_simp; ring,
    Real.sqrt_div hk.le, unsquash]
  field_simp

lemma abs_unsquash_le {k v : ℝ} (hk : 0 < k) (hv : v ^ 2 ≤ 4 / (k + 4)) : |unsquash k v| ≤ 2 := by
  rw [le_div_iff₀ (by positivity)] at hv
  have h : (0 : ℝ) < 1 - v ^ 2 := by nlinarith
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  rw [unsquash, div_pow, mul_pow, Real.sq_sqrt hk.le, Real.sq_sqrt h.le, div_le_iff₀ h]
  nlinarith

lemma squash_zero (k : ℝ) : squash k 0 = 0 := by simp [squash]

lemma squash_eq_zero {k u : ℝ} (hk : 0 < k) : squash k u = 0 ↔ u = 0 :=
  ⟨fun h => by simpa [unsquash] using (unsquash_squash hk u).symm.trans (congrArg _ h),
    fun h => h ▸ squash_zero k⟩

/-- The distance, along the ray of slope `t` from `(0, -1)`, to the circle. -/
def rayLength (t : ℝ) : ℝ := (1 + √(4 + 3 * t ^ 2)) / (1 + t ^ 2)

lemma rayLength_pos (t : ℝ) : 0 < rayLength t := by
  unfold rayLength; positivity

lemma rayLength_le (t : ℝ) : rayLength t ≤ 3 := by
  rw [rayLength, div_le_iff₀ (by positivity)]
  have : √(4 + 3 * t ^ 2) ≤ 2 + 3 * t ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg t]
  linarith

lemma three_div_le_rayLength (t : ℝ) : 3 / (1 + t ^ 2) ≤ rayLength t := by
  rw [rayLength]
  gcongr
  have : (2 : ℝ) ≤ √(4 + 3 * t ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])
  linarith

lemma contDiff_rayLength : ContDiff ℝ ∞ rayLength :=
  (contDiff_const.add ((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).sqrt
    fun t => by positivity)).div (contDiff_const.add (contDiff_id.pow 2))
      fun t => by positivity

/-- A point of the ray is on the circle exactly at that distance. -/
lemma eq_rayLength_iff {t l : ℝ} (hl : 0 < l) :
    (t * l) ^ 2 + (l - 1) ^ 2 = 4 ↔ l = rayLength t := by
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 4 + 3 * t ^ 2 by positivity)
  have hR : rayLength t * (1 + t ^ 2) = 1 + √(4 + 3 * t ^ 2) := by
    rw [rayLength]; field_simp
  constructor
  · intro h
    have h3 : ((1 + t ^ 2) * l - 1) ^ 2 = √(4 + 3 * t ^ 2) ^ 2 := by rw [h2]; nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
    · exact mul_right_cancel₀ h1.ne' (by rw [hR]; linarith)
    · have h4 : 1 < √(4 + 3 * t ^ 2) := Real.lt_sqrt_of_sq_lt (by nlinarith [sq_nonneg t])
      exact absurd h (by intro h; nlinarith [mul_pos h1 hl])
  · rintro rfl
    have : ((1 + t ^ 2) * rayLength t - 1) ^ 2 = 4 + 3 * t ^ 2 := by
      rw [mul_comm, hR, add_sub_cancel_left, h2]
    nlinarith

lemma log_rayLength_neg (t : ℝ) : log (rayLength t / 4) < 0 :=
  log_neg (by linarith [rayLength_pos t]) (by linarith [rayLength_le t])

/-- The distance along the ray of slope `t` at the share `s` of the way from the line to the
circle. -/
def bandRay (t s : ℝ) : ℝ := 4 * exp (s * log (rayLength t / 4))

lemma bandRay_pos (t s : ℝ) : 0 < bandRay t s := by unfold bandRay; positivity

lemma bandRay_zero (t : ℝ) : bandRay t 0 = 4 := by simp [bandRay]

lemma bandRay_one (t : ℝ) : bandRay t 1 = rayLength t := by
  rw [bandRay, one_mul, exp_log (by linarith [rayLength_pos t])]; ring

lemma bandRay_injective (t : ℝ) : Injective (bandRay t) := fun a b h =>
  mul_right_cancel₀ (log_rayLength_neg t).ne
    (exp_injective (mul_left_cancel₀ (by norm_num) h))

/-- The chart of the band, flattened to thickness `δ`. -/
def bandMap (δ : ℝ) (q : E3) : E3 :=
  !₂[9 * squash 5 (q 1) * bandRay (9 * squash 5 (q 1)) (1 / 2 + squash 3 (q 0)),
    bandRay (9 * squash 5 (q 1)) (1 / 2 + squash 3 (q 0)) - 1, δ * squash 1 (q 2)]

variable {δ : ℝ}

lemma contDiff_bandMap (δ : ℝ) : ContDiff ℝ ∞ (bandMap δ) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  have ht : ContDiff ℝ ∞ fun q : E3 => 9 * squash 5 (q 1) :=
    contDiff_const.mul ((contDiff_squash (by norm_num)).comp (hp 1))
  have hl : ContDiff ℝ ∞ fun q : E3 =>
      bandRay (9 * squash 5 (q 1)) (1 / 2 + squash 3 (q 0)) :=
    contDiff_const.mul (contDiff_exp.comp ((contDiff_const.add
      ((contDiff_squash (by norm_num)).comp (hp 0))).mul
        (((contDiff_rayLength.comp ht).div_const _).log fun q =>
          (div_pos (rayLength_pos _) (by norm_num)).ne')))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [bandMap] using ht.mul hl
  · simpa [bandMap] using hl.sub contDiff_const
  · simpa [bandMap] using contDiff_const.mul ((contDiff_squash one_pos).comp (hp 2))

/-- The inverse of the chart of the band. -/
def bandInverse (δ : ℝ) (p : E3) : E3 :=
  !₂[unsquash 3 (log ((p 1 + 1) / 4) / log (rayLength (p 0 / (p 1 + 1)) / 4) - 1 / 2),
    unsquash 5 (p 0 / (p 1 + 1) / 9), unsquash 1 (p 2 / δ)]

lemma bandInverse_bandMap (hδ : δ ≠ 0) (q : E3) : bandInverse δ (bandMap δ q) = q := by
  set t := 9 * squash 5 (q 1) with ht
  set s := 1 / 2 + squash 3 (q 0) with hs
  have hl := (bandRay_pos t s).ne'
  have h1 : t * bandRay t s / (bandRay t s - 1 + 1) = t := by
    rw [sub_add_cancel, mul_div_assoc, div_self hl, mul_one]
  have h2 : log ((bandRay t s - 1 + 1) / 4) / log (rayLength t / 4) = s := by
    rw [sub_add_cancel, bandRay, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), log_exp,
      mul_div_assoc, div_self (log_rayLength_neg t).ne, mul_one]
  refine PiLp.ext fun i => ?_
  simp only [bandInverse, bandMap, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val, ← ht, ← hs, h1, h2]
  fin_cases i
  · simp [hs, unsquash_squash]
  · simp [ht, unsquash_squash]
  · simp [mul_div_cancel_left₀ _ hδ, unsquash_squash]

lemma contDiffAt_bandInverse (hδ : δ ≠ 0) (q : E3) :
    ContDiffAt ℝ ∞ (bandInverse δ) (bandMap δ q) := by
  have hp : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun p : E3 => p i) (bandMap δ q) := fun i =>
    (contDiff_euclidean.1 contDiff_id i).contDiffAt
  have hu : ∀ {k : ℝ} {f : E3 → ℝ}, ContDiffAt ℝ ∞ f (bandMap δ q) → f (bandMap δ q) ^ 2 < 1 →
      ContDiffAt ℝ ∞ (fun p => unsquash k (f p)) (bandMap δ q) := fun {k f} hf h1 =>
    (contDiffAt_const.mul hf).div ((contDiffAt_const.sub (hf.pow 2)).sqrt (sub_pos.2 h1).ne')
      (Real.sqrt_pos.2 (sub_pos.2 h1)).ne'
  set t := 9 * squash 5 (q 1) with ht
  set s := 1 / 2 + squash 3 (q 0) with hs
  have hl := bandRay_pos t s
  have h1 : bandMap δ q 1 + 1 = bandRay t s := sub_add_cancel _ _
  have h0 : bandMap δ q 0 / (bandMap δ q 1 + 1) = t := by
    rw [h1]; exact mul_div_cancel_right₀ _ hl.ne'
  have hden := (hp 1).add (contDiffAt_const (c := (1 : ℝ)))
  have hT := (hp 0).div hden (by rw [h1]; exact hl.ne')
  have hS : ContDiffAt ℝ ∞ (fun p : E3 =>
      log ((p 1 + 1) / 4) / log (rayLength (p 0 / (p 1 + 1)) / 4)) (bandMap δ q) :=
    ((hden.div_const 4).log (by rw [h1]; positivity)).div
      (((contDiff_rayLength.contDiffAt.comp _ hT).div_const 4).log
        (by simp only [comp_apply, Pi.div_apply, h0]
            exact (div_pos (rayLength_pos t) (by norm_num)).ne'))
      (by simp only [h0]; exact (log_rayLength_neg t).ne)
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · refine (hu (hS.sub contDiffAt_const) ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => rfl)
    rw [h0, h1]
    rw [bandRay, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), log_exp, mul_div_assoc,
      div_self (log_rayLength_neg t).ne, mul_one, hs, add_sub_cancel_left]
    exact squash_sq_lt_one (by norm_num) _
  · refine (hu (hT.div_const 9) ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => rfl)
    simp only [Pi.div_apply, h0]
    rw [ht, mul_div_cancel_left₀ _ (by norm_num : (9 : ℝ) ≠ 0)]
    exact squash_sq_lt_one (by norm_num) _
  · refine (hu ((hp 2).div_const δ) ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => rfl)
    simpa [bandMap, hδ] using squash_sq_lt_one one_pos (q 2)

lemma injective_bandMap (hδ : δ ≠ 0) : Injective (bandMap δ) :=
  LeftInverse.injective (bandInverse_bandMap hδ)

lemma injective_fderiv_bandMap (hδ : δ ≠ 0) (q : E3) :
    Injective (fderiv ℝ (bandMap δ) q) := by
  refine LeftInverse.injective (g := fderiv ℝ (bandInverse δ) (bandMap δ q)) fun v => ?_
  have h := ((contDiffAt_bandInverse hδ q).differentiableAt (by simp)).hasFDerivAt.comp q
    ((contDiff_bandMap δ).differentiable (by simp) q).hasFDerivAt
  rw [show bandInverse δ ∘ bandMap δ = id from funext (bandInverse_bandMap hδ)] at h
  exact DFunLike.congr_fun (h.unique (hasFDerivAt_id q)) v

/-- The chart maps into the part of the plane in use, near the plane. -/
lemma bandMap_mem (q : E3) : |bandMap δ q 0| ≤ 378 ∧ |bandMap δ q 1| ≤ 42 ∧
    |bandMap δ q 2| ≤ |δ| ∧ 1 / 6 ≤ bandMap δ q 0 ^ 2 + bandMap δ q 1 ^ 2 := by
  set t := 9 * squash 5 (q 1) with ht
  set s := 1 / 2 + squash 3 (q 0) with hs
  set L := log (rayLength t / 4)
  set l := bandRay t s with hl
  obtain ⟨t1, t2⟩ : -9 ≤ t ∧ t ≤ 9 := by
    have := squash_sq_lt_one (by norm_num : (0 : ℝ) < 5) (q 1)
    constructor <;> nlinarith
  have hL : L < 0 := log_rayLength_neg t
  obtain ⟨s1, s2⟩ : -(1 / 2) ≤ s ∧ s ≤ 2 := by
    have := squash_sq_lt_one (by norm_num : (0 : ℝ) < 3) (q 0)
    constructor <;> nlinarith
  have hl0 : 0 < l := bandRay_pos t s
  have hlmax : l ≤ 42 := by
    have h := exp_le_exp.2 (show s * L ≤ -(1 / 2) * L by nlinarith)
    have hsq : exp (-(1 / 2) * L) ^ 2 = 4 / rayLength t := by
      rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * (-(1 / 2) * L) = -L by push_cast; ring, exp_neg,
        exp_log (by linarith [rayLength_pos t]), inv_div]
    have h3 : 4 / rayLength t ≤ (21 / 2) ^ 2 := by
      have := three_div_le_rayLength t
      rw [div_le_iff₀ (by positivity)] at this
      rw [div_le_iff₀ (rayLength_pos t)]
      nlinarith [rayLength_pos t, mul_le_mul_of_nonneg_left (show t ^ 2 ≤ 81 by nlinarith)
        (rayLength_pos t).le]
    have : exp (-(1 / 2) * L) ≤ 21 / 2 := by nlinarith [exp_pos (-(1 / 2) * L)]
    show 4 * exp (s * L) ≤ 42
    linarith
  have e0 : bandMap δ q 0 = t * l := rfl
  have e1 : bandMap δ q 1 = l - 1 := rfl
  have e2 : bandMap δ q 2 = δ * squash 1 (q 2) := rfl
  rw [e0, e1, e2]
  refine ⟨by rw [abs_le]; constructor <;> nlinarith, by rw [abs_le]; constructor <;> linarith,
    ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (sq_le_one_iff_abs_le_one _ |>.1 (squash_sq_lt_one one_pos (q 2)).le)
  · rcases le_or_gt |t| (1 / 2) with h | h
    · have h1 : (3 / 5 : ℝ) ≤ rayLength t / 4 := by
        have := three_div_le_rayLength t
        rw [div_le_iff₀ (by positivity)] at this
        nlinarith [sq_abs t, abs_nonneg t, rayLength_pos t]
      have h2 : exp (2 * L) ≤ exp (s * L) := exp_le_exp.2 (by nlinarith)
      rw [show exp (2 * L) = (rayLength t / 4) ^ 2 by
        rw [two_mul, exp_add, exp_log (by linarith [rayLength_pos t])]; ring] at h2
      have hl1 : 36 / 25 ≤ l := by
        show _ ≤ 4 * exp (s * L)
        nlinarith
      nlinarith [sq_nonneg (t * l)]
    · have : 1 / 4 ≤ t ^ 2 := by nlinarith [sq_abs t]
      nlinarith [sq_nonneg ((1 + t ^ 2) * l - 1), sq_nonneg l]

/-- In the cube the chart meets the line along the side `x = -1` only. -/
lemma bandMap_line_iff (hδ : δ ≠ 0) {q : E3} (hq : q ∈ bandCube) :
    bandMap δ q 1 = 3 ∧ bandMap δ q 2 = 0 ↔ q ∈ bandSide (-1) := by
  have hb : ∀ t, bandRay t (1 / 2 + squash 3 (q 0)) - 1 = 3 ↔ squash 3 (q 0) = -(1 / 2) :=
    fun t => by
      rw [sub_eq_iff_eq_add, show (3 : ℝ) + 1 = bandRay t 0 by rw [bandRay_zero]; norm_num,
        (bandRay_injective t).eq_iff]
      constructor <;> intro h <;> linarith
  have hm1 : squash 3 (-1) = -(1 / 2) := by
    rw [squash, show (3 : ℝ) + (-1) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  simp only [bandMap, bandSide, mem_ofPred_eq, PiLp.toLp_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.cons_val, mul_eq_zero, hδ, false_or, squash_eq_zero one_pos,
    hb]
  refine ⟨fun ⟨h1, h2⟩ => ⟨?_, hq 1, h2⟩, fun ⟨h0, _, h2⟩ => ⟨by rw [h0, hm1], h2⟩⟩
  rw [← unsquash_squash (by norm_num : (0 : ℝ) < 3) (q 0), h1, ← hm1,
    unsquash_squash (by norm_num)]

/-- In the cube the chart meets the circle along the side `x = 1` only. -/
lemma bandMap_circle_iff (hδ : δ ≠ 0) {q : E3} (hq : q ∈ bandCube) :
    bandMap δ q 0 ^ 2 + bandMap δ q 1 ^ 2 = 4 ∧ bandMap δ q 2 = 0 ↔ q ∈ bandSide 1 := by
  have hb : ∀ t, (t * bandRay t (1 / 2 + squash 3 (q 0))) ^ 2 +
      (bandRay t (1 / 2 + squash 3 (q 0)) - 1) ^ 2 = 4 ↔ squash 3 (q 0) = 1 / 2 := fun t => by
    rw [eq_rayLength_iff (bandRay_pos _ _), ← bandRay_one t, (bandRay_injective t).eq_iff]
    constructor <;> intro h <;> linarith
  have h1' : squash 3 1 = 1 / 2 := by
    rw [squash, show (3 : ℝ) + 1 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [bandMap, bandSide, mem_ofPred_eq, PiLp.toLp_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.cons_val, mul_eq_zero, hδ, false_or, squash_eq_zero one_pos,
    hb]
  refine ⟨fun ⟨h1, h2⟩ => ⟨?_, hq 1, h2⟩, fun ⟨h0, _, h2⟩ => ⟨by rw [h0, h1'], h2⟩⟩
  rw [← unsquash_squash (by norm_num : (0 : ℝ) < 3) (q 0), h1, ← h1',
    unsquash_squash (by norm_num)]

/-- The detour keeps off the middle line of the band. -/
lemma ne_zero_of_bandMap_eq_detour (hδ : δ ≠ 0) {q : E3} {y : ℝ}
    (h : bandMap δ q = !₂[y, detour y, 0]) : q 1 ≠ 0 ∧ q 2 = 0 := by
  have e0 := congrArg (fun p : E3 => p 0) h
  have e1 := congrArg (fun p : E3 => p 1) h
  have e2 := congrArg (fun p : E3 => p 2) h
  simp [bandMap] at e0 e1 e2
  refine ⟨fun h0 => ?_, (squash_eq_zero one_pos).1 (e2.resolve_left hδ)⟩
  rw [h0, squash_zero, mul_zero, zero_mul] at e0
  rw [← e0, detour_zero, h0, squash_zero, mul_zero] at e1
  linarith [bandRay_pos 0 ((2 : ℝ)⁻¹ + squash 3 (q 0))]

/-- A point of the plane on a ray of slope at most six, between the line and a little inside the
circle, is covered by the cube of the band. -/
lemma exists_bandMap_eq {y w : ℝ} (hw : 0 < w + 1) (ht : |y| ≤ 6 * (w + 1)) (hw3 : w + 1 ≤ 4)
    (hs : 19 / 20 * rayLength (y / (w + 1)) ≤ w + 1) (δ : ℝ) :
    ∃ q ∈ bandCube, bandMap δ q = !₂[y, w, 0] := by
  set t := y / (w + 1) with ht'
  set L := log (rayLength t / 4) with hL
  set s := log ((w + 1) / 4) / L with hs'
  have hL0 : L < 0 := log_rayLength_neg t
  have hs0 : 0 ≤ s := div_nonneg_of_nonpos (log_nonpos (by positivity) (by linarith)) hL0.le
  have hs1 : s ≤ 5 / 4 := by
    rw [hs', div_le_iff_of_neg hL0]
    have h1 : log (19 / 20 * (rayLength t / 4)) ≤ log ((w + 1) / 4) :=
      log_le_log (by have := rayLength_pos t; positivity) (by linarith)
    rw [log_mul (by norm_num) (div_pos (rayLength_pos t) (by norm_num)).ne'] at h1
    have h2 : -(1 / 19) ≤ log (19 / 20 : ℝ) := by
      have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 19 / 20)
      norm_num at this ⊢
      linarith
    have h3 : L ≤ -(1 / 4) := by
      have := log_le_sub_one_of_pos (div_pos (rayLength_pos t) (by norm_num : (0 : ℝ) < 4))
      linarith [rayLength_le t]
    linarith
  have ha : (s - 1 / 2) ^ 2 ≤ 4 / (3 + 4) := by nlinarith
  have htb : (t / 9) ^ 2 ≤ 4 / (5 + 4) := by
    have : |t| ≤ 6 := by rw [ht', abs_div, abs_of_pos hw, div_le_iff₀ hw]; exact ht
    nlinarith [sq_abs t, abs_nonneg t]
  refine ⟨!₂[unsquash 3 (s - 1 / 2), unsquash 5 (t / 9), 0], fun i => ?_, ?_⟩
  · fin_cases i <;> simp
    · simpa using abs_unsquash_le (by norm_num) ha
    · simpa using abs_unsquash_le (by norm_num) htb
  have e1 : squash 5 (unsquash 5 (t / 9)) = t / 9 := squash_unsquash (by norm_num) (by linarith)
  have e2 : squash 3 (unsquash 3 (s - 1 / 2)) = s - 1 / 2 :=
    squash_unsquash (by norm_num) (by linarith)
  have e3 : bandRay t s = w + 1 := by
    rw [bandRay, ← hL, hs', div_mul_cancel₀ _ hL0.ne, exp_log (by positivity)]
    ring
  refine PiLp.ext fun i => ?_
  simp only [bandMap, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val, e1, e2, mul_div_cancel₀ _ (by norm_num : (9 : ℝ) ≠ 0), add_sub_cancel, e3]
  fin_cases i
  · simp [ht', div_mul_cancel₀ _ hw.ne']
  · simp
  · simp [squash_zero]

/-- The line is covered up to `|y| ≤ 24`. -/
lemma exists_bandMap_eq_line {y : ℝ} (h : |y| ≤ 24) (δ : ℝ) :
    ∃ q ∈ bandCube, bandMap δ q = !₂[y, 3, 0] :=
  exists_bandMap_eq (by norm_num) (by linarith) (by norm_num)
    (by linarith [rayLength_le (y / (3 + 1)), rayLength_pos (y / (3 + 1))]) δ

/-- The detour is covered where it leaves the circle. -/
lemma exists_bandMap_eq_detour {y : ℝ} (h : 19 / 10 ≤ |y|) (h' : |y| ≤ 24) (δ : ℝ) :
    ∃ q ∈ bandCube, bandMap δ q = !₂[y, detour y, 0] := by
  rcases le_or_gt (39 / 20) |y| with h2 | h2
  · rw [detour_of_le h2]
    exact exists_bandMap_eq_line h' δ
  have hsq : √(4 - y ^ 2) ≤ 16 / 25 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith [sq_abs y, abs_nonneg y]
  have h0 : 0 ≤ detourStep y := smoothTransition.nonneg _
  have h1 : detourStep y ≤ 1 := smoothTransition.le_one _
  have hlo : -(16 / 25) ≤ detour y := by
    rw [detour]; nlinarith [Real.sqrt_nonneg (4 - y ^ 2)]
  have hhi : detour y ≤ 3 := (abs_le.1 (abs_detour_le y)).2
  have hw : 0 < detour y + 1 := by linarith
  refine exists_bandMap_eq hw (by linarith) (by linarith) ?_ δ
  -- a little further along the ray the circle is passed
  set l := (detour y + 1) / (19 / 20) with hl
  set t := y / (detour y + 1)
  suffices rayLength t ≤ l by rw [hl, le_div_iff₀ (by norm_num)] at this; linarith
  by_contra hlt
  rw [not_le] at hlt
  have h1' : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hR := (eq_rayLength_iff (t := t) (rayLength_pos t)).2 rfl
  have hy : (t * l) ^ 2 = (y / (19 / 20)) ^ 2 := by
    simp only [t, hl]; field_simp
  have h4 : 4 ≤ (t * l) ^ 2 := by rw [hy]; nlinarith [sq_abs y, abs_nonneg y]
  have hl0 : 0 < l := div_pos hw (by norm_num)
  have hsq : l ^ 2 < rayLength t ^ 2 := pow_lt_pow_left₀ hlt hl0.le two_ne_zero
  nlinarith [mul_le_mul_of_nonneg_left hsq.le (sq_nonneg t), sq_nonneg (rayLength t - 1)]

/-- A point of the circle is covered by the cube or lies on the detour within `|y| < 1.9`. -/
lemma circle_cases {y w : ℝ} (h : y ^ 2 + w ^ 2 = 4) (δ : ℝ) :
    (∃ q ∈ bandCube, bandMap δ q = !₂[y, w, 0]) ∨ (|y| < 19 / 10 ∧ w = detour y) := by
  by_cases hc : 0 < w + 1 ∧ |y| ≤ 6 * (w + 1)
  · obtain ⟨hw, ht⟩ := hc
    refine Or.inl (exists_bandMap_eq hw ht (by nlinarith) ?_ δ)
    have := (eq_rayLength_iff (t := y / (w + 1)) hw).1 (by
      rw [div_mul_cancel₀ _ hw.ne', add_sub_cancel_right]; linarith)
    linarith [rayLength_pos (y / (w + 1))]
  · have hy2 : |y| ≤ 2 := by nlinarith [sq_abs y, sq_nonneg w, abs_nonneg y]
    have hw0 : w < 0 := by
      by_contra hw
      exact hc ⟨by linarith, by linarith⟩
    have hy : |y| < 19 / 10 := by
      by_contra hy
      have : -(16 / 25) ≤ w := by nlinarith [sq_abs y, abs_nonneg y]
      exact hc ⟨by linarith, by linarith⟩
    refine Or.inr ⟨hy, ?_⟩
    rw [detour_eq_neg_sqrt hy.le, show 4 - y ^ 2 = (-w) ^ 2 by linear_combination -h,
      Real.sqrt_sq (by linarith)]
    ring

end Canon.SlideModel
