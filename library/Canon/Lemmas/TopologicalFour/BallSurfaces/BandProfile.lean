/-
The profile of a band move between two parallel straight strands, and the turns it leaves behind.
-/
import Canon.Lemmas.Knot.Cobordism.SaddleConnected
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The profile of a band between two parallel strands

Two antiparallel straight strands `x = ± c` are joined by a band: the level at the time `t` is the
curve `x² = c² · π (q² + κ t)`, where `π` is `4 u` for small `u` and `1` for `u ≥ 1 / 4`, and
`κ t = 15 / 16 - σ t` falls from `15 / 16` to `-1 / 16` through `0` at the time `1 / 2`
(`σ = Knot.saddleTime`).  Up to the time `1 / 4` the level is the pair of strands, for `q² ≥ 5 / 16`
it is so at all times, and from the time `5 / 8` on it consists of two turns.

The lower turn is parametrized by `s ↦ (-c X s, -Φ s)`: for `s ≥ 1` it runs along `x = -c` and for
`s ≤ -1` along `x = c`, both at the speed `3 / 4`.

## Main definitions

* `TopologicalFour.BallSurfaces.bandShape`, `bandShift`, `bandLevel`: the functions `π`, `κ` and
  `π (q² + κ t)`.
* `TopologicalFour.BallSurfaces.turnHeight`, `turnSide`: the functions `Φ` and `X`.
-/

open scoped ContDiff Topology
open Knot (smoothStep saddleTime)

noncomputable section

namespace TopologicalFour.BallSurfaces

/-! ### The shape -/

/-- The shape `π`: `4 u` for `u ≤ 1 / 8`, `1` for `u ≥ 1 / 4`. -/
def bandShape (u : ℝ) : ℝ :=
  (1 - smoothStep (1 / 8) (1 / 4) u) * (4 * u) + smoothStep (1 / 8) (1 / 4) u

theorem contDiff_bandShape : ContDiff ℝ ∞ bandShape := by
  unfold bandShape
  have h := Knot.contDiff_smoothStep (1 / 8) (1 / 4)
  fun_prop

theorem bandShape_of_le {u : ℝ} (h : u ≤ 1 / 8) : bandShape u = 4 * u := by
  rw [bandShape, Knot.smoothStep_of_le (by norm_num) h]
  ring

theorem bandShape_of_ge {u : ℝ} (h : 1 / 4 ≤ u) : bandShape u = 1 := by
  rw [bandShape, Knot.smoothStep_of_ge (by norm_num) h]
  ring

theorem bandShape_pos {u : ℝ} (h : 0 < u) : 0 < bandShape u := by
  have h0 := Knot.smoothStep_nonneg (1 / 8) (1 / 4) u
  have h1 := Knot.smoothStep_le_one (1 / 8) (1 / 4) u
  rcases le_or_gt u (1 / 8) with hu | hu
  · rw [bandShape_of_le hu]
    linarith
  · unfold bandShape
    rcases eq_or_lt_of_le h1 with hS | hS
    · rw [hS]
      norm_num
    · have h2 : 0 < (1 - smoothStep (1 / 8) (1 / 4) u) * (4 * u) :=
        mul_pos (by linarith) (by linarith)
      linarith

theorem bandShape_neg {u : ℝ} (h : u < 0) : bandShape u < 0 := by
  rw [bandShape_of_le (by linarith)]
  linarith

theorem bandShape_zero : bandShape 0 = 0 := by
  rw [bandShape_of_le (by norm_num), mul_zero]

theorem bandShape_eq_zero_iff {u : ℝ} : bandShape u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, bandShape_zero]⟩
  rcases lt_trichotomy u 0 with hu | hu | hu
  · exact absurd h (bandShape_neg hu).ne
  · exact hu
  · exact absurd h (bandShape_pos hu).ne'

theorem bandShape_neg_iff {u : ℝ} : bandShape u < 0 ↔ u < 0 := by
  refine ⟨fun h => ?_, bandShape_neg⟩
  by_contra hu
  rcases eq_or_lt_of_le (not_lt.1 hu) with h0 | h0
  · rw [← h0, bandShape_zero] at h
    exact lt_irrefl 0 h
  · exact lt_asymm h (bandShape_pos h0)

theorem bandShape_le_one (u : ℝ) : bandShape u ≤ 1 := by
  have h0 := Knot.smoothStep_nonneg (1 / 8) (1 / 4) u
  have h1 := Knot.smoothStep_le_one (1 / 8) (1 / 4) u
  rcases le_or_gt (1 / 4) u with hu | hu
  · rw [bandShape_of_ge hu]
  · unfold bandShape
    nlinarith

/-! ### The level of the band -/

/-- The shift `κ` of the band: `15 / 16` less the time `σ` of the saddle. -/
def bandShift (t : ℝ) : ℝ := 15 / 16 - saddleTime t

theorem contDiff_bandShift : ContDiff ℝ ∞ bandShift :=
  contDiff_const.sub Knot.contDiff_saddleTime

theorem bandShift_pos {t : ℝ} (h : t < 1 / 2) : 0 < bandShift t := by
  have := Knot.saddleTime_lt h
  unfold bandShift
  linarith

theorem bandShift_neg {t : ℝ} (h : 1 / 2 < t) : bandShift t < 0 := by
  have := Knot.saddleTime_gt h
  unfold bandShift
  linarith

theorem neg_sixteenth_le_bandShift (t : ℝ) : -(1 / 16) ≤ bandShift t := by
  have := Knot.saddleTime_le_one t
  unfold bandShift
  linarith

theorem bandShift_eq_zero_iff {t : ℝ} : bandShift t = 0 ↔ t = 1 / 2 := by
  rw [bandShift, sub_eq_zero, eq_comm, Knot.saddleTime_eq_iff]

theorem bandShift_of_mem {t : ℝ} (h1 : 7 / 16 ≤ t) (h2 : t ≤ 9 / 16) :
    bandShift t = (1 / 2 - t) / 2 := by
  rw [bandShift, Knot.saddleTime_of_mem h1 h2]
  ring

theorem bandShift_of_le {t : ℝ} (h : t ≤ 1 / 4) : bandShift t = 15 / 16 := by
  rw [bandShift, Knot.saddleTime_of_le h, sub_zero]

theorem bandShift_of_ge {t : ℝ} (h : 5 / 8 ≤ t) : bandShift t = -(1 / 16) := by
  rw [bandShift, Knot.saddleTime_of_ge h]
  norm_num

/-- The level of the band: the square of the first coordinate over that of the strands. -/
def bandLevel (q t : ℝ) : ℝ := bandShape (q ^ 2 + bandShift t)

theorem contDiff_bandLevel : ContDiff ℝ ∞ fun x : ℝ × ℝ => bandLevel x.1 x.2 :=
  contDiff_bandShape.comp ((contDiff_fst.pow 2).add (contDiff_bandShift.comp contDiff_snd))

/-- Up to the time `1 / 4` the level is that of the two strands. -/
theorem bandLevel_of_le (q : ℝ) {t : ℝ} (h : t ≤ 1 / 4) : bandLevel q t = 1 := by
  rw [bandLevel, bandShift_of_le h, bandShape_of_ge (by nlinarith [sq_nonneg q])]

/-- From the time `5 / 8` on the level does not change. -/
theorem bandLevel_of_ge (q : ℝ) {t : ℝ} (h : 5 / 8 ≤ t) :
    bandLevel q t = bandShape (q ^ 2 - 1 / 16) := by
  rw [bandLevel, bandShift_of_ge h, ← sub_eq_add_neg]

/-- Away from the middle of the band the level is that of the two strands at all times. -/
theorem bandLevel_of_le_sq {q : ℝ} (h : 5 / 16 ≤ q ^ 2) (t : ℝ) : bandLevel q t = 1 :=
  bandShape_of_ge (by linarith [neg_sixteenth_le_bandShift t])

theorem bandLevel_le_one (q t : ℝ) : bandLevel q t ≤ 1 := bandShape_le_one _

/-- Before the time `1 / 2` the level runs through. -/
theorem bandLevel_pos {q t : ℝ} (h : t < 1 / 2) : 0 < bandLevel q t :=
  bandShape_pos (by linarith [bandShift_pos h, sq_nonneg q])

/-- After the time `1 / 2` the level is cut between two zeros in the square. -/
theorem exists_bandLevel_zeros {t : ℝ} (h : 1 / 2 < t) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧
      ∀ q : ℝ, (bandLevel q t < 0 ↔ -r < q ∧ q < r) ∧ (bandLevel q t = 0 ↔ q = -r ∨ q = r) := by
  have hk := bandShift_neg h
  refine ⟨Real.sqrt (-bandShift t), Real.sqrt_pos.2 (by linarith), ?_, fun q => ?_⟩
  · rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [neg_sixteenth_le_bandShift t])
  · have hs : Real.sqrt (-bandShift t) ^ 2 = -bandShift t := Real.sq_sqrt (by linarith)
    constructor
    · rw [bandLevel, bandShape_neg_iff, ← abs_lt, ← Real.sqrt_sq_eq_abs,
        Real.sqrt_lt_sqrt_iff (sq_nonneg q)]
      constructor <;> intro <;> linarith
    · rw [bandLevel, bandShape_eq_zero_iff]
      constructor
      · intro h0
        have h1 : q ^ 2 = Real.sqrt (-bandShift t) ^ 2 := by linarith
        exact (sq_eq_sq_iff_eq_or_eq_neg.1 h1).symm
      · rintro (rfl | rfl) <;> linarith [neg_sq (Real.sqrt (-bandShift t))]

/-! ### The turn -/

/-- The factor `N` in `Φ s = 1 / 4 + s² N (s²)`. -/
def turnFactor (u : ℝ) : ℝ :=
  (1 - smoothStep (1 / 4) 1 u) / 4 + smoothStep (1 / 4) 1 u * ((3 / 4 * Real.sqrt u - 1 / 4) / u)

theorem turnFactor_pos (u : ℝ) : 0 < turnFactor u := by
  have h0 := Knot.smoothStep_nonneg (1 / 4) 1 u
  have h1 := Knot.smoothStep_le_one (1 / 4) 1 u
  rcases le_or_gt u (1 / 4) with hu | hu
  · rw [turnFactor, Knot.smoothStep_of_le (by norm_num) hu]
    norm_num
  · have hs : (1 / 2 : ℝ) < Real.sqrt u := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) hu
    have hp : 0 < (3 / 4 * Real.sqrt u - 1 / 4) / u := div_pos (by linarith) (by linarith)
    unfold turnFactor
    rcases eq_or_lt_of_le h1 with hS | hS
    · rw [hS]
      linarith
    · have h2 : 0 ≤ smoothStep (1 / 4) 1 u * ((3 / 4 * Real.sqrt u - 1 / 4) / u) :=
        mul_nonneg h0 hp.le
      linarith

theorem contDiff_turnFactor : ContDiff ℝ ∞ turnFactor := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  rcases le_or_gt u (1 / 8) with hu | hu
  · refine (contDiffAt_const (c := (1 / 4 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show u < 1 / 4 by linarith)] with v hv
    rw [turnFactor, Knot.smoothStep_of_le (by norm_num) (le_of_lt hv)]
    ring
  · have hu0 : u ≠ 0 := by linarith
    have hS : ContDiffAt ℝ ∞ (smoothStep (1 / 4) 1) u :=
      (Knot.contDiff_smoothStep _ _).contDiffAt
    have hsq : ContDiffAt ℝ ∞ Real.sqrt u := (Real.contDiffAt_sqrt hu0)
    exact ((contDiffAt_const.sub hS).div_const 4).add
      (hS.mul (((contDiffAt_const.mul hsq).sub contDiffAt_const).div contDiffAt_id hu0))

/-- The height `Φ` of the turn: `1 / 4 + s² / 4` near `0`, `3 / 4 · |s|` for `|s| ≥ 1`. -/
def turnHeight (s : ℝ) : ℝ := 1 / 4 + s ^ 2 * turnFactor (s ^ 2)

theorem contDiff_turnHeight : ContDiff ℝ ∞ turnHeight :=
  contDiff_const.add ((contDiff_id.pow 2).mul (contDiff_turnFactor.comp (contDiff_id.pow 2)))

theorem turnHeight_of_sq_ge {s : ℝ} (h : 1 ≤ s ^ 2) : turnHeight s = 3 / 4 * |s| := by
  have h0 : s ^ 2 ≠ 0 := by linarith
  rw [turnHeight, turnFactor, Knot.smoothStep_of_ge (by norm_num) h, Real.sqrt_sq_eq_abs,
    sub_self, zero_div, zero_add, one_mul, mul_div_cancel₀ _ h0]
  ring

theorem quarter_le_turnHeight (s : ℝ) : 1 / 4 ≤ turnHeight s := by
  have := mul_nonneg (sq_nonneg s) (turnFactor_pos (s ^ 2)).le
  unfold turnHeight
  linarith

/-- The function `u ↦ u N u`, by which the turn rises, has positive derivative for `u > 0`. -/
theorem deriv_mul_turnFactor_pos {u : ℝ} (hu : 0 < u) :
    0 < deriv (fun v => v * turnFactor v) u := by
  have heq : (fun v => v * turnFactor v) =ᶠ[𝓝 u] fun v => v / 4 +
      smoothStep (1 / 4) 1 v * (3 / 4 * Real.sqrt v - 1 / 4 - v / 4) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    have hv0 : v ≠ 0 := ne_of_gt hv
    rw [turnFactor, mul_add, mul_left_comm v (smoothStep _ _ _), mul_div_cancel₀ _ hv0]
    ring
  have hS : HasDerivAt (smoothStep (1 / 4) 1) (deriv (smoothStep (1 / 4) 1) u) u :=
    (((Knot.contDiff_smoothStep _ _).differentiable (by simp)) u).hasDerivAt
  have hB : HasDerivAt (fun v => 3 / 4 * Real.sqrt v - 1 / 4 - v / 4)
      (3 / 4 * (1 / (2 * Real.sqrt u)) - 1 / 4) u :=
    (((Real.hasDerivAt_sqrt hu.ne').const_mul (3 / 4)).sub_const (1 / 4)).sub
      ((hasDerivAt_id u).div_const 4)
  have h : HasDerivAt (fun v => v / 4 +
      smoothStep (1 / 4) 1 v * (3 / 4 * Real.sqrt v - 1 / 4 - v / 4))
      (1 / 4 + (deriv (smoothStep (1 / 4) 1) u * (3 / 4 * Real.sqrt u - 1 / 4 - u / 4) +
        smoothStep (1 / 4) 1 u * (3 / 4 * (1 / (2 * Real.sqrt u)) - 1 / 4))) u :=
    ((hasDerivAt_id u).div_const 4).add (hS.mul hB)
  rw [heq.deriv_eq, h.deriv]
  have h1 : 0 ≤ deriv (smoothStep (1 / 4) 1) u * (3 / 4 * Real.sqrt u - 1 / 4 - u / 4) := by
    rcases lt_or_ge u (1 / 4) with hq | hq
    · have hc : smoothStep (1 / 4) 1 =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hq] with v hv
        exact Knot.smoothStep_of_le (by norm_num) (le_of_lt hv)
      rw [hc.deriv_eq, deriv_const, zero_mul]
    rcases lt_or_ge 1 u with hq1 | hq1
    · have hc : smoothStep (1 / 4) 1 =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hq1] with v hv
        exact Knot.smoothStep_of_ge (by norm_num) (le_of_lt hv)
      rw [hc.deriv_eq, deriv_const, zero_mul]
    have hb1 : (1 / 2 : ℝ) ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by linarith)
    have hb2 : Real.sqrt u ≤ 1 := Real.sqrt_le_one.2 hq1
    exact mul_nonneg (Knot.monotone_smoothStep (by norm_num)).deriv_nonneg
      (by nlinarith [Real.sq_sqrt hu.le])
  have h2 : 0 < 1 / 4 + smoothStep (1 / 4) 1 u * (3 / 4 * (1 / (2 * Real.sqrt u)) - 1 / 4) := by
    have hS0 := Knot.smoothStep_nonneg (1 / 4) 1 u
    have hS1 := Knot.smoothStep_le_one (1 / 4) 1 u
    have hpos : (0 : ℝ) < 3 / 4 * (1 / (2 * Real.sqrt u)) := by positivity
    rcases eq_or_lt_of_le hS1 with hs | hs
    · rw [hs]
      linarith
    · nlinarith
  linarith

/-- The function `u ↦ u N u` increases. -/
theorem strictMonoOn_mul_turnFactor :
    StrictMonoOn (fun u => u * turnFactor u) (Set.Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_id.mul contDiff_turnFactor.continuous).continuousOn fun u hu => by
      rw [interior_Ici] at hu
      exact deriv_mul_turnFactor_pos hu

theorem turnHeight_injOn_nonneg : Set.InjOn turnHeight (Set.Ici 0) := by
  intro a ha b hb h
  rw [Set.mem_Ici] at ha hb
  have h' : a ^ 2 * turnFactor (a ^ 2) = b ^ 2 * turnFactor (b ^ 2) := by
    unfold turnHeight at h
    linarith
  have := strictMonoOn_mul_turnFactor.injOn (sq_nonneg a) (sq_nonneg b) h'
  exact (pow_left_inj₀ ha hb two_ne_zero).1 this

/-- The factor `M` in `Φ² - 1 / 16 = s² M (s²)`. -/
def turnSquare (u : ℝ) : ℝ := turnFactor u * (1 / 2 + u * turnFactor u)

theorem contDiff_turnSquare : ContDiff ℝ ∞ turnSquare :=
  contDiff_turnFactor.mul (contDiff_const.add (contDiff_id.mul contDiff_turnFactor))

theorem turnSquare_pos {u : ℝ} (hu : 0 ≤ u) : 0 < turnSquare u :=
  mul_pos (turnFactor_pos u) (by linarith [mul_nonneg hu (turnFactor_pos u).le])

theorem turnHeight_sq_sub (s : ℝ) : turnHeight s ^ 2 - 1 / 16 = s ^ 2 * turnSquare (s ^ 2) := by
  unfold turnHeight turnSquare
  ring

/-- The factor `R` in `π u = u R u`. -/
def shapeFactor (u : ℝ) : ℝ :=
  (1 - smoothStep (1 / 8) (1 / 4) u) * 4 + smoothStep (1 / 8) (1 / 4) u / u

theorem contDiff_shapeFactor : ContDiff ℝ ∞ shapeFactor := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  rcases le_or_gt u (1 / 16) with hu | hu
  · refine (contDiffAt_const (c := (4 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show u < 1 / 8 by linarith)] with v hv
    rw [shapeFactor, Knot.smoothStep_of_le (by norm_num) (le_of_lt hv)]
    ring
  · have hu0 : u ≠ 0 := by linarith
    have hS : ContDiffAt ℝ ∞ (smoothStep (1 / 8) (1 / 4)) u :=
      (Knot.contDiff_smoothStep _ _).contDiffAt
    exact ((contDiffAt_const.sub hS).mul contDiffAt_const).add (hS.div contDiffAt_id hu0)

theorem mul_shapeFactor (u : ℝ) : u * shapeFactor u = bandShape u := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [zero_mul, bandShape_zero]
  · rw [shapeFactor, bandShape, mul_add, mul_div_cancel₀ _ hu]
    ring

theorem shapeFactor_pos {u : ℝ} (hu : 0 ≤ u) : 0 < shapeFactor u := by
  rcases eq_or_lt_of_le hu with rfl | hu0
  · rw [shapeFactor, Knot.smoothStep_of_le (by norm_num) (by norm_num)]
    norm_num
  · have h := bandShape_pos hu0
    rw [← mul_shapeFactor] at h
    exact (mul_pos_iff_of_pos_left hu0).1 h

/-- The factor under the root in `X s = s √(…)`. -/
def sideFactor (u : ℝ) : ℝ := turnSquare u * shapeFactor (u * turnSquare u)

theorem sideFactor_pos {u : ℝ} (hu : 0 ≤ u) : 0 < sideFactor u :=
  mul_pos (turnSquare_pos hu) (shapeFactor_pos (mul_nonneg hu (turnSquare_pos hu).le))

/-- The side `X` of the turn: odd, `-1` before `-1` and `1` after `1`. -/
def turnSide (s : ℝ) : ℝ := s * Real.sqrt (sideFactor (s ^ 2))

theorem contDiff_turnSide : ContDiff ℝ ∞ turnSide := by
  have h : ContDiff ℝ ∞ fun s : ℝ => sideFactor (s ^ 2) :=
    (contDiff_turnSquare.mul (contDiff_shapeFactor.comp (contDiff_id.mul contDiff_turnSquare))).comp
      (contDiff_id.pow 2)
  exact contDiff_id.mul (h.sqrt fun s => (sideFactor_pos (sq_nonneg s)).ne')

/-- The turn lies on the level of the band after the saddle. -/
theorem turnSide_sq (s : ℝ) : turnSide s ^ 2 = bandShape (turnHeight s ^ 2 - 1 / 16) := by
  rw [turnSide, mul_pow, Real.sq_sqrt (sideFactor_pos (sq_nonneg s)).le, turnHeight_sq_sub,
    ← mul_shapeFactor, sideFactor]
  ring

theorem turnSide_pos {s : ℝ} (h : 0 < s) : 0 < turnSide s :=
  mul_pos h (Real.sqrt_pos.2 (sideFactor_pos (sq_nonneg s)))

theorem turnSide_neg (s : ℝ) : turnSide (-s) = -turnSide s := by
  rw [turnSide, turnSide, neg_sq, neg_mul]

theorem turnSide_of_one_le {s : ℝ} (h : 1 ≤ s) : turnSide s = 1 := by
  have h2 := turnSide_sq s
  rw [turnHeight_of_sq_ge (by nlinarith), abs_of_nonneg (by linarith),
    bandShape_of_ge (by nlinarith)] at h2
  nlinarith [turnSide_pos (show 0 < s by linarith)]

theorem turnSide_of_le_neg_one {s : ℝ} (h : s ≤ -1) : turnSide s = -1 := by
  have := turnSide_of_one_le (s := -s) (by linarith)
  rw [turnSide_neg] at this
  linarith

/-- The turn has nowhere vanishing velocity. -/
theorem deriv_turn_ne_zero (s : ℝ) : deriv turnSide s ≠ 0 ∨ deriv turnHeight s ≠ 0 := by
  rcases eq_or_ne s 0 with rfl | hs
  · left
    have hd : DifferentiableAt ℝ (fun s : ℝ => Real.sqrt (sideFactor (s ^ 2))) 0 :=
      ((((contDiff_turnSquare.mul (contDiff_shapeFactor.comp
        (contDiff_id.mul contDiff_turnSquare))).comp (contDiff_id.pow 2)).sqrt
          fun s => (sideFactor_pos (sq_nonneg s)).ne').differentiable (by simp)) 0
    have := (hasDerivAt_id (0 : ℝ)).mul hd.hasDerivAt
    rw [show turnSide = id * fun s => Real.sqrt (sideFactor (s ^ 2)) from rfl, this.deriv]
    simp [(Real.sqrt_pos.2 (sideFactor_pos (le_refl (0 : ℝ)))).ne']
  · right
    have hu : HasDerivAt (fun v => v * turnFactor v)
        (deriv (fun v => v * turnFactor v) (s ^ 2)) (s ^ 2) :=
      (((contDiff_id.mul contDiff_turnFactor).differentiable (by simp)) _).hasDerivAt
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have h := (hu.comp (h := fun x : ℝ => x ^ 2) s hp).const_add (1 / 4)
    rw [show turnHeight = fun x => 1 / 4 + ((fun v => v * turnFactor v) ∘ fun x => x ^ 2) x from rfl,
      h.deriv]
    have := deriv_mul_turnFactor_pos (show 0 < s ^ 2 by positivity)
    simp [hs, this.ne']

end TopologicalFour.BallSurfaces

end
