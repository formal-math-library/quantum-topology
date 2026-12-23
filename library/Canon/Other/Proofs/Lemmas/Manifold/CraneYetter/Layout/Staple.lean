import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Model
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Staples

A staple comes down upright, turns into a horizontal course at a depth, turns up and rises
upright. Its velocity is a smooth staircase, so that it has slope bounded below and bending
bounded above and its ribbon of the width of a strand is embedded and immersed.

## Main definitions

* `Canon.CraneYetter.Staple`: the data of a staple, with its curve `Staple.curve`.

## Main results

* `Canon.CraneYetter.Staple.shadowOffset_inj`: the offsets of the shadow are distinct;
* `Canon.CraneYetter.Staple.bijective_fderiv_ribbonTube`: the ribbon is immersed.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The primitive of a smooth step over `[0, 1/2]`. -/
def turnPrimitive (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, smoothTransition (2 * u)

theorem continuous_turnSlope : Continuous fun u : ℝ => smoothTransition (2 * u) :=
  smoothTransition.continuous.comp (by fun_prop)

theorem hasDerivAt_turnPrimitive (x : ℝ) :
    HasDerivAt turnPrimitive (smoothTransition (2 * x)) x :=
  (continuous_turnSlope.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem contDiff_turnPrimitive : ContDiff ℝ ∞ turnPrimitive := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_turnPrimitive x).differentiableAt, ?_⟩
  rw [funext fun x => (hasDerivAt_turnPrimitive x).deriv]
  exact smoothTransition.contDiff.comp (by fun_prop)

theorem monotone_turnPrimitive : Monotone turnPrimitive :=
  monotone_of_hasDerivAt_nonneg hasDerivAt_turnPrimitive fun _ => smoothTransition.nonneg _

theorem antitone_turnPrimitive_sub : Antitone fun x => turnPrimitive x - x :=
  antitone_of_hasDerivAt_nonpos (fun x => (hasDerivAt_turnPrimitive x).sub (hasDerivAt_id x))
    fun _ => sub_nonpos.2 (smoothTransition.le_one _)

theorem turnPrimitive_of_nonpos {x : ℝ} (hx : x ≤ 0) : turnPrimitive x = 0 := by
  rw [turnPrimitive, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu =>
    smoothTransition.zero_of_nonpos (by rw [uIcc_of_ge hx] at hu; linarith [hu.2]),
    intervalIntegral.integral_zero]

/-- What a turn loses against a straight course. -/
def turnLoss : ℝ := 1 / 2 - turnPrimitive (1 / 2)

theorem turnLoss_mem : turnLoss ∈ Icc (0 : ℝ) (1 / 2) := by
  have h1 := antitone_turnPrimitive_sub (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have h2 := monotone_turnPrimitive (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  simp only [turnPrimitive_of_nonpos le_rfl] at h1 h2
  constructor <;> simp only [turnLoss] <;> linarith

theorem turnPrimitive_of_half_le {x : ℝ} (hx : 1 / 2 ≤ x) :
    turnPrimitive x = x - turnLoss := by
  have h : ∫ u in (1 / 2 : ℝ)..x, smoothTransition (2 * u) = x - 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun u hu =>
      smoothTransition.one_of_one_le (by rw [uIcc_of_le hx] at hu; linarith [hu.1])]
    simp
  rw [turnPrimitive, ← intervalIntegral.integral_add_adjacent_intervals
    (continuous_turnSlope.intervalIntegrable 0 (1 / 2))
    (continuous_turnSlope.intervalIntegrable (1 / 2) x), h]
  simp [turnLoss, turnPrimitive]
  ring

/-- A staple: where and how deep it comes down, how far it goes to which side, and its heights at
the two ends and in between. -/
structure Staple where
  /-- The place where it comes down. -/
  start : ℝ
  /-- Whether it goes to the right. -/
  right : Bool
  /-- The width. -/
  width : ℝ
  /-- The depth. -/
  depth : ℝ
  /-- The height at the first end. -/
  first : ℝ
  /-- The height at the last end. -/
  last : ℝ
  /-- The height of the course. -/
  layer : ℝ
  two_le_width : 2 ≤ width
  three_le_depth : 3 ≤ depth

namespace Staple

variable (S : Staple)

/-- The place where it rises. -/
def finish : ℝ := S.start + sideSign S.right * S.width

/-- The time from the first end to the last at the speed of the staircase. -/
def length : ℝ := 2 * S.depth + S.width + 2 * turnLoss

/-- The share of the first turn done. -/
def turnIn (t : ℝ) : ℝ := smoothTransition (2 * (t - S.depth))

/-- The share of the last turn done. -/
def turnOut (t : ℝ) : ℝ := smoothTransition (2 * (t - S.depth - S.width))

/-- The first coordinate. -/
def posX (t : ℝ) : ℝ :=
  S.start + sideSign S.right * (turnPrimitive (t - S.depth) - turnPrimitive (t - S.depth - S.width))

/-- The second coordinate. -/
def posY (t : ℝ) : ℝ :=
  45 / 2 - t + turnPrimitive (t - S.depth) + turnPrimitive (t - S.depth - S.width)

/-- The third coordinate. -/
def posZ (t : ℝ) : ℝ :=
  S.first + (S.layer - S.first) * smoothTransition (2 * t) +
    (S.last - S.layer) * smoothTransition (2 * (t - S.length) + 1)

/-- The first component of the velocity. -/
def velX (t : ℝ) : ℝ := sideSign S.right * (S.turnIn t - S.turnOut t)

/-- The second component of the velocity. -/
def velY (t : ℝ) : ℝ := -1 + S.turnIn t + S.turnOut t

/-- The length of the shadow of the velocity. -/
def speed (t : ℝ) : ℝ := √(S.velX t ^ 2 + S.velY t ^ 2)

/-- The first component of the left normal. -/
def normX (t : ℝ) : ℝ := -S.velY t / S.speed t

/-- The second component of the left normal. -/
def normY (t : ℝ) : ℝ := S.velX t / S.speed t

/-- The change of time that makes the staple take unit time. -/
def time (s : ℝ) : ℝ := s + (S.length - 1) * smoothTransition s

/-- The point at a time. -/
def point (t : ℝ) : E := !₂[S.posX t, S.posY t, S.posZ t]

/-- The staple as a curve that takes unit time. -/
def curve (s : ℝ) : E := S.point (S.time s)

/-- The ribbon at the speed of the staircase. -/
def ribbon (p : ℝ × ℂ) : E :=
  !₂[S.posX p.1 + tubeRadius * p.2.re * S.normX p.1,
    S.posY p.1 + tubeRadius * p.2.re * S.normY p.1,
    S.posZ p.1 + tubeRadius * p.2.im]

theorem six_le_length : 6 ≤ S.length := by
  have := turnLoss_mem.1
  simp only [length]
  linarith [S.two_le_width, S.three_le_depth]

theorem sideSign_mul_self : sideSign S.right * sideSign S.right = 1 := by
  cases S.right <;> simp [sideSign]

theorem turn_mem (t : ℝ) :
    S.turnIn t ∈ Icc (0 : ℝ) 1 ∧ S.turnOut t ∈ Icc (0 : ℝ) 1 ∧
      (S.turnOut t = 0 ∨ S.turnIn t = 1) := by
  refine ⟨⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, ?_⟩
  rcases le_total t (S.depth + S.width) with h | h
  · exact .inl (smoothTransition.zero_of_nonpos (by linarith))
  · exact .inr (smoothTransition.one_of_one_le (by linarith [S.two_le_width]))

/-- The staircase is not slower than `1 / √2`. -/
theorem half_le_speed_sq (t : ℝ) : 1 / 2 ≤ S.velX t ^ 2 + S.velY t ^ 2 := by
  obtain ⟨-, -, h | h⟩ := S.turn_mem t <;>
    simp only [velX, velY, h, mul_pow, sq (sideSign S.right), S.sideSign_mul_self] <;>
    nlinarith [sq_nonneg (2 * S.turnIn t - 1), sq_nonneg (2 * S.turnOut t - 1)]

theorem speed_pos (t : ℝ) : 0 < S.speed t := sqrt_pos.2 (by linarith [S.half_le_speed_sq t])

theorem speed_sq (t : ℝ) : S.speed t ^ 2 = S.velX t ^ 2 + S.velY t ^ 2 :=
  sq_sqrt (by positivity)

theorem norm_sq_eq_one (t : ℝ) : S.normX t ^ 2 + S.normY t ^ 2 = 1 := by
  have := S.speed_pos t
  rw [normX, normY, div_pow, div_pow, ← add_div, S.speed_sq, neg_sq, add_comm, div_self]
  linarith [S.half_le_speed_sq t]

theorem norm_abs_le (t : ℝ) : |S.normX t| ≤ 1 ∧ |S.normY t| ≤ 1 := by
  have := S.norm_sq_eq_one t
  constructor <;> rw [← sq_le_one_iff_abs_le_one] <;>
    nlinarith [sq_nonneg (S.normX t), sq_nonneg (S.normY t)]

theorem vel_norm (t : ℝ) : S.velX t * S.normX t + S.velY t * S.normY t = 0 := by
  simp only [normX, normY]; ring

/-! ### Derivatives -/

theorem hasDerivAt_posX (t : ℝ) : HasDerivAt S.posX (S.velX t) t := by
  have h1 := (hasDerivAt_turnPrimitive (t - S.depth)).comp t ((hasDerivAt_id t).sub_const S.depth)
  have h2 := (hasDerivAt_turnPrimitive (t - S.depth - S.width)).comp t
    (((hasDerivAt_id t).sub_const S.depth).sub_const S.width)
  exact (((h1.sub h2).const_mul (sideSign S.right)).const_add S.start).congr_deriv
    (by simp [velX, turnIn, turnOut])

theorem hasDerivAt_posY (t : ℝ) : HasDerivAt S.posY (S.velY t) t := by
  have h1 := (hasDerivAt_turnPrimitive (t - S.depth)).comp t ((hasDerivAt_id t).sub_const S.depth)
  have h2 := (hasDerivAt_turnPrimitive (t - S.depth - S.width)).comp t
    (((hasDerivAt_id t).sub_const S.depth).sub_const S.width)
  exact ((((hasDerivAt_id t).const_sub (45 / 2 : ℝ)).add h1).add h2).congr_deriv
    (by simp [velY, turnIn, turnOut])

theorem contDiff_point : ContDiff ℝ ∞ S.point := by
  refine contDiff_piLp' 2 fun i => ?_
  have h : ∀ c : ℝ, ContDiff ℝ ∞ fun t => turnPrimitive (t - c) := fun c =>
    contDiff_turnPrimitive.comp (by fun_prop)
  have h' : ContDiff ℝ ∞ fun t => turnPrimitive (t - S.depth - S.width) :=
    contDiff_turnPrimitive.comp (by fun_prop)
  have hs : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun t => smoothTransition (f t) :=
    fun f hf => smoothTransition.contDiff.comp hf
  fin_cases i <;> simp [point, posX, posY, posZ]
  · exact contDiff_const.add (contDiff_const.mul ((h _).sub h'))
  · exact ((contDiff_const.sub contDiff_id).add (h _)).add h'
  · exact (contDiff_const.add (contDiff_const.mul (hs _ (by fun_prop)))).add
      (contDiff_const.mul (hs _ (by fun_prop)))

theorem contDiff_velocity : ContDiff ℝ ∞ S.velX ∧ ContDiff ℝ ∞ S.velY := by
  have hs : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun t => smoothTransition (f t) :=
    fun f hf => smoothTransition.contDiff.comp hf
  exact ⟨contDiff_const.mul ((hs _ (by fun_prop)).sub (hs _ (by fun_prop))),
    (contDiff_const.add (hs _ (by fun_prop))).add (hs _ (by fun_prop))⟩

theorem differentiable_velocity : Differentiable ℝ S.velX ∧ Differentiable ℝ S.velY :=
  ⟨S.contDiff_velocity.1.differentiable (by simp), S.contDiff_velocity.2.differentiable (by simp)⟩

theorem differentiable_norm : Differentiable ℝ S.normX ∧ Differentiable ℝ S.normY := by
  obtain ⟨hx, hy⟩ := S.differentiable_velocity
  have hn : Differentiable ℝ S.speed := fun t =>
    (((hx t).pow 2).add ((hy t).pow 2)).sqrt (by
      simpa using (show 0 < S.velX t ^ 2 + S.velY t ^ 2 by
        linarith [S.half_le_speed_sq t]).ne')
  exact ⟨fun t => (hy t).neg.div (hn t) (S.speed_pos t).ne',
    fun t => (hx t).div (hn t) (S.speed_pos t).ne'⟩

/-- The bending is bounded. -/
theorem abs_deriv_vel_le (t : ℝ) : |deriv S.velX t| ≤ 8 ∧ |deriv S.velY t| ≤ 8 := by
  have h : ∀ c, HasDerivAt (fun t => smoothTransition (2 * (t - c)))
      (2 * deriv smoothTransition (2 * (t - c))) t := fun c => by
    simpa [mul_comm, Function.comp_def] using
      ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
        (((hasDerivAt_id t).sub_const c).const_mul 2)
  have hb : ∀ x, deriv smoothTransition x ∈ Icc (0 : ℝ) 2 := fun x =>
    ⟨smoothTransition.monotone.deriv_nonneg, deriv_smoothTransition_le_two x⟩
  have h1 : HasDerivAt S.turnIn _ t := h S.depth
  have h2 : HasDerivAt S.turnOut (2 * deriv smoothTransition (2 * (t - S.depth - S.width))) t := by
    have := h (S.depth + S.width)
    simp only [← sub_sub] at this
    exact this
  have eX : HasDerivAt S.velX _ t := (h1.sub h2).const_mul (sideSign S.right)
  have eY : HasDerivAt S.velY _ t := (h1.const_add (-1)).add h2
  rw [eX.deriv, eY.deriv]
  obtain ⟨a, b⟩ := hb (2 * (t - S.depth))
  obtain ⟨c, d⟩ := hb (2 * (t - S.depth - S.width))
  constructor
  · cases S.right <;> simp [sideSign, abs_le] <;> constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-! ### The three parts -/

theorem posX_of_le {t : ℝ} (h : t ≤ S.depth) : S.posX t = S.start := by
  simp [posX, turnPrimitive_of_nonpos (show t - S.depth ≤ 0 by linarith),
    turnPrimitive_of_nonpos (show t - S.depth - S.width ≤ 0 by linarith [S.two_le_width])]

theorem posY_of_le {t : ℝ} (h : t ≤ S.depth) : S.posY t = 45 / 2 - t := by
  simp [posY, turnPrimitive_of_nonpos (show t - S.depth ≤ 0 by linarith),
    turnPrimitive_of_nonpos (show t - S.depth - S.width ≤ 0 by linarith [S.two_le_width])]

theorem posX_of_ge {t : ℝ} (h : S.depth + S.width + 1 / 2 ≤ t) : S.posX t = S.finish := by
  simp [posX, finish,
      turnPrimitive_of_half_le (show 1 / 2 ≤ t - S.depth by linarith [S.two_le_width]),
    turnPrimitive_of_half_le (show 1 / 2 ≤ t - S.depth - S.width by linarith)]

theorem posY_of_ge {t : ℝ} (h : S.depth + S.width + 1 / 2 ≤ t) :
    S.posY t = 45 / 2 + (t - S.length) := by
  simp [posY, length,
    turnPrimitive_of_half_le (show 1 / 2 ≤ t - S.depth by linarith [S.two_le_width]),
    turnPrimitive_of_half_le (show 1 / 2 ≤ t - S.depth - S.width by linarith)]
  ring

theorem posZ_of_nonpos {t : ℝ} (h : t ≤ 0) : S.posZ t = S.first := by
  simp [posZ, smoothTransition.zero_of_nonpos (show 2 * t ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (show 2 * (t - S.length) + 1 ≤ 0 by linarith [S.six_le_length])]

theorem posZ_of_length_le {t : ℝ} (h : S.length ≤ t) : S.posZ t = S.last := by
  simp [posZ, smoothTransition.one_of_one_le (show 1 ≤ 2 * t by linarith [S.six_le_length]),
    smoothTransition.one_of_one_le (show 1 ≤ 2 * (t - S.length) + 1 by linarith)]

theorem abs_posZ_le (t : ℝ) :
    |S.posZ t| ≤ 2 * |S.first| + 2 * |S.layer| + |S.last| := by
  have a : ∀ c x, |c * smoothTransition x| ≤ |c| := fun c x => by
    rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg x)]
    exact mul_le_of_le_one_right (abs_nonneg c) (smoothTransition.le_one x)
  have b := a (S.layer - S.first) (2 * t)
  have c := a (S.last - S.layer) (2 * (t - S.length) + 1)
  have d := abs_sub S.layer S.first
  have e := abs_sub S.last S.layer
  refine (abs_add_three _ _ _).trans ?_
  linarith

theorem posZ_middle {t : ℝ} (h : 1 / 2 ≤ t) (h' : t ≤ S.length - 1 / 2) :
    S.posZ t = S.layer := by
  simp [posZ, smoothTransition.one_of_one_le (show 1 ≤ 2 * t by linarith),
    smoothTransition.zero_of_nonpos (show 2 * (t - S.length) + 1 ≤ 0 by linarith)]

theorem monotone_progress : Monotone fun t => sideSign S.right * S.posX t :=
  monotone_of_hasDerivAt_nonneg (fun t => (S.hasDerivAt_posX t).const_mul _) fun t => by
    rw [velX, ← mul_assoc, S.sideSign_mul_self, one_mul]
    exact sub_nonneg.2 (smoothTransition.monotone (by linarith [S.two_le_width]))

theorem posX_mem (t : ℝ) : S.posX t ∈ uIcc S.start S.finish := by
  have hm := S.monotone_progress
  rcases le_total t S.depth with h | h
  · simp [S.posX_of_le h]
  rcases le_total (S.depth + S.width + 1 / 2) t with h' | h'
  · simp [S.posX_of_ge h']
  have a := hm h
  have b := hm h'
  simp only [S.posX_of_le le_rfl, S.posX_of_ge le_rfl] at a b
  rw [mem_uIcc]
  revert a b
  cases S.right <;> simp [sideSign] <;> intros <;> [right; left] <;> constructor <;> linarith

theorem antitoneOn_posY : AntitoneOn S.posY (Iic (S.depth + S.width)) := fun x hx y hy hxy => by
  have := antitone_turnPrimitive_sub (show x - S.depth ≤ y - S.depth by linarith)
  simp only [mem_Iic] at hx hy
  simp only [posY, turnPrimitive_of_nonpos (show x - S.depth - S.width ≤ 0 by linarith),
    turnPrimitive_of_nonpos (show y - S.depth - S.width ≤ 0 by linarith)]
  simp only at this
  linarith

theorem monotoneOn_posY : MonotoneOn S.posY (Ici (S.depth + 1 / 2)) := fun x hx y hy hxy => by
  simp only [mem_Ici] at hx hy
  have := monotone_turnPrimitive (show x - S.depth - S.width ≤ y - S.depth - S.width by linarith)
  simp only [posY, turnPrimitive_of_half_le (show 1 / 2 ≤ x - S.depth by linarith),
    turnPrimitive_of_half_le (show 1 / 2 ≤ y - S.depth by linarith)]
  linarith

/-- The course with its turns stays in a band of width one. -/
theorem posY_mem_band {t : ℝ} (h : S.depth ≤ t) (h' : t ≤ S.depth + S.width + 1 / 2) :
    S.posY t ∈ Icc (45 / 2 - S.depth - 1 / 2) (45 / 2 - S.depth + 1 / 2) := by
  have w := S.two_le_width
  have hl := turnLoss_mem
  have em : S.posY (S.depth + S.width) = 45 / 2 - S.depth - turnLoss := by
    simp [posY, turnPrimitive_of_half_le (show 1 / 2 ≤ S.width by linarith),
      turnPrimitive_of_nonpos (le_refl (0 : ℝ))]
    ring
  have e1 := S.posY_of_le (le_refl S.depth)
  have e2 := S.posY_of_ge (le_refl (S.depth + S.width + 1 / 2))
  simp only [length] at e2
  rcases le_total t (S.depth + S.width) with c | c
  · have a := S.antitoneOn_posY (show S.depth ≤ S.depth + S.width by linarith) c h
    have b :=
        S.antitoneOn_posY c (show S.depth + S.width ∈ Iic (S.depth + S.width) from self_mem_Iic) c
    constructor <;> linarith [hl.1, hl.2]
  · have a := S.monotoneOn_posY (show S.depth + 1 / 2 ≤ S.depth + S.width by linarith)
      (show S.depth + 1 / 2 ≤ t by linarith) c
    have b := S.monotoneOn_posY (show S.depth + 1 / 2 ≤ t by linarith)
      (show S.depth + 1 / 2 ≤ S.depth + S.width + 1 / 2 by linarith) h'
    constructor <;> linarith [hl.1, hl.2]

theorem posY_ge (t : ℝ) : 45 / 2 - S.depth - 1 / 2 ≤ S.posY t := by
  rcases le_total t S.depth with h | h
  · linarith [S.posY_of_le h]
  rcases le_total (S.depth + S.width + 1 / 2) t with h' | h'
  · have e := S.posY_of_ge h'
    simp only [length] at e
    linarith [turnLoss_mem.2]
  · exact (S.posY_mem_band h h').1

/-- Along the course and its turns the staple advances. -/
theorem velX_pos {t : ℝ} (h : S.depth < t) (h' : t < S.depth + S.width + 1 / 2) :
    0 < sideSign S.right * S.velX t := by
  rw [velX, ← mul_assoc, S.sideSign_mul_self, one_mul, sub_pos]
  rcases (S.turn_mem t).2.2 with e | e <;> rw [e]
  · exact smoothTransition.pos_of_pos (by linarith)
  · exact smoothTransition.lt_one_of_lt_one (by linarith)

theorem velX_velY_of_le {t : ℝ} (h : t ≤ S.depth) : S.velX t = 0 ∧ S.velY t = -1 := by
  simp [velX, velY, turnIn, turnOut,
    smoothTransition.zero_of_nonpos (show 2 * (t - S.depth) ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (show 2 * (t - S.depth - S.width) ≤ 0 by
      linarith [S.two_le_width])]

theorem velX_velY_of_ge {t : ℝ} (h : S.depth + S.width + 1 / 2 ≤ t) :
    S.velX t = 0 ∧ S.velY t = 1 := by
  simp [velX, velY, turnIn, turnOut,
    smoothTransition.one_of_one_le (show 1 ≤ 2 * (t - S.depth) by linarith [S.two_le_width]),
    smoothTransition.one_of_one_le (show 1 ≤ 2 * (t - S.depth - S.width) by linarith)]

theorem strictMonoOn_progress :
    StrictMonoOn (fun t => sideSign S.right * S.posX t)
      (Icc S.depth (S.depth + S.width + 1 / 2)) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun t _ => ((S.hasDerivAt_posX t).const_mul _).continuousAt.continuousWithinAt)
    (fun t _ => ((S.hasDerivAt_posX t).const_mul _).hasDerivWithinAt) fun t ht => by
      rw [interior_Icc] at ht; exact S.velX_pos ht.1 ht.2

/-! ### The offsets of the shadow -/

/-- The distinct offsets of the shadow by less than the width of a strand are distinct. -/
theorem shadowOffset_inj {t t' u u' : ℝ} (hu : |u| ≤ 3 / 500) (hu' : |u'| ≤ 3 / 500)
    (e1 : S.posX t + u * S.normX t = S.posX t' + u' * S.normX t')
    (e2 : S.posY t + u * S.normY t = S.posY t' + u' * S.normY t') : t = t' ∧ u = u' := by
  wlog hle : t ≤ t' generalizing t t' u u'
  · obtain ⟨a, b⟩ := this hu' hu e1.symm e2.symm (le_of_not_ge hle)
    exact ⟨a.symm, b.symm⟩
  have bd : ∀ {v n : ℝ}, |v| ≤ 3 / 500 → |n| ≤ 1 → |v * n| ≤ 3 / 500 := fun {v n} hv hn => by
    rw [abs_mul]; exact (mul_le_mul hv hn (abs_nonneg n) (by norm_num)).trans (by norm_num)
  set P := S.posX t + u * S.normX t with hP
  set Q := S.posY t + u * S.normY t with hQ
  have x0 := abs_le.1 (bd hu (S.norm_abs_le t).1)
  have y0 := abs_le.1 (bd hu (S.norm_abs_le t).2)
  have x1 := abs_le.1 (bd hu' (S.norm_abs_le t').1)
  have y1 := abs_le.1 (bd hu' (S.norm_abs_le t').2)
  rcases hle.eq_or_lt with rfl | hlt
  · refine ⟨rfl, ?_⟩
    have := S.norm_sq_eq_one t
    have a : (u - u') * S.normX t = 0 := by linarith
    have b : (u - u') * S.normY t = 0 := by linarith
    have : (u - u') * (S.normX t ^ 2 + S.normY t ^ 2) = 0 := by
      linear_combination S.normX t * a + S.normY t * b
    rw [S.norm_sq_eq_one] at this
    linarith
  exfalso
  have hsame : t' ≤ S.depth + S.width ∨ S.depth + 1 / 2 ≤ t := by
    by_contra! h
    have hm := S.monotone_progress
    have a := hm h.2.le
    have b := hm h.1.le
    have p1 : S.posX (S.depth + 1 / 2) = S.start + sideSign S.right * (1 / 2 - turnLoss) := by
      simp only [posX, add_sub_cancel_left, turnPrimitive_of_half_le (le_refl (1 / 2 : ℝ)),
        turnPrimitive_of_nonpos (show 1 / 2 - S.width ≤ 0 by linarith [S.two_le_width]), sub_zero]
    have p2 : S.posX (S.depth + S.width) =
        S.start + sideSign S.right * (S.width - turnLoss) := by
      simp [posX, turnPrimitive_of_half_le (show 1 / 2 ≤ S.width by linarith [S.two_le_width]),
        turnPrimitive_of_nonpos (le_refl (0 : ℝ))]
    simp only [p1, p2] at a b
    have w := S.two_le_width
    revert a b
    cases S.right <;> simp [sideSign] <;> intros <;> linarith
  have hX : ∀ v ∈ Icc t t', |S.posX v - P| ≤ 3 / 500 := fun v hv => by
    have a := S.monotone_progress hv.1
    have b := S.monotone_progress hv.2
    rw [abs_le]
    revert a b
    cases S.right <;> simp [sideSign] <;> intros <;> constructor <;> linarith
  have hY : ∀ v ∈ Icc t t', |S.posY v - Q| ≤ 3 / 500 := fun v hv => by
    rw [abs_le]
    rcases hsame with h | h
    · have a := S.antitoneOn_posY (show t ≤ _ by linarith) (show v ≤ _ by linarith [hv.2]) hv.1
      have b := S.antitoneOn_posY (show v ≤ _ by linarith [hv.2]) (show t' ≤ _ from h) hv.2
      constructor <;> linarith
    · have a := S.monotoneOn_posY (show _ ≤ t from h) (show _ ≤ v by linarith [hv.1]) hv.1
      have b := S.monotoneOn_posY (show _ ≤ v by linarith [hv.1]) (show _ ≤ t' by linarith) hv.2
      constructor <;> linarith
  let f := fun v => (S.posX v - P) * S.velX v + (S.posY v - Q) * S.velY v
  have hf : ∀ v, HasDerivAt f (S.velX v * S.velX v + (S.posX v - P) * deriv S.velX v +
      (S.velY v * S.velY v + (S.posY v - Q) * deriv S.velY v)) v := fun v =>
    (((S.hasDerivAt_posX v).sub_const P).mul (S.differentiable_velocity.1 v).hasDerivAt).add
      (((S.hasDerivAt_posY v).sub_const Q).mul (S.differentiable_velocity.2 v).hasDerivAt)
  have hmono : StrictMonoOn f (Icc t t') := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc t t')
      (fun v _ => (hf v).continuousAt.continuousWithinAt) (fun v _ => (hf v).hasDerivWithinAt)
      fun v hv => ?_
    have hv' := interior_subset hv
    have s := S.half_le_speed_sq v
    have a := mul_le_mul (hX v hv') (S.abs_deriv_vel_le v).1 (abs_nonneg _) (by norm_num)
    have b := mul_le_mul (hY v hv') (S.abs_deriv_vel_le v).2 (abs_nonneg _) (by norm_num)
    rw [← abs_mul, abs_le] at a b
    nlinarith
  have z0 : f t = 0 := by
    have := S.vel_norm t
    simp only [f, hP, hQ]
    linear_combination -u * this
  have z1 : f t' = 0 := by
    have := S.vel_norm t'
    simp only [f, e1, e2]
    linear_combination -u' * this
  exact absurd (hmono (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hlt) (by simp [z0, z1])

theorem abs_tubeRadius_mul {e : ℂ} (he : ‖e‖ ≤ 3 / 2) : |tubeRadius * e.re| ≤ 3 / 500 := by
  have := Complex.abs_re_le_norm e
  rw [tubeRadius, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 250)]
  linarith

/-! ### Time -/

theorem hasDerivAt_time (s : ℝ) :
    HasDerivAt S.time (1 + (S.length - 1) * deriv smoothTransition s) s :=
  (hasDerivAt_id' s).add (((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    s).hasDerivAt.const_mul _)

theorem deriv_time_pos (s : ℝ) : 0 < 1 + (S.length - 1) * deriv smoothTransition s := by
  have : 0 ≤ deriv smoothTransition s := smoothTransition.monotone.deriv_nonneg
  nlinarith [S.six_le_length]

theorem strictMono_time : StrictMono S.time :=
  strictMono_of_hasDerivAt_pos S.hasDerivAt_time S.deriv_time_pos

theorem time_of_nonpos {s : ℝ} (h : s ≤ 0) : S.time s = s := by
  simp [time, smoothTransition.zero_of_nonpos h]

theorem time_of_one_le {s : ℝ} (h : 1 ≤ s) : S.time s = S.length + (s - 1) := by
  simp [time, smoothTransition.one_of_one_le h]; ring

theorem time_mem {s : ℝ} (h : s ∈ Icc (0 : ℝ) 1) : S.time s ∈ Icc 0 S.length := by
  have a := S.strictMono_time.monotone h.1
  have b := S.strictMono_time.monotone h.2
  rw [S.time_of_nonpos le_rfl] at a
  rw [S.time_of_one_le le_rfl] at b
  constructor <;> linarith

theorem exists_time {t : ℝ} (h : t ∈ Ioo 0 S.length) : ∃ s ∈ Ioo (0 : ℝ) 1, S.time s = t := by
  obtain ⟨s, hs, e⟩ := intermediate_value_Ioo zero_le_one
    (fun s _ => (S.hasDerivAt_time s).continuousAt.continuousWithinAt)
    (show t ∈ Ioo (S.time 0) (S.time 1) by
      simpa [S.time_of_nonpos le_rfl, S.time_of_one_le le_rfl] using h)
  exact ⟨s, hs, e⟩

theorem contDiff_curve : ContDiff ℝ ∞ S.curve :=
  S.contDiff_point.comp (contDiff_id.add (contDiff_const.mul smoothTransition.contDiff))

/-- The shadow of the velocity. -/
theorem deriv_curve (s : ℝ) :
    deriv S.curve s 0 = (1 + (S.length - 1) * deriv smoothTransition s) * S.velX (S.time s) ∧
      deriv S.curve s 1 =
        (1 + (S.length - 1) * deriv smoothTransition s) * S.velY (S.time s) := by
  have hd := (S.contDiff_curve.differentiable (by simp) s).hasDerivAt
  have hi : ∀ i : Fin 3, HasDerivAt (fun r => S.curve r i) (deriv S.curve s i) s := fun i =>
    (PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 (S.curve s) i).hasFDerivAt.comp_hasDerivAt s hd
  refine ⟨?_, ?_⟩
  · refine (hi 0).unique ?_
    simpa [curve, point, mul_comm, Function.comp_def] using
      (S.hasDerivAt_posX _).comp s (S.hasDerivAt_time s)
  · refine (hi 1).unique ?_
    simpa [curve, point, mul_comm, Function.comp_def] using
      (S.hasDerivAt_posY _).comp s (S.hasDerivAt_time s)

theorem shadow_regular (s : ℝ) : deriv S.curve s 0 ≠ 0 ∨ deriv S.curve s 1 ≠ 0 := by
  obtain ⟨e0, e1⟩ := S.deriv_curve s
  have h := (S.deriv_time_pos s).ne'
  by_contra! hz
  have a : S.velX (S.time s) = 0 := by simpa [e0, h] using hz.1
  have b : S.velY (S.time s) = 0 := by simpa [e1, h] using hz.2
  have := S.half_le_speed_sq (S.time s)
  norm_num [a, b] at this

/-- The tube of the curve is the ribbon after the change of time. -/
theorem ribbonTube_curve (p : ℝ × ℂ) :
    ribbonTube S.curve p = S.ribbon (S.time p.1, p.2) := by
  obtain ⟨e0, e1⟩ := S.deriv_curve p.1
  have hc := S.deriv_time_pos p.1
  set c := 1 + (S.length - 1) * deriv smoothTransition p.1
  have hn : √((c * S.velX (S.time p.1)) ^ 2 + (c * S.velY (S.time p.1)) ^ 2) =
      c * S.speed (S.time p.1) := by
    rw [mul_pow, mul_pow, ← mul_add, sqrt_mul (sq_nonneg c), sqrt_sq hc.le, speed]
  have := S.speed_pos (S.time p.1)
  ext i
  fin_cases i <;>
    simp [ribbonTube, shadowNormal, ribbon, curve, point, e0, e1, hn, normX, normY] <;>
    first | done | (field_simp; done) | (field_simp; simp)

/-- The ribbon is immersed. -/
theorem bijective_fderiv_ribbonTube (p : ℝ × ℂ) (hp : ‖p.2‖ ≤ 3 / 2) :
    Function.Bijective (fderiv ℝ (ribbonTube S.curve) p) := by
  rw [show ribbonTube S.curve = S.ribbon ∘ fun q : ℝ × ℂ => (S.time q.1, q.2) from
    funext S.ribbonTube_curve]
  set t := S.time p.1 with ht
  set c := 1 + (S.length - 1) * deriv smoothTransition p.1 with hc
  have hcpos : 0 < c := S.deriv_time_pos p.1
  obtain ⟨hnx, hny⟩ := S.differentiable_norm
  have hre : HasFDerivAt (fun q : ℝ × ℂ => q.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, p.2) :=
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
  have him : HasFDerivAt (fun q : ℝ × ℂ => q.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, p.2) :=
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
  have hZ : Differentiable ℝ S.posZ := fun v => by
    simpa [point] using (contDiff_piLp 2 |>.1 S.contDiff_point 2).differentiable (by simp) v
  have hfst : HasFDerivAt (fun q : ℝ × ℂ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) (t, p.2) :=
    hasFDerivAt_fst
  have hx := ((S.hasDerivAt_posX t).comp_hasFDerivAt (f := fun q : ℝ × ℂ => q.1) (t, p.2) hfst).add
    ((hre.const_mul tubeRadius).mul
      ((hnx t).hasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℂ => q.1) (t, p.2) hfst))
  have hy := ((S.hasDerivAt_posY t).comp_hasFDerivAt (f := fun q : ℝ × ℂ => q.1) (t, p.2) hfst).add
    ((hre.const_mul tubeRadius).mul
      ((hny t).hasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℂ => q.1) (t, p.2) hfst))
  have hz := ((hZ t).hasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℂ => q.1) (t, p.2) hfst).add
    (him.const_mul tubeRadius)
  have hd : DifferentiableAt ℝ S.ribbon (t, p.2) := by
    refine (differentiableAt_piLp 2).2 fun i => ?_
    fin_cases i <;> simp [ribbon]
    exacts [hx.differentiableAt, hy.differentiableAt, hz.differentiableAt]
  have hτ : HasFDerivAt (fun q : ℝ × ℂ => (S.time q.1, q.2))
      ((c • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    ((S.hasDerivAt_time p.1).comp_hasFDerivAt p hasFDerivAt_fst).prodMk hasFDerivAt_snd
  rw [(hd.hasFDerivAt.comp p hτ).fderiv]
  have hinj : Function.Injective ((fderiv ℝ S.ribbon (t, p.2)).comp
      ((c • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ))) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hi : ∀ i : Fin 3, HasFDerivAt (fun q => S.ribbon q i)
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp (fderiv ℝ S.ribbon (t, p.2))) (t, p.2) :=
      fun i => (PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 (S.ribbon (t, p.2)) i).hasFDerivAt.comp
        (t, p.2) hd.hasFDerivAt
    have k0 := DFunLike.congr_fun ((hi 0).unique (by simpa [ribbon] using! hx)) (c * v.1, v.2)
    have k1 := DFunLike.congr_fun ((hi 1).unique (by simpa [ribbon] using! hy)) (c * v.1, v.2)
    have k2 := DFunLike.congr_fun ((hi 2).unique (by simpa [ribbon] using! hz)) (c * v.1, v.2)
    have hv' : fderiv ℝ S.ribbon (t, p.2) (c * v.1, v.2) = 0 := by simpa using hv
    simp [hv'] at k0 k1 k2
    have hperp : deriv S.normX t * S.velX t + deriv S.normY t * S.velY t =
        -(S.normX t * deriv S.velX t + S.normY t * deriv S.velY t) := by
      obtain ⟨hvx, hvy⟩ := S.differentiable_velocity
      have h0 : HasDerivAt (fun v => S.velX v * S.normX v + S.velY v * S.normY v) 0 t := by
        simpa [S.vel_norm] using hasDerivAt_const t (0 : ℝ)
      have := h0.unique (((hvx t).hasDerivAt.mul (hnx t).hasDerivAt).add
        ((hvy t).hasDerivAt.mul (hny t).hasDerivAt))
      linarith
    set u := tubeRadius * p.2.re with hu
    have key : c * v.1 * (S.velX t ^ 2 + S.velY t ^ 2 -
        u * (S.normX t * deriv S.velX t + S.normY t * deriv S.velY t)) = 0 := by
      linear_combination -S.velX t * k0 - S.velY t * k1 -
        tubeRadius * v.2.re * S.vel_norm t - c * v.1 * u * hperp
    have hpos : 0 < S.velX t ^ 2 + S.velY t ^ 2 -
        u * (S.normX t * deriv S.velX t + S.normY t * deriv S.velY t) := by
      have a := mul_le_mul (S.norm_abs_le t).1 (S.abs_deriv_vel_le t).1 (abs_nonneg _) zero_le_one
      have b := mul_le_mul (S.norm_abs_le t).2 (S.abs_deriv_vel_le t).2 (abs_nonneg _) zero_le_one
      rw [← abs_mul] at a b
      have d := (abs_add_le (S.normX t * deriv S.velX t) (S.normY t * deriv S.velY t)).trans
        (add_le_add a b)
      have e := mul_le_mul (abs_tubeRadius_mul hp) d (abs_nonneg _) (by norm_num)
      rw [← abs_mul, abs_le] at e
      linarith [S.half_le_speed_sq t]
    have v1 : v.1 = 0 := by
      rcases mul_eq_zero.1 key with h | h
      · exact (mul_eq_zero.1 h).resolve_left hcpos.ne'
      · exact absurd h hpos.ne'
    simp [v1, tubeRadius] at k0 k1 k2
    have r0 : v.2.re * (S.normX t ^ 2 + S.normY t ^ 2) = 0 := by
      rcases k0 with k0 | k0 <;> rcases k1 with k1 | k1 <;> simp [k0, k1]
    rw [S.norm_sq_eq_one, mul_one] at r0
    exact Prod.ext v1 (Complex.ext r0 k2)
  exact ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((fderiv ℝ S.ribbon (t, p.2)).comp _).toLinearMap) (by simp) |>.1 hinj⟩

end Staple

end Canon.CraneYetter

end
