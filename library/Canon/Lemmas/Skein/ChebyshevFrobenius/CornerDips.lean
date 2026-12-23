/-
The two dips of the corner model of the finger move, in the coordinates of the standard ball.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerModel

/-!
# The two dips of the corner model

The corner model of the finger move (`Canon.Lemmas.Skein.ChebyshevFrobenius.CornerModel`) dips
the western and the southern arm of the flat cross.  This file describes the two dips in the
coordinates of the standard ball:

* `Skein.KCF.cornerFinger` is the finger, `(τ, σ) ↦ cornerFingerChart (cornerStrip (τ, σ))`: the
  point `(-14/5 + τ / 20, b + κ σ / 4, cornerDip τ / 50)`, where the centre `b` and the scale `κ`
  of the layer depend on the depth only;
* `Skein.KCF.cornerSag` is the sag, `(τ, σ) ↦ cornerSagChart (cornerStrip (τ, σ))`: the point
  `(-(a + κ σ / 4), -14/5 + τ / 20, cornerDip τ / 120)`.

Each of the two is an injective immersion of the plane.  Its core advances with the constant
speed `1/20` along its own arm and its transverse derivative is horizontal, across the arm, on
the left of the core: the band is seen from above everywhere.  The finger moves south only at
the heights `z ≤ -3/100` and the sag stays at the heights `z ≥ -1/48`, so that wherever a point
of the sag lies over a point of the finger, it lies above it by at least `11/1200`.

## Main definitions and statements

* `Skein.KCF.cornerFinger`, `Skein.KCF.cornerSag`: the two dips in the coordinates of the ball.
* `Skein.KCF.cornerFinger_of_le_abs`, `Skein.KCF.cornerSag_of_le_abs`,
  `Skein.KCF.cornerFinger_of_abs_le`, `Skein.KCF.cornerSag_of_abs_le`: their flat ends and their
  bottoms.
* `Skein.KCF.injective_cornerFinger`, `Skein.KCF.injective_fderiv_cornerFinger`,
  `Skein.KCF.injective_cornerSag`, `Skein.KCF.injective_fderiv_cornerSag`: they are injective
  immersions.
* `Skein.KCF.deriv_cornerFinger_core_zero`, `Skein.KCF.fderiv_cornerFinger_snd`,
  `Skein.KCF.cornerFinger_left`, `Skein.KCF.deriv_cornerSag_core_one`,
  `Skein.KCF.fderiv_cornerSag_snd`, `Skein.KCF.cornerSag_left`: the velocity of the core and the
  transverse derivative; the transverse derivative is on the left of the core.
* `Skein.KCF.cornerFinger_add_le_cornerSag`: the sag passes above the finger.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open Skein.StripSlide

/-- The finger of the corner model, in the coordinates of the standard ball. -/
def cornerFinger (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cornerFingerChart (cornerStrip q)

/-- The sag of the corner model, in the coordinates of the standard ball. -/
def cornerSag (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cornerSagChart (cornerStrip q)

/-! ### Coordinates -/

@[simp]
theorem cornerFinger_apply_zero (q : ℝ × ℝ) : cornerFinger q 0 = -(14 / 5) + 1 / 20 * q.1 := rfl

theorem cornerFinger_apply_one (q : ℝ × ℝ) :
    cornerFinger q 1 = -(14 / 5) * (1 - step (-2) (-(3 / 2)) (cornerDip q.1)) +
      (1 / 80 + 79 / 80 * step (-(2 / 5)) (-(1 / 5)) (cornerDip q.1)) * (q.2 / 4) := rfl

@[simp]
theorem cornerFinger_apply_two (q : ℝ × ℝ) : cornerFinger q 2 = 1 / 50 * cornerDip q.1 := rfl

theorem cornerSag_apply_zero (q : ℝ × ℝ) :
    cornerSag q 0 = -(14 / 5 * (1 - step (-2) (-1) (cornerDip q.1)) +
      (1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) (cornerDip q.1)) * (q.2 / 4)) := by
  rw [cornerSag, cornerSagChart_apply_zero]
  rfl

@[simp]
theorem cornerSag_apply_one (q : ℝ × ℝ) : cornerSag q 1 = -(14 / 5) + 1 / 20 * q.1 := by
  rw [cornerSag, cornerSagChart_apply_one]
  rfl

@[simp]
theorem cornerSag_apply_two (q : ℝ × ℝ) : cornerSag q 2 = 1 / 120 * cornerDip q.1 := by
  rw [cornerSag, cornerSagChart_apply_two]
  rfl

theorem contDiff_cornerFinger : ContDiff ℝ ∞ cornerFinger :=
  contDiff_cornerFingerChart.comp (contDiff_dipStrip contDiff_cornerDip)

theorem contDiff_cornerSag : ContDiff ℝ ∞ cornerSag :=
  contDiff_cornerSagChart.comp (contDiff_dipStrip contDiff_cornerDip)

/-- Near its two ends the strip of the dips is the flat strip. -/
theorem cornerStrip_of_le_abs {τ : ℝ} (hτ : 2 ≤ |τ|) (σ : ℝ) :
    cornerStrip (τ, σ) = !₂[τ, σ / 4, 0] := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact cornerDip_of_le_abs hτ

/-- Near its two ends the finger is the western arm of the flat cross. -/
theorem cornerFinger_of_le_abs {τ : ℝ} (hτ : 2 ≤ |τ|) (σ : ℝ) :
    cornerFinger (τ, σ) = !₂[-(14 / 5) + τ / 20, σ / 4, 0] := by
  rw [cornerFinger, cornerStrip_of_le_abs hτ, cornerFingerChart_flat]

/-- Near its two ends the sag is the southern arm of the flat cross, run through northwards. -/
theorem cornerSag_of_le_abs {τ : ℝ} (hτ : 2 ≤ |τ|) (σ : ℝ) :
    cornerSag (τ, σ) = !₂[-(σ / 4), -(14 / 5) + τ / 20, 0] := by
  rw [cornerSag, cornerStrip_of_le_abs hτ, cornerSagChart_flat]

/-- The bottom of the finger. -/
theorem cornerFinger_of_abs_le {τ : ℝ} (hτ : |τ| ≤ 3 / 2) (σ : ℝ) :
    cornerFinger (τ, σ) = !₂[-(14 / 5) + τ / 20, -(14 / 5) + σ / 320, -(1 / 20)] :=
  cornerFingerChart_cornerStrip_of_abs_le hτ σ

/-- The bottom of the sag. -/
theorem cornerSag_of_abs_le {τ : ℝ} (hτ : |τ| ≤ 3 / 2) (σ : ℝ) :
    cornerSag (τ, σ) = !₂[-(14 / 5) - σ / 320, -(14 / 5) + τ / 20, -(1 / 48)] :=
  cornerSagChart_cornerStrip_of_abs_le hτ σ

/-- The two bands of the new crossing, as pieces of the two dips. -/
theorem cornerCross_overStrip_eq_cornerSag {t s : ℝ} (ht : |t| ≤ 6) (hs : |s| ≤ 1) :
    cornerCross (overStrip (t, s)) = cornerSag (t / 4, s) := by
  rw [cornerCross_overStrip t hs, cornerSag_of_abs_le (by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith), show t / 4 / 20 = t / 80 by ring]

theorem cornerCross_underStrip_eq_cornerFinger {t s : ℝ} (ht : |t| ≤ 6) (hs : |s| ≤ 1) :
    cornerCross (underStrip (t, s)) = cornerFinger (-t / 4, s) := by
  rw [cornerCross_underStrip t hs, cornerFinger_of_abs_le (by
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith), show -(14 / 5) + -t / 4 / 20 = -(14 / 5) - t / 80 by ring]

/-! ### Injectivity -/

theorem injective_cornerFinger : Function.Injective cornerFinger := fun _ _ h =>
  dipStrip_injective cornerDip (injective_cornerFingerChart h)

theorem injective_cornerSag : Function.Injective cornerSag := fun _ _ h =>
  dipStrip_injective cornerDip (injective_cornerSagChart h)

/-! ### The velocity of the core and the transverse derivative -/

/-- The core of the finger advances with the speed `1/20` along the first axis. -/
theorem hasDerivAt_cornerFinger_zero (t s : ℝ) :
    HasDerivAt (fun τ => cornerFinger (τ, s) 0) (1 / 20) t := by
  have h : (fun τ : ℝ => cornerFinger (τ, s) 0) = fun τ => -(14 / 5) + 1 / 20 * τ := by
    funext τ
    rfl
  rw [h]
  simpa using ((hasDerivAt_id t).const_mul (1 / 20 : ℝ)).const_add (-(14 / 5 : ℝ))

theorem deriv_cornerFinger_core_zero (t : ℝ) :
    deriv (fun τ => cornerFinger (τ, 0) 0) t = 1 / 20 :=
  (hasDerivAt_cornerFinger_zero t 0).deriv

/-- The core of the sag advances with the speed `1/20` along the second axis. -/
theorem hasDerivAt_cornerSag_one (t s : ℝ) :
    HasDerivAt (fun τ => cornerSag (τ, s) 1) (1 / 20) t := by
  have h : (fun τ : ℝ => cornerSag (τ, s) 1) = fun τ => -(14 / 5) + 1 / 20 * τ := by
    funext τ
    exact cornerSag_apply_one (τ, s)
  rw [h]
  simpa using ((hasDerivAt_id t).const_mul (1 / 20 : ℝ)).const_add (-(14 / 5 : ℝ))

theorem deriv_cornerSag_core_one (t : ℝ) : deriv (fun τ => cornerSag (τ, 0) 1) t = 1 / 20 :=
  (hasDerivAt_cornerSag_one t 0).deriv

/-- The transverse derivative of the finger: horizontal, along the second axis. -/
theorem fderiv_cornerFinger_snd (t s : ℝ) (k : Fin 3) :
    fderiv ℝ cornerFinger (t, s) (0, 1) k =
      ![0, (1 / 80 + 79 / 80 * step (-(2 / 5)) (-(1 / 5)) (cornerDip t)) / 4, 0] k := by
  have hd : DifferentiableAt ℝ cornerFinger (t, s) :=
    contDiff_cornerFinger.differentiable (by simp) _
  refine (hasDerivAt_snd_coord hd k).unique ?_
  fin_cases k
  · show HasDerivAt (fun _ : ℝ => -(14 / 5) + 1 / 20 * t) 0 s
    exact hasDerivAt_const s _
  · have h : (fun y : ℝ => cornerFinger (t, y) 1) = fun y =>
        -(14 / 5) * (1 - step (-2) (-(3 / 2)) (cornerDip t)) +
          (1 / 80 + 79 / 80 * step (-(2 / 5)) (-(1 / 5)) (cornerDip t)) / 4 * y := by
      funext y
      rw [cornerFinger_apply_one]
      ring
    show HasDerivAt (fun y : ℝ => cornerFinger (t, y) 1)
      ((1 / 80 + 79 / 80 * step (-(2 / 5)) (-(1 / 5)) (cornerDip t)) / 4) s
    rw [h]
    simpa using ((hasDerivAt_id s).const_mul
      ((1 / 80 + 79 / 80 * step (-(2 / 5)) (-(1 / 5)) (cornerDip t)) / 4)).const_add
        (-(14 / 5) * (1 - step (-2) (-(3 / 2)) (cornerDip t)))
  · show HasDerivAt (fun _ : ℝ => 1 / 50 * cornerDip t) 0 s
    exact hasDerivAt_const s _

/-- The transverse derivative of the sag: horizontal, against the first axis. -/
theorem fderiv_cornerSag_snd (t s : ℝ) (k : Fin 3) :
    fderiv ℝ cornerSag (t, s) (0, 1) k =
      ![-((1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) (cornerDip t)) / 4), 0, 0] k := by
  have hd : DifferentiableAt ℝ cornerSag (t, s) :=
    contDiff_cornerSag.differentiable (by simp) _
  refine (hasDerivAt_snd_coord hd k).unique ?_
  fin_cases k
  · have h : (fun y : ℝ => cornerSag (t, y) 0) = fun y =>
        -(14 / 5 * (1 - step (-2) (-1) (cornerDip t))) +
          -((1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) (cornerDip t)) / 4) * y := by
      funext y
      rw [cornerSag_apply_zero]
      ring
    show HasDerivAt (fun y : ℝ => cornerSag (t, y) 0)
      (-((1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) (cornerDip t)) / 4)) s
    rw [h]
    simpa using ((hasDerivAt_id s).const_mul
      (-((1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) (cornerDip t)) / 4))).const_add
        (-(14 / 5 * (1 - step (-2) (-1) (cornerDip t))))
  · have h : (fun y : ℝ => cornerSag (t, y) 1) = fun _ => -(14 / 5) + 1 / 20 * t := by
      funext y
      exact cornerSag_apply_one (t, y)
    show HasDerivAt (fun y : ℝ => cornerSag (t, y) 1) 0 s
    rw [h]
    exact hasDerivAt_const s _
  · have h : (fun y : ℝ => cornerSag (t, y) 2) = fun _ => 1 / 120 * cornerDip t := by
      funext y
      exact cornerSag_apply_two (t, y)
    show HasDerivAt (fun y : ℝ => cornerSag (t, y) 2) 0 s
    rw [h]
    exact hasDerivAt_const s _

/-- The scale of the layers of the chart of the finger is at least `1/80` and at most `1`. -/
theorem cornerFingerScale_mem (z : ℝ) :
    1 / 80 ≤ 1 / 80 + 79 / 80 * step (-(2 / 5)) (-(1 / 5)) z ∧
      1 / 80 + 79 / 80 * step (-(2 / 5)) (-(1 / 5)) z ≤ 1 := by
  have h0 := step_nonneg (-(2 / 5)) (-(1 / 5)) z
  have h1 := step_le_one (-(2 / 5)) (-(1 / 5)) z
  constructor <;> linarith

/-- The scale of the layers of the chart of the sag is at least `1/80` and at most `1`. -/
theorem cornerSagScale_mem (z : ℝ) :
    1 / 80 ≤ 1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) z ∧
      1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) z ≤ 1 := by
  have h0 := step_nonneg (-1) (-(1 / 2)) z
  have h1 := step_le_one (-1) (-(1 / 2)) z
  constructor <;> linarith

/-- **The finger is seen from above.**  The plan of its transverse derivative is on the left of
the plan of the velocity of its core. -/
theorem cornerFinger_left (t : ℝ) :
    0 < deriv (fun τ => cornerFinger (τ, 0) 0) t * fderiv ℝ cornerFinger (t, 0) (0, 1) 1 -
      deriv (fun τ => cornerFinger (τ, 0) 1) t * fderiv ℝ cornerFinger (t, 0) (0, 1) 0 := by
  rw [deriv_cornerFinger_core_zero, fderiv_cornerFinger_snd, fderiv_cornerFinger_snd]
  have := (cornerFingerScale_mem (cornerDip t)).1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
  linarith

/-- **The sag is seen from above.**  The plan of its transverse derivative is on the left of
the plan of the velocity of its core. -/
theorem cornerSag_left (t : ℝ) :
    0 < deriv (fun τ => cornerSag (τ, 0) 0) t * fderiv ℝ cornerSag (t, 0) (0, 1) 1 -
      deriv (fun τ => cornerSag (τ, 0) 1) t * fderiv ℝ cornerSag (t, 0) (0, 1) 0 := by
  rw [deriv_cornerSag_core_one, fderiv_cornerSag_snd, fderiv_cornerSag_snd]
  have := (cornerSagScale_mem (cornerDip t)).1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_sub]
  linarith

/-- A map of the plane to `ℝ³` whose derivative along the first variable has a nonzero
coordinate `i`, while its derivative along the second variable has the coordinate `i` zero and a
nonzero coordinate `j`, is an immersion at the point. -/
private theorem injective_fderiv_of_coord {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {t s : ℝ}
    (i j : Fin 3) (hi : fderiv ℝ F (t, s) (1, 0) i ≠ 0) (hi' : fderiv ℝ F (t, s) (0, 1) i = 0)
    (hj : fderiv ℝ F (t, s) (0, 1) j ≠ 0) : Function.Injective (fderiv ℝ F (t, s)) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have hp' : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hp', map_add, map_smul, map_smul] at hp
  have e := fun k : Fin 3 => congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v k) hp
  have ei := e i
  have ej := e j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at ei ej
  rw [hi', mul_zero, add_zero] at ei
  have h1 : p.1 = 0 := (mul_eq_zero.1 ei).resolve_right hi
  rw [h1, zero_mul, zero_add] at ej
  have h2 : p.2 = 0 := (mul_eq_zero.1 ej).resolve_right hj
  exact Prod.ext h1 h2

/-- The finger is an immersion. -/
theorem injective_fderiv_cornerFinger (t s : ℝ) :
    Function.Injective (fderiv ℝ cornerFinger (t, s)) := by
  have hd : DifferentiableAt ℝ cornerFinger (t, s) :=
    contDiff_cornerFinger.differentiable (by simp) _
  have h0 : fderiv ℝ cornerFinger (t, s) (1, 0) 0 = 1 / 20 :=
    (hasDerivAt_fst_coord hd 0).unique (hasDerivAt_cornerFinger_zero t s)
  refine injective_fderiv_of_coord 0 1 (by rw [h0]; norm_num) ?_ ?_
  · rw [fderiv_cornerFinger_snd]
    rfl
  · rw [fderiv_cornerFinger_snd]
    have := (cornerFingerScale_mem (cornerDip t)).1
    show (1 / 80 + 79 / 80 * step (-(2 / 5)) (-(1 / 5)) (cornerDip t)) / 4 ≠ 0
    positivity

/-- The sag is an immersion. -/
theorem injective_fderiv_cornerSag (t s : ℝ) :
    Function.Injective (fderiv ℝ cornerSag (t, s)) := by
  have hd : DifferentiableAt ℝ cornerSag (t, s) :=
    contDiff_cornerSag.differentiable (by simp) _
  have h0 : fderiv ℝ cornerSag (t, s) (1, 0) 1 = 1 / 20 :=
    (hasDerivAt_fst_coord hd 1).unique (hasDerivAt_cornerSag_one t s)
  refine injective_fderiv_of_coord 1 0 (by rw [h0]; norm_num) ?_ ?_
  · rw [fderiv_cornerSag_snd]
    rfl
  · rw [fderiv_cornerSag_snd]
    have := (cornerSagScale_mem (cornerDip t)).1
    show -((1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) (cornerDip t)) / 4) ≠ 0
    have h : 0 < (1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) (cornerDip t)) / 4 := by positivity
    linarith

/-! ### The boxes of the two dips -/

/-- The finger lies in the standard ball. -/
theorem cornerFinger_mem_standardBall {q : ℝ × ℝ}
    (hq : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) : cornerFinger q ∈ standardBall :=
  cornerFingerChart_image_subset ⟨_, (isStripOn_cornerStrip fun j => j.elim0).mem q.1 hq.1 q.2
    (abs_le.2 hq.2), rfl⟩

/-- The sag lies in the standard ball. -/
theorem cornerSag_mem_standardBall {q : ℝ × ℝ}
    (hq : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) : cornerSag q ∈ standardBall :=
  cornerSagChart_image_subset ⟨_, (isStripOn_cornerStrip fun j => j.elim0).mem q.1 hq.1 q.2
    (abs_le.2 hq.2), rfl⟩

/-- The heights of the finger. -/
theorem cornerFinger_two_mem (q : ℝ × ℝ) :
    -(1 / 20) ≤ cornerFinger q 2 ∧ cornerFinger q 2 ≤ 0 := by
  rw [cornerFinger_apply_two]
  constructor <;> linarith [cornerDip_nonpos q.1, neg_le_cornerDip q.1]

/-- The heights of the sag. -/
theorem cornerSag_two_mem (q : ℝ × ℝ) : -(1 / 48) ≤ cornerSag q 2 ∧ cornerSag q 2 ≤ 0 := by
  rw [cornerSag_apply_two]
  constructor <;> linarith [cornerDip_nonpos q.1, neg_le_cornerDip q.1]

/-- Across its arm the finger stays between the corner and the arm. -/
theorem cornerFinger_one_mem {q : ℝ × ℝ} (hq : |q.2| ≤ 1) :
    -(14 / 5) - 1 / 320 ≤ cornerFinger q 1 ∧ cornerFinger q 1 ≤ 1 / 4 := by
  have hs := abs_le.1 hq
  rw [cornerFinger_apply_one]
  rcases le_total (cornerDip q.1) (-(3 / 2)) with hz | hz
  · have h0 := step_nonneg (-2) (-(3 / 2)) (cornerDip q.1)
    have h1 := step_le_one (-2) (-(3 / 2)) (cornerDip q.1)
    rw [step_of_le (a := -(2 / 5)) (by norm_num) (by linarith)]
    constructor <;> nlinarith [hs.1, hs.2]
  · have h1 := cornerFingerScale_mem (cornerDip q.1)
    rw [step_of_ge (a := -2) (by norm_num) hz]
    constructor <;> nlinarith [hs.1, hs.2, h1.1, h1.2]

/-- The finger moves south only at the heights `z ≤ -3/100`. -/
theorem cornerFinger_two_le_of_one_lt {q : ℝ × ℝ} (hq : |q.2| ≤ 1)
    (h : cornerFinger q 1 < -(1 / 4)) : cornerFinger q 2 ≤ -(3 / 100) := by
  have hs := abs_le.1 hq
  rw [cornerFinger_apply_two]
  by_contra hcon
  have hz : -(3 / 2) ≤ cornerDip q.1 := by linarith
  have h1 := cornerFingerScale_mem (cornerDip q.1)
  rw [cornerFinger_apply_one, step_of_ge (a := -2) (by norm_num) hz] at h
  nlinarith [hs.1, hs.2, h1.1, h1.2]

/-- Across its arm the sag stays between the corner and the arm. -/
theorem cornerSag_zero_mem {q : ℝ × ℝ} (hq : |q.2| ≤ 1) :
    -(14 / 5) - 1 / 320 ≤ cornerSag q 0 ∧ cornerSag q 0 ≤ 1 / 4 := by
  have hs := abs_le.1 hq
  rw [cornerSag_apply_zero]
  rcases le_total (cornerDip q.1) (-1) with hz | hz
  · have h0 := step_nonneg (-2) (-1) (cornerDip q.1)
    have h1 := step_le_one (-2) (-1) (cornerDip q.1)
    rw [step_of_le (a := -1) (by norm_num) hz]
    constructor <;> nlinarith [hs.1, hs.2]
  · have h1 := cornerSagScale_mem (cornerDip q.1)
    rw [step_of_ge (a := -2) (by norm_num) hz]
    constructor <;> nlinarith [hs.1, hs.2, h1.1, h1.2]

/-- **The sag passes above the finger.**  If a point of the finger and a point of the sag have
the same plan, the point of the sag is higher by at least `11/1200`. -/
theorem cornerFinger_add_le_cornerSag {q q' : ℝ × ℝ} (hq : |q.2| ≤ 1) (hq' : |q'.1| ≤ 3)
    (h1 : cornerFinger q 1 = cornerSag q' 1) :
    cornerFinger q 2 + 11 / 1200 ≤ cornerSag q' 2 := by
  have ht := abs_le.1 hq'
  have hlt : cornerFinger q 1 < -(1 / 4) := by
    rw [h1, cornerSag_apply_one]
    linarith [ht.2]
  have := cornerFinger_two_le_of_one_lt hq hlt
  have := (cornerSag_two_mem q').1
  linarith

end Skein.KCF
