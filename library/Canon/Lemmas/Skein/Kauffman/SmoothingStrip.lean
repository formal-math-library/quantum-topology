/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.StandardCrossingBasic
import Canon.Lemmas.Skein.GridAnalysis

/-!
# The oriented strips of the smoothings of a crossing

Each of the two bands of a standard smoothing of a crossing (`Skein.KauffmanSphere.zeroSmoothing`,
`Skein.KauffmanSphere.inftySmoothing`) turns a rounded corner between two perpendicular half-axes.
This file parametrises such a band by an explicit smooth strip
`Skein.KauffmanSphere.smoothingStrip v v'`, which enters the box along the direction `v`, leaves
it along the direction `v'` and is a flat strip along these directions near its two ends.

## Main definitions

* `Skein.KauffmanSphere.axis`: the four directions of the axes of the plane.
* `Skein.KauffmanSphere.flatEnd`: the flat strip of half-width `1/4` along a direction.
* `Skein.KauffmanSphere.smoothingStrip`: the strip turning the corner from `v` to `v'`.
* `Skein.KauffmanSphere.smoothingRegion`, `Skein.KauffmanSphere.smoothingCore`: the band around
  the rounded corner joining two half-axes, and its core.

## Main results

* `Skein.KauffmanSphere.smoothingStrip_of_le`, `Skein.KauffmanSphere.smoothingStrip_of_ge`: the
  two ends of the strip are flat.
* `Skein.KauffmanSphere.injective_fderiv_smoothingStrip`,
  `Skein.KauffmanSphere.smoothingStrip_inj`: the strip is an injective immersion.
* `Skein.KauffmanSphere.image_smoothingStrip`, `Skein.KauffmanSphere.image_smoothingStrip_core`:
  the strip sweeps out the part in the box of the band around the corner, and its core the part
  in the box of the corner.
* `Skein.KauffmanSphere.zeroSmoothing_eq_union`, `Skein.KauffmanSphere.inftySmoothing_eq_union`,
  `Skein.KauffmanSphere.zeroArcs_eq_union`, `Skein.KauffmanSphere.inftyArcs_eq_union`: the
  standard smoothings and their cores are unions of two such bands and corners.
* `Skein.KauffmanSphere.exists_speedChange`: a change of the lengthwise parameter with prescribed
  speeds at the two ends.
-/

open scoped Manifold ContDiff Topology

open Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- The four directions of the axes of the plane, counterclockwise: `e₁, e₂, -e₁, -e₂`. -/
def axis (d : Fin 4) : ℝ × ℝ := ![(1, 0), (0, 1), (-1, 0), (0, -1)] d

/-- The flat strip of half-width `1/4` along the direction `v` in the plane `z = 0`:
`flatEnd v r t = r v + (t / 4) J v` with `J` the quarter turn `(a, b) ↦ (-b, a)`.  For
`v = axis d` and `1 ≤ r` these are the ends of the two bands of the standard pictures. -/
def flatEnd (v : ℝ × ℝ) (r t : ℝ) : E3 :=
  !₂[r * v.1 - t / 4 * v.2, r * v.2 + t / 4 * v.1, 0]

/-- A smooth monotone function equal to `-1` for `T ≤ -1` and to `1` for `1 ≤ T`. -/
def turnStep (T : ℝ) : ℝ := 2 * Real.smoothTransition ((T + 1) / 2) - 1

/-- The band of a smoothing which enters the box along the direction `v` and leaves it along
the perpendicular direction `v'`, parametrised lengthwise by `T` and across by `t`, positively
oriented in the plane: it is `flatEnd v (1/4 - T) (-t)` for `T ≤ -3/2` and
`flatEnd v' (T + 1/4) t` for `3/2 ≤ T`. -/
def smoothingStrip (v v' : ℝ × ℝ) (p : ℝ × ℝ) : E3 :=
  let κ := v.1 * v'.2 - v.2 * v'.1
  let u := p.1 + turnStep p.1 * (1 / 4 + κ * p.2 / 4)
  let w := -(κ * p.2) / 2
  !₂[(smoothAbs u + w - u) / 2 * v.1 + (smoothAbs u + w + u) / 2 * v'.1,
    (smoothAbs u + w - u) / 2 * v.2 + (smoothAbs u + w + u) / 2 * v'.2, 0]

/-- The band of half-width `1/4` around the rounded corner joining the half-axes of directions
`v` and `v'`. -/
def smoothingRegion (v v' : ℝ × ℝ) : Set E3 :=
  {p | p 2 = 0 ∧ |p 0 * v.1 + p 1 * v.2 + (p 0 * v'.1 + p 1 * v'.2) -
    smoothAbs (p 0 * v'.1 + p 1 * v'.2 - (p 0 * v.1 + p 1 * v.2))| ≤ 1 / 2}

/-- The rounded corner joining the half-axes of directions `v` and `v'`: the core of
`smoothingRegion v v'`. -/
def smoothingCore (v v' : ℝ × ℝ) : Set E3 :=
  {p | p 2 = 0 ∧ p 0 * v.1 + p 1 * v.2 + (p 0 * v'.1 + p 1 * v'.2) =
    smoothAbs (p 0 * v'.1 + p 1 * v'.2 - (p 0 * v.1 + p 1 * v.2))}

/-! ### The turning function -/

/-- The turning function is smooth. -/
private theorem contDiff_turnStep : ContDiff ℝ ∞ turnStep := by
  unfold turnStep
  exact (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const

/-- The turning function is `-1` on the left. -/
private theorem turnStep_of_le {T : ℝ} (h : T ≤ -1) : turnStep T = -1 := by
  rw [turnStep, Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

/-- The turning function is `1` on the right. -/
private theorem turnStep_of_ge {T : ℝ} (h : 1 ≤ T) : turnStep T = 1 := by
  rw [turnStep, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The turning function is at least `-1`. -/
private theorem neg_one_le_turnStep (T : ℝ) : -1 ≤ turnStep T := by
  have := Real.smoothTransition.nonneg ((T + 1) / 2)
  rw [turnStep]
  linarith

/-- The turning function is at most `1`. -/
private theorem turnStep_le_one (T : ℝ) : turnStep T ≤ 1 := by
  have := Real.smoothTransition.le_one ((T + 1) / 2)
  rw [turnStep]
  linarith

/-- The turning function is monotone. -/
private theorem monotone_turnStep : Monotone turnStep := fun a b h => by
  have := Real.smoothTransition.monotone (show (a + 1) / 2 ≤ (b + 1) / 2 by linarith)
  simp only [turnStep]
  linarith

/-- `T ↦ T + turnStep T * c` is strictly increasing for `0 ≤ c`. -/
private theorem strictMono_add_turnStep {c : ℝ} (hc : 0 ≤ c) :
    StrictMono fun T => T + turnStep T * c := fun a b h => by
  have := mul_le_mul_of_nonneg_right (monotone_turnStep h.le) hc
  show a + turnStep a * c < b + turnStep b * c
  linarith

/-! ### Perpendicular axis directions -/

/-- A pair of perpendicular axis directions `v`, `v'` with `det (v, v') = κ`. -/
private structure IsCorner (v v' : ℝ × ℝ) (κ : ℝ) : Prop where
  sign : κ = 1 ∨ κ = -1
  det : v.1 * v'.2 - v.2 * v'.1 = κ
  fst : v'.1 = -κ * v.2
  snd : v'.2 = κ * v.1
  norm : v.1 * v.1 + v.2 * v.2 = 1
  coord : ∀ a a' : ℝ, (|a * v.1 + a' * v'.1| = |a| ∧ |a * v.2 + a' * v'.2| = |a'|) ∨
    (|a * v.1 + a' * v'.1| = |a'| ∧ |a * v.2 + a' * v'.2| = |a|)
  dot : ∀ x y : ℝ, |x * v.1 + y * v.2| ≤ max |x| |y| ∧ |x * v'.1 + y * v'.2| ≤ max |x| |y|

/-- Consecutive axis directions form a corner. -/
private theorem isCorner_axis {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) :
    ∃ κ : ℝ, IsCorner (axis d) (axis d') κ := by
  rcases h with rfl | rfl
  · refine ⟨1, ?_⟩
    fin_cases d <;> constructor <;> simp [axis, abs_neg]
  · refine ⟨-1, ?_⟩
    fin_cases d <;> constructor <;> simp [axis, abs_neg]

/-- The determinant of a corner has square `1`. -/
private theorem IsCorner.mul_self {v v' : ℝ × ℝ} {κ : ℝ} (hc : IsCorner v v' κ) : κ * κ = 1 := by
  rcases hc.sign with h | h <;> rw [h] <;> norm_num

/-- Multiplication by the determinant of a corner preserves the absolute value. -/
private theorem IsCorner.abs_mul {v v' : ℝ × ℝ} {κ : ℝ} (hc : IsCorner v v' κ) (t : ℝ) :
    |κ * t| = |t| := by
  rcases hc.sign with h | h <;> rw [h] <;> simp

/-- The coordinate along `v` of a combination of `v` and `v'`. -/
private theorem IsCorner.dot_left {v v' : ℝ × ℝ} {κ : ℝ} (hc : IsCorner v v' κ) (a b : ℝ) :
    (a * v.1 + b * v'.1) * v.1 + (a * v.2 + b * v'.2) * v.2 = a := by
  rw [hc.fst, hc.snd]
  linear_combination a * hc.norm

/-- The coordinate along `v'` of a combination of `v` and `v'`. -/
private theorem IsCorner.dot_right {v v' : ℝ × ℝ} {κ : ℝ} (hc : IsCorner v v' κ) (a b : ℝ) :
    (a * v.1 + b * v'.1) * v'.1 + (a * v.2 + b * v'.2) * v'.2 = b := by
  rw [hc.fst, hc.snd]
  linear_combination (b * κ * κ) * hc.norm + b * hc.mul_self

/-- A point of the plane `z = 0` is the combination of `v` and `v'` with its two coordinates. -/
private theorem IsCorner.eq_combination {v v' : ℝ × ℝ} {κ : ℝ} (hc : IsCorner v v' κ) {q : E3}
    (hq : q 2 = 0) :
    q = !₂[(q 0 * v.1 + q 1 * v.2) * v.1 + (q 0 * v'.1 + q 1 * v'.2) * v'.1,
      (q 0 * v.1 + q 1 * v.2) * v.2 + (q 0 * v'.1 + q 1 * v'.2) * v'.2, 0] := by
  refine ext3 ?_ ?_ ?_
  · show q 0 = (q 0 * v.1 + q 1 * v.2) * v.1 + (q 0 * v'.1 + q 1 * v'.2) * v'.1
    rw [hc.fst, hc.snd]
    linear_combination (-(q 0)) * hc.norm + (q 1 * v.1 * v.2 - q 0 * v.2 * v.2) * hc.mul_self
  · show q 1 = (q 0 * v.1 + q 1 * v.2) * v.2 + (q 0 * v'.1 + q 1 * v'.2) * v'.2
    rw [hc.fst, hc.snd]
    linear_combination (-(q 1)) * hc.norm - (q 1 * v.1 * v.1) * hc.mul_self
      + (q 0 * v.1 * v.2) * hc.mul_self
  · exact hq

/-! ### The two coordinates of the strip -/

/-- The difference of the two coordinates of the strip. -/
private def stripU (κ T t : ℝ) : ℝ := T + turnStep T * (1 / 4 + κ * t / 4)

/-- The coordinate of the strip along `v`. -/
private def stripA (κ T t : ℝ) : ℝ :=
  (smoothAbs (stripU κ T t) + -(κ * t) / 2 - stripU κ T t) / 2

/-- The coordinate of the strip along `v'`. -/
private def stripB (κ T t : ℝ) : ℝ :=
  (smoothAbs (stripU κ T t) + -(κ * t) / 2 + stripU κ T t) / 2

/-- The strip in terms of its two coordinates. -/
private theorem smoothingStrip_eq {v v' : ℝ × ℝ} {κ : ℝ} (hκ : v.1 * v'.2 - v.2 * v'.1 = κ)
    (T t : ℝ) :
    smoothingStrip v v' (T, t) = !₂[stripA κ T t * v.1 + stripB κ T t * v'.1,
      stripA κ T t * v.2 + stripB κ T t * v'.2, 0] := by
  subst hκ
  rfl

/-- The difference of the two coordinates. -/
private theorem stripB_sub_stripA (κ T t : ℝ) : stripB κ T t - stripA κ T t = stripU κ T t := by
  rw [stripA, stripB]
  ring

/-- The sum of the two coordinates. -/
private theorem stripA_add_stripB (κ T t : ℝ) :
    stripA κ T t + stripB κ T t = smoothAbs (stripU κ T t) + -(κ * t) / 2 := by
  rw [stripA, stripB]
  ring

/-- The coordinates of the strip on its two ends and between them. -/
private theorem strip_cases {κ t : ℝ} (h : |κ * t| ≤ 1) (T : ℝ) :
    (T ≤ -(3 / 2) ∧ stripA κ T t = 1 / 4 - T ∧ stripB κ T t = -(κ * t) / 4) ∨
    (-(3 / 2) < T ∧ T < 3 / 2 ∧ |stripA κ T t| < 5 / 2 ∧ |stripB κ T t| < 5 / 2) ∨
    (3 / 2 ≤ T ∧ stripA κ T t = -(κ * t) / 4 ∧ stripB κ T t = T + 1 / 4) := by
  have h' := abs_le.1 h
  rcases le_or_gt T (-(3 / 2)) with hT | hT
  · left
    have hts := turnStep_of_le (show T ≤ -1 by linarith)
    have hu : stripU κ T t = T - (1 / 4 + κ * t / 4) := by
      rw [stripU, hts]
      ring
    have hu' : stripU κ T t ≤ -(3 / 2) := by
      rw [hu]
      linarith [h'.1]
    have hs : smoothAbs (stripU κ T t) = -stripU κ T t := by
      rw [smoothAbs_eq_abs_of_le (by rw [abs_of_nonpos (by linarith)]; linarith),
        abs_of_nonpos (by linarith)]
    refine ⟨hT, ?_, ?_⟩
    · rw [stripA, hs, hu]
      ring
    · rw [stripB, hs]
      ring
  rcases le_or_gt (3 / 2) T with hT' | hT'
  · right; right
    have hts := turnStep_of_ge (show 1 ≤ T by linarith)
    have hu : stripU κ T t = T + (1 / 4 + κ * t / 4) := by
      rw [stripU, hts]
      ring
    have hu' : 3 / 2 ≤ stripU κ T t := by
      rw [hu]
      linarith [h'.1]
    have hs : smoothAbs (stripU κ T t) = stripU κ T t := by
      rw [smoothAbs_eq_abs_of_le (by rw [abs_of_nonneg (by linarith)]; linarith),
        abs_of_nonneg (by linarith)]
    refine ⟨hT', ?_, ?_⟩
    · rw [stripA, hs]
      ring
    · rw [stripB, hs, hu]
      ring
  · right; left
    have h1 := neg_one_le_turnStep T
    have h2 := turnStep_le_one T
    have hc0 : 0 ≤ 1 / 4 + κ * t / 4 := by linarith [h'.1]
    have hc1 : 1 / 4 + κ * t / 4 ≤ 1 / 2 := by linarith [h'.2]
    have hp1 : turnStep T * (1 / 4 + κ * t / 4) ≤ 1 / 2 := by nlinarith
    have hp2 : -(1 / 2) ≤ turnStep T * (1 / 4 + κ * t / 4) := by nlinarith
    have hu1 : stripU κ T t ≤ 2 := by
      rw [stripU]
      linarith
    have hu2 : -2 ≤ stripU κ T t := by
      rw [stripU]
      linarith
    have hs0 := abs_le_smoothAbs (stripU κ T t)
    have hs1 := smoothAbs_mul_self (stripU κ T t)
    have hs2 := Real.smoothTransition.le_one (2 - stripU κ T t * stripU κ T t)
    have hs3 : smoothAbs (stripU κ T t) < 5 / 2 := by
      nlinarith [smoothAbs_pos (stripU κ T t)]
    have hs4 := (abs_le.1 hs0)
    refine ⟨hT, hT', ?_, ?_⟩
    · rw [stripA, abs_lt]
      constructor <;> linarith [hs4.1, hs4.2]
    · rw [stripB, abs_lt]
      constructor <;> linarith [hs4.1, hs4.2]

/-- The coordinates of a point of the strip. -/
private theorem IsCorner.strip_coord {v v' : ℝ × ℝ} {κ : ℝ} (hc : IsCorner v v' κ) (T t : ℝ) :
    smoothingStrip v v' (T, t) 0 * v.1 + smoothingStrip v v' (T, t) 1 * v.2 = stripA κ T t ∧
      smoothingStrip v v' (T, t) 0 * v'.1 + smoothingStrip v v' (T, t) 1 * v'.2 =
        stripB κ T t := by
  rw [smoothingStrip_eq hc.det]
  exact ⟨hc.dot_left _ _, hc.dot_right _ _⟩

/-! ### The strips -/

/-- (S1) the strip is smooth. -/
theorem contDiff_smoothingStrip (v v' : ℝ × ℝ) : ContDiff ℝ ∞ (smoothingStrip v v') := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      p.1 + turnStep p.1 * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * p.2 / 4) :=
    contDiff_fst.add ((contDiff_turnStep.comp contDiff_fst).mul
      (contDiff_const.add ((contDiff_const.mul contDiff_snd).div_const 4)))
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      smoothAbs (p.1 + turnStep p.1 * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * p.2 / 4)) :=
    contDiff_smoothAbs.comp hu
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => -((v.1 * v'.2 - v.2 * v'.1) * p.2) / 2 :=
    (contDiff_const.mul contDiff_snd).neg.div_const 2
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact ((((hs.add hw).sub hu).div_const 2).mul contDiff_const).add
      ((((hs.add hw).add hu).div_const 2).mul contDiff_const)
  · exact ((((hs.add hw).sub hu).div_const 2).mul contDiff_const).add
      ((((hs.add hw).add hu).div_const 2).mul contDiff_const)
  · exact contDiff_const

/-- The strip lies in the plane `z = 0`. -/
theorem smoothingStrip_apply_two (v v' : ℝ × ℝ) (p : ℝ × ℝ) : smoothingStrip v v' p 2 = 0 :=
  rfl

/-- (S2) the entry end is the flat strip along `v`, run through inwards. -/
theorem smoothingStrip_of_le {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {T t : ℝ}
    (hT : T ≤ -(3 / 2)) (ht : |t| ≤ 1) :
    smoothingStrip (axis d) (axis d') (T, t) = flatEnd (axis d) (1 / 4 - T) (-t) := by
  obtain ⟨κ, hc⟩ := isCorner_axis h
  rcases strip_cases (by rwa [hc.abs_mul]) T with ⟨-, hA, hB⟩ | ⟨hT', -, -, -⟩ | ⟨hT', -, -⟩
  · rw [smoothingStrip_eq hc.det, hA, hB, flatEnd, hc.fst, hc.snd]
    refine ext3 ?_ ?_ rfl
    · show (1 / 4 - T) * (axis d).1 + -(κ * t) / 4 * (-κ * (axis d).2) =
        (1 / 4 - T) * (axis d).1 - -t / 4 * (axis d).2
      linear_combination (t / 4 * (axis d).2) * hc.mul_self
    · show (1 / 4 - T) * (axis d).2 + -(κ * t) / 4 * (κ * (axis d).1) =
        (1 / 4 - T) * (axis d).2 + -t / 4 * (axis d).1
      linear_combination (-(t / 4) * (axis d).1) * hc.mul_self
  · linarith
  · linarith

/-- (S3) the exit end is the flat strip along `v'`, run through outwards. -/
theorem smoothingStrip_of_ge {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {T t : ℝ}
    (hT : 3 / 2 ≤ T) (ht : |t| ≤ 1) :
    smoothingStrip (axis d) (axis d') (T, t) = flatEnd (axis d') (T + 1 / 4) t := by
  obtain ⟨κ, hc⟩ := isCorner_axis h
  rcases strip_cases (by rwa [hc.abs_mul]) T with ⟨hT', -, -⟩ | ⟨-, hT', -, -⟩ | ⟨-, hA, hB⟩
  · linarith
  · linarith
  · rw [smoothingStrip_eq hc.det, hA, hB, flatEnd, hc.fst, hc.snd]
    refine ext3 ?_ ?_ rfl
    · show -(κ * t) / 4 * (axis d).1 + (T + 1 / 4) * (-κ * (axis d).2) =
        (T + 1 / 4) * (-κ * (axis d).2) - t / 4 * (κ * (axis d).1)
      ring
    · show -(κ * t) / 4 * (axis d).2 + (T + 1 / 4) * (κ * (axis d).1) =
        (T + 1 / 4) * (κ * (axis d).1) + t / 4 * (-κ * (axis d).2)
      ring

/-- The defining function of the band around the rounded corner, at a point of the strip. -/
private theorem IsCorner.strip_level {v v' : ℝ × ℝ} {κ : ℝ} (hc : IsCorner v v' κ) (T t : ℝ) :
    smoothingStrip v v' (T, t) 0 * v.1 + smoothingStrip v v' (T, t) 1 * v.2 +
      (smoothingStrip v v' (T, t) 0 * v'.1 + smoothingStrip v v' (T, t) 1 * v'.2) -
      smoothAbs (smoothingStrip v v' (T, t) 0 * v'.1 + smoothingStrip v v' (T, t) 1 * v'.2 -
        (smoothingStrip v v' (T, t) 0 * v.1 + smoothingStrip v v' (T, t) 1 * v.2)) =
      -(κ * t) / 2 := by
  obtain ⟨h1, h2⟩ := hc.strip_coord T t
  rw [h1, h2, stripB_sub_stripA, stripA_add_stripB]
  ring

/-- The lengthwise coordinate of the strip is a smooth function of the two parameters. -/
private theorem contDiff_stripU (κ : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => stripU κ p.1 p.2 := by
  unfold stripU
  exact contDiff_fst.add ((contDiff_turnStep.comp contDiff_fst).mul
    (contDiff_const.add ((contDiff_const.mul contDiff_snd).div_const 4)))

/-- The derivative of the lengthwise coordinate of the strip in the lengthwise direction. -/
private theorem fderiv_stripU_apply (κ T t x : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => stripU κ p.1 p.2) (T, t) (x, 0) =
      x * (1 + deriv turnStep T * (1 / 4 + κ * t / 4)) := by
  have hf : DifferentiableAt ℝ (fun p : ℝ × ℝ => stripU κ p.1 p.2) (T, t) :=
    ((contDiff_stripU κ).differentiable (by simp)).differentiableAt
  have hγ : HasDerivAt (fun s : ℝ => ((s, t) : ℝ × ℝ)) (1, 0) T :=
    (hasDerivAt_id T).prodMk (hasDerivAt_const T t)
  have h1 : HasDerivAt (fun s : ℝ => stripU κ s t)
      (fderiv ℝ (fun p : ℝ × ℝ => stripU κ p.1 p.2) (T, t) (1, 0)) T :=
    HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × ℝ => stripU κ p.1 p.2) T hf.hasFDerivAt hγ
  have hturn : HasDerivAt turnStep (deriv turnStep T) T :=
    ((contDiff_turnStep.differentiable (by simp)).differentiableAt).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => stripU κ s t)
      (1 + deriv turnStep T * (1 / 4 + κ * t / 4)) T := by
    unfold stripU
    exact (hasDerivAt_id T).add (hturn.mul_const _)
  have hx : ((x, 0) : ℝ × ℝ) = x • ((1, 0) : ℝ × ℝ) := by simp
  rw [hx, map_smul, h1.unique h2, smul_eq_mul]

/-- The strip of a corner is an immersion on the closed strip `|t| ≤ 1`. -/
private theorem IsCorner.injective_fderiv {v v' : ℝ × ℝ} {κ : ℝ} (hc : IsCorner v v' κ)
    {T t : ℝ} (ht : |t| ≤ 1) : Function.Injective (fderiv ℝ (smoothingStrip v v') (T, t)) := by
  -- a smooth map which recovers the parameters, up to the lengthwise change of coordinate
  let G : E3 → ℝ × ℝ := fun q =>
    (q 0 * v'.1 + q 1 * v'.2 - (q 0 * v.1 + q 1 * v.2),
      -2 * κ * (q 0 * v.1 + q 1 * v.2 + (q 0 * v'.1 + q 1 * v'.2) -
        smoothAbs (q 0 * v'.1 + q 1 * v'.2 - (q 0 * v.1 + q 1 * v.2))))
  have hx : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : E3 => q k := fun k => contDiff_piLp_apply 2
  have hA : ContDiff ℝ ∞ fun q : E3 => q 0 * v.1 + q 1 * v.2 :=
    ((hx 0).mul contDiff_const).add ((hx 1).mul contDiff_const)
  have hB : ContDiff ℝ ∞ fun q : E3 => q 0 * v'.1 + q 1 * v'.2 :=
    ((hx 0).mul contDiff_const).add ((hx 1).mul contDiff_const)
  have hG : ContDiff ℝ ∞ G :=
    (hB.sub hA).prodMk
      (contDiff_const.mul ((hA.add hB).sub (contDiff_smoothAbs.comp (hB.sub hA))))
  have hcomp : G ∘ smoothingStrip v v' = fun p : ℝ × ℝ => (stripU κ p.1 p.2, p.2) := by
    funext ⟨T, t⟩
    obtain ⟨h1, h2⟩ := hc.strip_coord T t
    have h3 := hc.strip_level T t
    refine Prod.ext ?_ ?_
    · show smoothingStrip v v' (T, t) 0 * v'.1 + smoothingStrip v v' (T, t) 1 * v'.2 -
        (smoothingStrip v v' (T, t) 0 * v.1 + smoothingStrip v v' (T, t) 1 * v.2) = stripU κ T t
      rw [h1, h2, stripB_sub_stripA]
    · show -2 * κ * (smoothingStrip v v' (T, t) 0 * v.1 + smoothingStrip v v' (T, t) 1 * v.2 +
        (smoothingStrip v v' (T, t) 0 * v'.1 + smoothingStrip v v' (T, t) 1 * v'.2) -
        smoothAbs (smoothingStrip v v' (T, t) 0 * v'.1 + smoothingStrip v v' (T, t) 1 * v'.2 -
          (smoothingStrip v v' (T, t) 0 * v.1 + smoothingStrip v v' (T, t) 1 * v.2))) = t
      rw [h3]
      linear_combination t * hc.mul_self
  have hS : DifferentiableAt ℝ (smoothingStrip v v') (T, t) :=
    ((contDiff_smoothingStrip v v').differentiable (by simp)).differentiableAt
  have hGd : DifferentiableAt ℝ G (smoothingStrip v v' (T, t)) :=
    (hG.differentiable (by simp)).differentiableAt
  have hchain := fderiv_comp (T, t) hGd hS
  rw [hcomp] at hchain
  have hf : DifferentiableAt ℝ (fun p : ℝ × ℝ => stripU κ p.1 p.2) (T, t) :=
    ((contDiff_stripU κ).differentiable (by simp)).differentiableAt
  have hH : HasFDerivAt (fun p : ℝ × ℝ => (stripU κ p.1 p.2, p.2))
      ((fderiv ℝ (fun p : ℝ × ℝ => stripU κ p.1 p.2) (T, t)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (T, t) :=
    hf.hasFDerivAt.prodMk hasFDerivAt_snd
  rw [hH.fderiv] at hchain
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h0 : ((fderiv ℝ (fun p : ℝ × ℝ => stripU κ p.1 p.2) (T, t)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) z = 0 := by
    rw [hchain, ContinuousLinearMap.comp_apply, hz, map_zero]
  have hz2 : z.2 = 0 := congrArg Prod.snd h0
  have hz1 : fderiv ℝ (fun p : ℝ × ℝ => stripU κ p.1 p.2) (T, t) z = 0 := congrArg Prod.fst h0
  obtain ⟨x, y⟩ := z
  replace hz2 : y = 0 := hz2
  subst hz2
  rw [fderiv_stripU_apply] at hz1
  have hD : 0 ≤ deriv turnStep T := monotone_turnStep.deriv_nonneg
  have hc0 : 0 ≤ 1 / 4 + κ * t / 4 := by
    have := abs_le.1 (le_of_eq_of_le (hc.abs_mul t) ht)
    linarith [this.1]
  have hpos : 0 < 1 + deriv turnStep T * (1 / 4 + κ * t / 4) := by
    have := mul_nonneg hD hc0
    linarith
  rcases mul_eq_zero.1 hz1 with h | h
  · rw [h]
    rfl
  · linarith

/-- (S4) the strip is an immersion on the closed strip `|t| ≤ 1`. -/
theorem injective_fderiv_smoothingStrip {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {T t : ℝ}
    (ht : |t| ≤ 1) :
    Function.Injective (fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, t)) := by
  obtain ⟨κ, hc⟩ := isCorner_axis h
  exact hc.injective_fderiv ht

/-- (S5) the strip is injective on the closed strip `|t| ≤ 1`. -/
theorem smoothingStrip_inj {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {T t T' t' : ℝ}
    (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (he : smoothingStrip (axis d) (axis d') (T, t) = smoothingStrip (axis d) (axis d') (T', t')) :
    T = T' ∧ t = t' := by
  obtain ⟨κ, hc⟩ := isCorner_axis h
  have h1 := hc.strip_coord T t
  have h2 := hc.strip_coord T' t'
  rw [he] at h1
  have hA : stripA κ T t = stripA κ T' t' := h1.1.symm.trans h2.1
  have hB : stripB κ T t = stripB κ T' t' := h1.2.symm.trans h2.2
  have hU : stripU κ T t = stripU κ T' t' := by
    rw [← stripB_sub_stripA, ← stripB_sub_stripA, hA, hB]
  have hW : κ * t = κ * t' := by
    have h3 := stripA_add_stripB κ T t
    have h4 := stripA_add_stripB κ T' t'
    rw [hA, hB, hU] at h3
    linarith
  have htt : t = t' := by
    have h5 : κ * (κ * t) = κ * (κ * t') := by rw [hW]
    rw [← mul_assoc, ← mul_assoc, hc.mul_self, one_mul, one_mul] at h5
    exact h5
  refine ⟨?_, htt⟩
  subst htt
  have hc0 : 0 ≤ 1 / 4 + κ * t / 4 := by
    have := abs_le.1 (le_of_eq_of_le (hc.abs_mul t) ht)
    linarith [this.1]
  exact (strictMono_add_turnStep hc0).injective hU

/-- The two coordinates of the strip are at most `5/2` in absolute value between its ends, and
strictly smaller strictly between them. -/
private theorem strip_abs_le {κ t : ℝ} (h : |κ * t| ≤ 1) {T : ℝ} (hT : |T| ≤ 9 / 4) :
    (|stripA κ T t| ≤ 5 / 2 ∧ |stripB κ T t| ≤ 5 / 2) ∧
      (|T| < 9 / 4 → |stripA κ T t| < 5 / 2 ∧ |stripB κ T t| < 5 / 2) := by
  have h' := abs_le.1 h
  have hT' := abs_le.1 hT
  rcases strip_cases h T with ⟨hT1, hA, hB⟩ | ⟨-, -, hA, hB⟩ | ⟨hT1, hA, hB⟩
  · rw [hA, hB]
    refine ⟨⟨abs_le.2 ⟨by linarith, by linarith [hT'.1]⟩,
      abs_le.2 ⟨by linarith [h'.2], by linarith [h'.1]⟩⟩, fun hlt => ?_⟩
    have hlt' := abs_lt.1 hlt
    exact ⟨abs_lt.2 ⟨by linarith, by linarith [hlt'.1]⟩,
      abs_lt.2 ⟨by linarith [h'.2], by linarith [h'.1]⟩⟩
  · exact ⟨⟨hA.le, hB.le⟩, fun _ => ⟨hA, hB⟩⟩
  · rw [hA, hB]
    refine ⟨⟨abs_le.2 ⟨by linarith [h'.2], by linarith [h'.1]⟩,
      abs_le.2 ⟨by linarith, by linarith [hT'.2]⟩⟩, fun hlt => ?_⟩
    have hlt' := abs_lt.1 hlt
    exact ⟨abs_lt.2 ⟨by linarith [h'.2], by linarith [h'.1]⟩,
      abs_lt.2 ⟨by linarith, by linarith [hlt'.2]⟩⟩

/-- Between its two ends the strip lies in the box. -/
private theorem smoothingStrip_mem_crossBox {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3)
    {T t : ℝ} (hT : |T| ≤ 9 / 4) (ht : |t| ≤ 1) :
    smoothingStrip (axis d) (axis d') (T, t) ∈ crossBox := by
  obtain ⟨κ, hc⟩ := isCorner_axis h
  obtain ⟨hA, hB⟩ := (strip_abs_le (by rwa [hc.abs_mul]) hT).1
  rw [smoothingStrip_eq hc.det]
  intro k
  rcases hc.coord (stripA κ T t) (stripB κ T t) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · fin_cases k
    · exact le_of_eq_of_le h0 hA
    · exact le_of_eq_of_le h1 hB
    · show |(0 : ℝ)| ≤ 5 / 2
      norm_num
  · fin_cases k
    · exact le_of_eq_of_le h0 hB
    · exact le_of_eq_of_le h1 hA
    · show |(0 : ℝ)| ≤ 5 / 2
      norm_num

/-- The points of the band around the rounded corner which lie in the box are points of the
strip. -/
private theorem IsCorner.exists_smoothingStrip_eq {v v' : ℝ × ℝ} {κ : ℝ} (hc : IsCorner v v' κ)
    {p : E3} (hp : p ∈ smoothingRegion v v') (hbox : p ∈ crossBox) :
    ∃ T t : ℝ, |T| ≤ 9 / 4 ∧ |t| ≤ 1 ∧ smoothingStrip v v' (T, t) = p := by
  obtain ⟨hp2, hW⟩ := hp
  set A : ℝ := p 0 * v.1 + p 1 * v.2 with hA
  set B : ℝ := p 0 * v'.1 + p 1 * v'.2 with hB
  set W : ℝ := A + B - smoothAbs (B - A) with hWdef
  have hW' := abs_le.1 hW
  have hκt : κ * (-2 * κ * W) = -2 * W := by
    linear_combination (-2 * W) * hc.mul_self
  have ht : |(-2 * κ * W)| ≤ 1 := by
    rw [← hc.abs_mul, hκt, abs_le]
    constructor <;> linarith [hW'.1, hW'.2]
  have hc0 : 0 ≤ 1 / 4 + κ * (-2 * κ * W) / 4 := by
    rw [hκt]
    linarith [hW'.2]
  have hc1 : 1 / 4 + κ * (-2 * κ * W) / 4 ≤ 1 / 2 := by
    rw [hκt]
    linarith [hW'.1]
  -- solve for the lengthwise parameter
  have hcont : Continuous fun T : ℝ => stripU κ T (-2 * κ * W) := by
    unfold stripU
    exact continuous_id.add ((contDiff_turnStep.continuous).mul continuous_const)
  have hmem : B - A ∈ Set.Icc (stripU κ (B - A - 1) (-2 * κ * W))
      (stripU κ (B - A + 1) (-2 * κ * W)) := by
    constructor
    · have := turnStep_le_one (B - A - 1)
      rw [stripU]
      nlinarith
    · have := neg_one_le_turnStep (B - A + 1)
      rw [stripU]
      nlinarith
  obtain ⟨T, -, hT⟩ := intermediate_value_Icc (by linarith) hcont.continuousOn hmem
  replace hT : stripU κ T (-2 * κ * W) = B - A := hT
  have hTA : stripA κ T (-2 * κ * W) = A := by
    rw [stripA, hT, hκt, hWdef]
    ring
  have hTB : stripB κ T (-2 * κ * W) = B := by
    rw [stripB, hT, hκt, hWdef]
    ring
  refine ⟨T, -2 * κ * W, ?_, ht, ?_⟩
  · have hA5 : |A| ≤ 5 / 2 := (hc.dot (p 0) (p 1)).1.trans (max_le (hbox 0) (hbox 1))
    have hB5 : |B| ≤ 5 / 2 := (hc.dot (p 0) (p 1)).2.trans (max_le (hbox 0) (hbox 1))
    rcases strip_cases (by rwa [hc.abs_mul]) T with ⟨hT1, hA', -⟩ | ⟨hT1, hT2, -, -⟩ |
      ⟨hT1, -, hB'⟩
    · rw [hTA] at hA'
      rw [abs_le]
      constructor <;> linarith [(abs_le.1 hA5).2]
    · rw [abs_le]
      constructor <;> linarith
    · rw [hTB] at hB'
      rw [abs_le]
      constructor <;> linarith [(abs_le.1 hB5).2]
  · rw [smoothingStrip_eq hc.det, hTA, hTB]
    exact (hc.eq_combination hp2).symm

/-- (S6) the part of the strip between its two ends sweeps out the part in the box of the band
around the rounded corner. -/
theorem image_smoothingStrip {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) :
    smoothingStrip (axis d) (axis d') '' (Set.Icc (-(9 / 4)) (9 / 4) ×ˢ Set.Icc (-1) 1) =
      smoothingRegion (axis d) (axis d') ∩ crossBox := by
  obtain ⟨κ, hc⟩ := isCorner_axis h
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨T, t⟩, ⟨hT, ht⟩, rfl⟩
    have ht' : |t| ≤ 1 := abs_le.2 ht
    refine ⟨⟨rfl, ?_⟩, smoothingStrip_mem_crossBox h (abs_le.2 hT) ht'⟩
    rw [hc.strip_level, neg_div, abs_neg, abs_div, hc.abs_mul]
    rw [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith
  · rintro p ⟨hp, hbox⟩
    obtain ⟨T, t, hT, ht, rfl⟩ := hc.exists_smoothingStrip_eq hp hbox
    exact ⟨(T, t), ⟨abs_le.1 hT, abs_le.1 ht⟩, rfl⟩

/-- (S7) the core of the strip between its two ends is the part in the box of the rounded
corner. -/
theorem image_smoothingStrip_core {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) :
    (fun T : ℝ => smoothingStrip (axis d) (axis d') (T, 0)) '' Set.Icc (-(9 / 4)) (9 / 4) =
      smoothingCore (axis d) (axis d') ∩ crossBox := by
  obtain ⟨κ, hc⟩ := isCorner_axis h
  apply Set.Subset.antisymm
  · rintro _ ⟨T, hT, rfl⟩
    refine ⟨⟨rfl, ?_⟩, smoothingStrip_mem_crossBox h (abs_le.2 hT) (by simp)⟩
    have := hc.strip_level T 0
    simp only [mul_zero, neg_zero, zero_div] at this
    linarith
  · rintro p ⟨⟨hp2, hp⟩, hbox⟩
    have hreg : p ∈ smoothingRegion (axis d) (axis d') := by
      refine ⟨hp2, ?_⟩
      rw [hp, sub_self, abs_zero]
      norm_num
    obtain ⟨T, t, hT, ht, rfl⟩ := hc.exists_smoothingStrip_eq hreg hbox
    have hl := hc.strip_level T t
    rw [hp, sub_self] at hl
    have ht0 : t = 0 := by
      have h5 : κ * (κ * t) = 0 := by
        have : κ * t = 0 := by linarith
        rw [this, mul_zero]
      rwa [← mul_assoc, hc.mul_self, one_mul] at h5
    subst ht0
    exact ⟨T, abs_le.1 hT, rfl⟩

/-- (S8) strictly between its two ends the strip lies in the open box. -/
theorem abs_smoothingStrip_lt {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {T t : ℝ}
    (hT : |T| < 9 / 4) (ht : |t| ≤ 1) (k : Fin 3) :
    |smoothingStrip (axis d) (axis d') (T, t) k| < 5 / 2 := by
  obtain ⟨κ, hc⟩ := isCorner_axis h
  obtain ⟨hA, hB⟩ := (strip_abs_le (by rwa [hc.abs_mul]) hT.le).2 hT
  rw [smoothingStrip_eq hc.det]
  rcases hc.coord (stripA κ T t) (stripB κ T t) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · fin_cases k
    · exact lt_of_eq_of_lt h0 hA
    · exact lt_of_eq_of_lt h1 hB
    · show |(0 : ℝ)| < 5 / 2
      norm_num
  · fin_cases k
    · exact lt_of_eq_of_lt h0 hB
    · exact lt_of_eq_of_lt h1 hA
    · show |(0 : ℝ)| < 5 / 2
      norm_num

/-- The direction `axis (d + 2)` is opposite to `axis d`. -/
private theorem axis_add_two (d : Fin 4) :
    (axis (d + 2)).1 = -(axis d).1 ∧ (axis (d + 2)).2 = -(axis d).2 := by
  fin_cases d <;> simp [axis]

/-- (S9) the two bands of a smoothing are disjoint.  (The hypothesis on the directions is not
used: the band around a corner never meets the band around the opposite corner.) -/
theorem disjoint_smoothingRegion {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) :
    Disjoint (smoothingRegion (axis d) (axis d'))
      (smoothingRegion (axis (d + 2)) (axis (d' + 2))) := by
  have _ := h
  rw [Set.disjoint_left]
  rintro p ⟨-, h1⟩ ⟨-, h2⟩
  obtain ⟨e1, e2⟩ := axis_add_two d
  obtain ⟨e1', e2'⟩ := axis_add_two d'
  rw [e1, e2, e1', e2'] at h2
  have h3 : p 0 * -(axis d').1 + p 1 * -(axis d').2 -
      (p 0 * -(axis d).1 + p 1 * -(axis d).2) =
      -(p 0 * (axis d').1 + p 1 * (axis d').2 - (p 0 * (axis d).1 + p 1 * (axis d).2)) := by
    ring
  rw [h3, smoothAbs_neg] at h2
  have hA := one_le_smoothAbs
    (p 0 * (axis d').1 + p 1 * (axis d').2 - (p 0 * (axis d).1 + p 1 * (axis d).2))
  rw [abs_le] at h1 h2
  linarith [h1.1, h2.1]

/-- The band around the rounded corner does not depend on the order of the two directions. -/
theorem smoothingRegion_comm (v v' : ℝ × ℝ) : smoothingRegion v' v = smoothingRegion v v' := by
  ext p
  simp only [smoothingRegion, Set.mem_ofPred_eq]
  have e : p 0 * v.1 + p 1 * v.2 - (p 0 * v'.1 + p 1 * v'.2) =
      -(p 0 * v'.1 + p 1 * v'.2 - (p 0 * v.1 + p 1 * v.2)) := by ring
  rw [e, smoothAbs_neg, add_comm (p 0 * v'.1 + p 1 * v'.2)]

/-- The rounded corner does not depend on the order of the two directions. -/
theorem smoothingCore_comm (v v' : ℝ × ℝ) : smoothingCore v' v = smoothingCore v v' := by
  ext p
  simp only [smoothingCore, Set.mem_ofPred_eq]
  have e : p 0 * v.1 + p 1 * v.2 - (p 0 * v'.1 + p 1 * v'.2) =
      -(p 0 * v'.1 + p 1 * v'.2 - (p 0 * v.1 + p 1 * v.2)) := by ring
  rw [e, smoothAbs_neg, add_comm (p 0 * v'.1 + p 1 * v'.2)]

/-- A number whose absolute value is within `1/2` of a number `A ≥ 1` is, or its opposite is,
within `1/2` of `A`. -/
private theorem abs_abs_sub_le_iff {a A : ℝ} (hA : 1 ≤ A) :
    |(|a|) - A| ≤ 1 / 2 ↔ |a - A| ≤ 1 / 2 ∨ |-a - A| ≤ 1 / 2 := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]
    refine ⟨Or.inl, ?_⟩
    rintro (h1 | h1)
    · exact h1
    · rw [abs_le] at h1
      linarith [h1.1]
  · rw [abs_of_nonpos h]
    refine ⟨Or.inr, ?_⟩
    rintro (h1 | h1)
    · rw [abs_le] at h1
      linarith [h1.1]
    · exact h1

/-- A number whose absolute value is a number `A ≥ 1` is `A` or its opposite is `A`. -/
private theorem abs_eq_iff_of_one_le {a A : ℝ} (hA : 1 ≤ A) : |a| = A ↔ a = A ∨ -a = A := by
  rw [abs_eq (by linarith)]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)

/-- (S10) the standard pictures: the standard `0`-smoothing is the union of the bands around the
two rounded corners joining the half-axes of directions `e₁`, `-e₂` and `-e₁`, `e₂`. -/
theorem zeroSmoothing_eq_union :
    zeroSmoothing = smoothingRegion (axis 0) (axis 3) ∪ smoothingRegion (axis 2) (axis 1) := by
  ext p
  have hA := one_le_smoothAbs (p 0 + p 1)
  have e : smoothAbs (-p 1 - p 0) = smoothAbs (p 0 + p 1) := by
    rw [← smoothAbs_neg]
    congr 1
    ring
  have e' : smoothAbs (p 1 - -p 0) = smoothAbs (p 0 + p 1) := by
    congr 1
    ring
  simp only [zeroSmoothing, smoothingRegion, Set.mem_union, Set.mem_ofPred_eq, axis]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, add_zero,
    zero_add, mul_neg, e, e']
  rw [← and_or_left, abs_abs_sub_le_iff hA, or_comm]
  have e1 : -(p 1 - p 0) - smoothAbs (p 0 + p 1) = p 0 + -p 1 - smoothAbs (p 0 + p 1) := by ring
  have e2 : p 1 - p 0 - smoothAbs (p 0 + p 1) = -p 0 + p 1 - smoothAbs (p 0 + p 1) := by ring
  rw [e1, e2]

/-- (S10) the standard `∞`-smoothing is the union of the bands around the two rounded corners
joining the positive half-axes and the negative half-axes. -/
theorem inftySmoothing_eq_union :
    inftySmoothing = smoothingRegion (axis 0) (axis 1) ∪ smoothingRegion (axis 2) (axis 3) := by
  ext p
  have hA := one_le_smoothAbs (p 1 - p 0)
  have e : smoothAbs (-p 1 - -p 0) = smoothAbs (p 1 - p 0) := by
    rw [← smoothAbs_neg]
    congr 1
    ring
  simp only [inftySmoothing, smoothingRegion, Set.mem_union, Set.mem_ofPred_eq, axis]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, add_zero,
    zero_add, mul_neg, e]
  rw [← and_or_left, abs_abs_sub_le_iff hA]
  have e1 : -(p 0 + p 1) - smoothAbs (p 1 - p 0) = -p 0 + -p 1 - smoothAbs (p 1 - p 0) := by
    ring
  rw [e1]

/-- (S10) the cores of the standard `0`-smoothing are the two rounded corners. -/
theorem zeroArcs_eq_union :
    zeroArcs = smoothingCore (axis 0) (axis 3) ∪ smoothingCore (axis 2) (axis 1) := by
  ext p
  have hA := one_le_smoothAbs (p 0 + p 1)
  have e : smoothAbs (-p 1 - p 0) = smoothAbs (p 0 + p 1) := by
    rw [← smoothAbs_neg]
    congr 1
    ring
  have e' : smoothAbs (p 1 - -p 0) = smoothAbs (p 0 + p 1) := by
    congr 1
    ring
  simp only [zeroArcs, smoothingCore, Set.mem_union, Set.mem_ofPred_eq, axis]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, add_zero,
    zero_add, mul_neg, e, e']
  rw [← and_or_left, abs_eq_iff_of_one_le hA, or_comm]
  have e1 : -(p 1 - p 0) = p 0 + -p 1 := by ring
  have e2 : p 1 - p 0 = -p 0 + p 1 := by ring
  rw [e1, e2]

/-- (S10) the cores of the standard `∞`-smoothing are the two rounded corners. -/
theorem inftyArcs_eq_union :
    inftyArcs = smoothingCore (axis 0) (axis 1) ∪ smoothingCore (axis 2) (axis 3) := by
  ext p
  have hA := one_le_smoothAbs (p 1 - p 0)
  have e : smoothAbs (-p 1 - -p 0) = smoothAbs (p 1 - p 0) := by
    rw [← smoothAbs_neg]
    congr 1
    ring
  simp only [inftyArcs, smoothingCore, Set.mem_union, Set.mem_ofPred_eq, axis]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, add_zero,
    zero_add, mul_neg, e]
  rw [← and_or_left, abs_eq_iff_of_one_le hA]
  have e1 : -(p 0 + p 1) = -p 0 + -p 1 := by ring
  rw [e1]

/-- (S11) a flat end determines its direction and its transverse coordinate. -/
theorem flatEnd_inj {d d' : Fin 4} {r t t' : ℝ} (hr : 1 ≤ r) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : flatEnd (axis d) r t = flatEnd (axis d') r t') : d = d' ∧ t = t' := by
  have h0 : flatEnd (axis d) r t 0 = flatEnd (axis d') r t' 0 := by rw [h]
  have h1 : flatEnd (axis d) r t 1 = flatEnd (axis d') r t' 1 := by rw [h]
  rw [abs_le] at ht ht'
  fin_cases d <;> fin_cases d' <;> simp [flatEnd, axis] at h0 h1 ⊢ <;>
    linarith [ht.1, ht.2, ht'.1, ht'.2]

/-- A smooth function which is the sum of an affine function of positive slope and of a
nonnegative multiple of a smooth monotone function has positive derivative. -/
private theorem deriv_affine_add_pos {a m k : ℝ} (hm : 0 < m) (hk : 0 ≤ k) {M : ℝ → ℝ}
    (hM : ContDiff ℝ ∞ M) (hmono : Monotone M) (x : ℝ) :
    0 < deriv (fun x => (x - a) / m + k * M x) x := by
  have hd : HasDerivAt (fun x => (x - a) / m + k * M x) (1 / m + k * deriv M x) x :=
    (((hasDerivAt_id x).sub_const a).div_const m).add
      (((hM.differentiable (by simp)).differentiableAt).hasDerivAt.const_mul k)
  rw [hd.deriv]
  have h1 : 0 < 1 / m := one_div_pos.2 hm
  have h2 : 0 ≤ k * deriv M x := mul_nonneg hk hmono.deriv_nonneg
  linarith

/-- The function `x ↦ (x - a) χ ((x - a) / s)`, with `χ` the standard smooth transition and
`0 < s`, is monotone: it vanishes for `x ≤ a` and is a product of two nonnegative increasing
functions for `a ≤ x`. -/
private theorem monotone_sub_mul_smoothTransition (a : ℝ) {s : ℝ} (hs : 0 < s) :
    Monotone fun x : ℝ => (x - a) * Real.smoothTransition ((x - a) / s) := by
  intro x y hxy
  show (x - a) * Real.smoothTransition ((x - a) / s) ≤
    (y - a) * Real.smoothTransition ((y - a) / s)
  rcases le_or_gt x a with hx | hx
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le),
      mul_zero]
    rcases le_or_gt y a with hy | hy
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le), mul_zero]
    · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
  · exact mul_le_mul (by linarith)
      (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hs.le))
      (Real.smoothTransition.nonneg _) (by linarith)

/-- The function `x ↦ (x - a) (1 - χ ((x - a) / s + 1))`, with `χ` the standard smooth
transition and `0 < s`, is monotone: it vanishes for `a ≤ x` and is the opposite of a product of
two nonnegative decreasing functions for `x ≤ a`. -/
private theorem monotone_sub_mul_one_sub_smoothTransition (a : ℝ) {s : ℝ} (hs : 0 < s) :
    Monotone fun x : ℝ => (x - a) * (1 - Real.smoothTransition ((x - a) / s + 1)) := by
  intro x y hxy
  show (x - a) * (1 - Real.smoothTransition ((x - a) / s + 1)) ≤
    (y - a) * (1 - Real.smoothTransition ((y - a) / s + 1))
  have hx1 := Real.smoothTransition.le_one ((x - a) / s + 1)
  have hy1 := Real.smoothTransition.le_one ((y - a) / s + 1)
  rcases le_or_gt a y with hy | hy
  · have h1 : (1 : ℝ) ≤ (y - a) / s + 1 := by
      have : 0 ≤ (y - a) / s := div_nonneg (by linarith) hs.le
      linarith
    rw [Real.smoothTransition.one_of_one_le h1, sub_self, mul_zero]
    rcases le_or_gt a x with hx | hx
    · have h2 : (1 : ℝ) ≤ (x - a) / s + 1 := by
        have : 0 ≤ (x - a) / s := div_nonneg (by linarith) hs.le
        linarith
      rw [Real.smoothTransition.one_of_one_le h2, sub_self, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · have hmono : Real.smoothTransition ((x - a) / s + 1) ≤
        Real.smoothTransition ((y - a) / s + 1) :=
      Real.smoothTransition.monotone
        (by linarith [div_le_div_of_nonneg_right (by linarith : x - a ≤ y - a) hs.le])
    have h3 : (a - y) * (1 - Real.smoothTransition ((y - a) / s + 1)) ≤
        (a - x) * (1 - Real.smoothTransition ((x - a) / s + 1)) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    linarith

/-- (S12) **Change of speed**: a lengthwise parameter of the strip which enters the box with
speed `1 / l` and leaves it with speed `1 / l'`; the strip is run through for `x ∈ [0, ℓ]`,
`ℓ = 9 (l + l') / 4`. -/
theorem exists_speedChange {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l') :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 < deriv φ x) ∧
      (∀ x, x ≤ 3 * l / 4 → φ x = x / l - 9 / 4) ∧
      ∀ x, 9 * (l + l') / 4 - 3 * l' / 4 ≤ x → φ x = (x - 9 * (l + l') / 4) / l' + 9 / 4 := by
  rcases le_total l' l with h | h
  · -- the speed does not decrease: the transition takes place after the point `9 l / 4`
    have hM : ContDiff ℝ ∞ fun x : ℝ =>
        (x - 9 * l / 4) * Real.smoothTransition ((x - 9 * l / 4) / l') :=
      (contDiff_id.sub contDiff_const).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const l'))
    have hk : 0 ≤ 1 / l' - 1 / l := sub_nonneg.2 (one_div_le_one_div_of_le hl' h)
    refine ⟨fun x => (x - 9 * l / 4) / l + (1 / l' - 1 / l) *
      ((x - 9 * l / 4) * Real.smoothTransition ((x - 9 * l / 4) / l')), ?_, ?_, ?_, ?_⟩
    · exact ((contDiff_id.sub contDiff_const).div_const l).add (contDiff_const.mul hM)
    · exact deriv_affine_add_pos hl hk hM (monotone_sub_mul_smoothTransition _ hl')
    · intro x hx
      show (x - 9 * l / 4) / l + (1 / l' - 1 / l) *
        ((x - 9 * l / 4) * Real.smoothTransition ((x - 9 * l / 4) / l')) = x / l - 9 / 4
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hl'.le)]
      field_simp
      ring
    · intro x hx
      show (x - 9 * l / 4) / l + (1 / l' - 1 / l) *
        ((x - 9 * l / 4) * Real.smoothTransition ((x - 9 * l / 4) / l')) =
          (x - 9 * (l + l') / 4) / l' + 9 / 4
      have h1 : (1 : ℝ) ≤ (x - 9 * l / 4) / l' := by
        rw [le_div_iff₀ hl']
        linarith
      rw [Real.smoothTransition.one_of_one_le h1]
      field_simp
      ring
  · -- the speed does not increase: the transition takes place before the point `9 l / 4`
    have hM : ContDiff ℝ ∞ fun x : ℝ =>
        (x - 9 * l / 4) * (1 - Real.smoothTransition ((x - 9 * l / 4) / l + 1)) :=
      (contDiff_id.sub contDiff_const).mul (contDiff_const.sub
        (Real.smoothTransition.contDiff.comp
          (((contDiff_id.sub contDiff_const).div_const l).add contDiff_const)))
    have hk : 0 ≤ 1 / l - 1 / l' := sub_nonneg.2 (one_div_le_one_div_of_le hl h)
    refine ⟨fun x => (x - 9 * l / 4) / l' + (1 / l - 1 / l') *
      ((x - 9 * l / 4) * (1 - Real.smoothTransition ((x - 9 * l / 4) / l + 1))), ?_, ?_, ?_, ?_⟩
    · exact ((contDiff_id.sub contDiff_const).div_const l').add (contDiff_const.mul hM)
    · exact deriv_affine_add_pos hl' hk hM (monotone_sub_mul_one_sub_smoothTransition _ hl)
    · intro x hx
      show (x - 9 * l / 4) / l' + (1 / l - 1 / l') *
        ((x - 9 * l / 4) * (1 - Real.smoothTransition ((x - 9 * l / 4) / l + 1))) =
          x / l - 9 / 4
      have h1 : (x - 9 * l / 4) / l + 1 ≤ 0 := by
        have : (x - 9 * l / 4) / l ≤ -1 := by
          rw [div_le_iff₀ hl]
          linarith
        linarith
      rw [Real.smoothTransition.zero_of_nonpos h1]
      field_simp
      ring
    · intro x hx
      show (x - 9 * l / 4) / l' + (1 / l - 1 / l') *
        ((x - 9 * l / 4) * (1 - Real.smoothTransition ((x - 9 * l / 4) / l + 1))) =
          (x - 9 * (l + l') / 4) / l' + 9 / 4
      have h1 : (1 : ℝ) ≤ (x - 9 * l / 4) / l + 1 := by
        have : 0 ≤ (x - 9 * l / 4) / l := div_nonneg (by linarith) hl.le
        linarith
      rw [Real.smoothTransition.one_of_one_le h1]
      field_simp
      ring

end KauffmanSphere

end Skein
