import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Crossing.Arch
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The chart of the band at a crossing

The band of the slide is the image of the flat band of the cube in a chart which, as the first
coordinate of the cube runs from `-1` to `1`, climbs to the height of the core and makes a quarter
turn, so that its sides lie along the lower curve and along the parallel of the core.

## Main definitions

* `LayerCrossing.squash`, `sideways`, `climb`: bounded increasing reparametrisations;
* `LayerCrossing.bandChart`: the chart.
-/

noncomputable section

open Set Function Filter Complex
open scoped ContDiff Topology

namespace Canon.LayerCrossing

/-- The increasing function with values in `(-1, 1)` made from `x / √(c + x²)`. -/
def squash (c x : ℝ) : ℝ := x / √(c + x ^ 2)

variable {c : ℝ}

theorem sqrt_pos_aux (hc : 0 < c) (x : ℝ) : 0 < √(c + x ^ 2) := Real.sqrt_pos.2 (by positivity)

theorem contDiff_squash (hc : 0 < c) : ContDiff ℝ ∞ (squash c) :=
  contDiff_id.div
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => (by positivity : c + x ^ 2 ≠ 0))
    fun x => (sqrt_pos_aux hc x).ne'

/-- The slope of `squash`. -/
def squashSlope (c x : ℝ) : ℝ := c / ((c + x ^ 2) * √(c + x ^ 2))

theorem squashSlope_pos (hc : 0 < c) (x : ℝ) : 0 < squashSlope c x :=
  div_pos hc (mul_pos (by positivity) (sqrt_pos_aux hc x))

theorem hasDerivAt_squash (hc : 0 < c) (x : ℝ) : HasDerivAt (squash c) (squashSlope c x) x := by
  have h2 : HasDerivAt (fun y : ℝ => c + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add c
  have hne : c + x ^ 2 ≠ 0 := by positivity
  refine ((hasDerivAt_id' x).div (h2.sqrt hne) (sqrt_pos_aux hc x).ne').congr_deriv ?_
  have hs := (sqrt_pos_aux hc x).ne'
  have hq : √(c + x ^ 2) ^ 2 = c + x ^ 2 := Real.sq_sqrt (by positivity)
  rw [squashSlope]
  field_simp
  rw [hq]
  ring

theorem strictMono_squash (hc : 0 < c) : StrictMono (squash c) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_squash hc) (squashSlope_pos hc)

theorem abs_squash_lt (hc : 0 < c) (x : ℝ) : |squash c x| < 1 := by
  rw [squash, abs_div, abs_of_pos (sqrt_pos_aux hc x), div_lt_one (sqrt_pos_aux hc x),
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)

/-- The increasing function with values in `(-3, 3)` which keeps `±2`. -/
def sideways (y : ℝ) : ℝ := 3 * squash 5 y

theorem strictMono_sideways : StrictMono sideways :=
  (strictMono_squash (by norm_num : (0 : ℝ) < 5)).const_mul (by norm_num)

theorem abs_sideways_lt (y : ℝ) : |sideways y| < 3 := by
  rw [sideways, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith [abs_squash_lt (c := 5) (by norm_num) y]

theorem sqrt_nine : √(5 + 2 ^ 2 : ℝ) = 3 := by
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos] <;> norm_num

theorem sideways_two : sideways 2 = 2 := by rw [sideways, squash, sqrt_nine]; ring

theorem sideways_neg_two : sideways (-2) = -2 := by rw [sideways, squash, neg_sq, sqrt_nine]; ring

theorem sideways_zero : sideways 0 = 0 := by simp [sideways, squash]

theorem sideways_mem {y : ℝ} (h : |y| ≤ 2) : |sideways y| ≤ 2 :=
  abs_le.2 ⟨sideways_neg_two ▸ strictMono_sideways.monotone (abs_le.1 h).1,
    sideways_two ▸ strictMono_sideways.monotone (abs_le.1 h).2⟩

theorem exists_sideways_eq {r : ℝ} (h : |r| ≤ 2) : ∃ y, |y| ≤ 2 ∧ sideways y = r := by
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2)
    (continuous_const.mul (contDiff_squash (by norm_num : (0 : ℝ) < 5)).continuous).continuousOn
    (show r ∈ Icc (sideways (-2)) (sideways 2) by
      rw [sideways_two, sideways_neg_two]; exact abs_le.1 h)
  exact ⟨y, abs_le.2 hy, he⟩

/-- The increasing function taking `-1` to `0` and `1` to `1`. -/
def climb (x : ℝ) : ℝ := (1 + √2 * squash 1 x) / 2

theorem strictMono_climb : StrictMono climb := fun a b h => by
  have := mul_lt_mul_of_pos_left (strictMono_squash one_pos h) (show (0 : ℝ) < √2 by positivity)
  simp only [climb]
  linarith

theorem climb_one : climb 1 = 1 := by
  simp only [climb, squash, one_pow, show (1 : ℝ) + 1 = 2 by norm_num]
  field_simp
  norm_num

theorem climb_neg_one : climb (-1) = 0 := by
  simp only [climb, squash, neg_sq, one_pow, show (1 : ℝ) + 1 = 2 by norm_num]
  field_simp
  norm_num

theorem climb_mem (x : ℝ) : climb x ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) := by
  have h2 : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h : |√2 * squash 1 x| < 3 / 2 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg 2) (abs_squash_lt one_pos x).le).trans_lt h2
  rw [abs_lt] at h
  constructor <;> simp only [climb] <;> linarith [h.1, h.2]

theorem exists_climb_eq {r : ℝ} (h : r ∈ Icc (0 : ℝ) 1) : ∃ x, |x| ≤ 1 ∧ climb x = r := by
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    ((continuous_const.add (continuous_const.mul
      (contDiff_squash (one_pos (α := ℝ))).continuous)).div_const 2).continuousOn
    (show r ∈ Icc (climb (-1)) (climb 1) by rwa [climb_one, climb_neg_one])
  exact ⟨x, abs_le.2 hx, he⟩

/-- The chart of the band, in the coordinates of the crossing. -/
def bandChart (q : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  point ((climb (q 0) * sideways (q 1) - (1 - climb (q 0)) * sideways (q 2)) / 32)
    (1 + ((1 - climb (q 0)) * sideways (q 1) + climb (q 0) * sideways (q 2)) / 32)
    (climb (q 0) - 1)

theorem contDiff_bandChart : ContDiff ℝ ∞ bandChart := by
  have hq : ∀ k, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hA : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => climb (q 0) :=
    ((contDiff_const.add (contDiff_const.mul ((contDiff_squash one_pos).comp (hq 0)))).div_const 2)
  have hY : ∀ k, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => sideways (q k) := fun k =>
    contDiff_const.mul ((contDiff_squash (by norm_num : (0 : ℝ) < 5)).comp (hq k))
  exact contDiff_point (((hA.mul (hY 1)).sub ((contDiff_const.sub hA).mul (hY 2))).div_const 32)
    (contDiff_const.add ((((contDiff_const.sub hA).mul (hY 1)).add (hA.mul (hY 2))).div_const 32))
    (hA.sub contDiff_const)

/-- The chart turns back a quarter: its two slopes across determine the two sideways amounts. -/
theorem quarter_solve {A Y Z : ℝ} (h₁ : A * Y - (1 - A) * Z = 0)
    (h₂ : (1 - A) * Y + A * Z = 0) : Y = 0 ∧ Z = 0 := by
  have hp : 0 < A ^ 2 + (1 - A) ^ 2 := by nlinarith [sq_nonneg (2 * A - 1)]
  exact ⟨(mul_eq_zero.1 (show (A ^ 2 + (1 - A) ^ 2) * Y = 0 by
      linear_combination A * h₁ + (1 - A) * h₂)).resolve_left hp.ne',
    (mul_eq_zero.1 (show (A ^ 2 + (1 - A) ^ 2) * Z = 0 by
      linear_combination A * h₂ - (1 - A) * h₁)).resolve_left hp.ne'⟩

theorem injective_bandChart : Injective bandChart := fun p q h => by
  obtain ⟨h1, h2, h3⟩ := point_inj.1 h
  have h0 : p 0 = q 0 := strictMono_climb.injective (by linarith)
  rw [← h0] at h1 h2
  obtain ⟨hY, hZ⟩ := quarter_solve (A := climb (p 0)) (Y := sideways (p 1) - sideways (q 1))
    (Z := sideways (p 2) - sideways (q 2)) (by linear_combination 32 * h1)
    (by linear_combination 32 * h2)
  have e1 := strictMono_sideways.injective (sub_eq_zero.1 hY)
  have e2 := strictMono_sideways.injective (sub_eq_zero.1 hZ)
  ext k
  fin_cases k <;> assumption

theorem fderiv_bandChart_apply (q v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ bandChart q v = point
      ((√2 / 2 * squashSlope 1 (q 0) * v 0 * (sideways (q 1) + sideways (q 2)) +
        climb (q 0) * (3 * squashSlope 5 (q 1) * v 1) -
        (1 - climb (q 0)) * (3 * squashSlope 5 (q 2) * v 2)) / 32)
      ((√2 / 2 * squashSlope 1 (q 0) * v 0 * (sideways (q 2) - sideways (q 1)) +
        (1 - climb (q 0)) * (3 * squashSlope 5 (q 1) * v 1) +
        climb (q 0) * (3 * squashSlope 5 (q 2) * v 2)) / 32)
      (√2 / 2 * squashSlope 1 (q 0) * v 0) := by
  have hl : ∀ k, HasDerivAt (fun r : ℝ => (q + r • v) k) (v k) 0 := fun k => by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v k)).const_add (q k)
  have hA : HasDerivAt (fun r : ℝ => climb ((q + r • v) 0))
      (√2 / 2 * squashSlope 1 (q 0) * v 0) 0 := by
    have h := ((((hasDerivAt_squash one_pos ((q + (0 : ℝ) • v) 0)).comp (0 : ℝ) (hl 0)).const_mul
      √2).const_add 1).div_const 2
    exact h.congr_deriv (by simp; ring)
  have hY : ∀ k, HasDerivAt (fun r : ℝ => sideways ((q + r • v) k))
      (3 * squashSlope 5 (q k) * v k) 0 := fun k => by
    have h := ((hasDerivAt_squash (by norm_num : (0 : ℝ) < 5) ((q + (0 : ℝ) • v) k)).comp (0 : ℝ)
      (hl k)).const_mul 3
    exact h.congr_deriv (by simp; ring)
  have hT := ((hA.mul (hY 1)).sub ((hA.const_sub 1).mul (hY 2))).div_const 32
  have hS := ((((hA.const_sub 1).mul (hY 1)).add (hA.mul (hY 2))).div_const 32).const_add 1
  have hZ := hA.sub_const 1
  have hline : HasDerivAt (fun r : ℝ => q + r • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
  have hd : HasDerivAt (fun r : ℝ => bandChart (q + r • v)) (fderiv ℝ bandChart q v) 0 :=
    (contDiff_bandChart.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
      (by simp)
  rw [hd.unique (hasDerivAt_point hT hS hZ)]
  simp only [zero_smul, add_zero]
  refine point_inj.2 ⟨?_, ?_, rfl⟩ <;> ring

theorem injective_fderiv_bandChart (q : EuclideanSpace ℝ (Fin 3)) :
    Injective (fderiv ℝ bandChart q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_bandChart_apply, show (0 : ℝ × ℂ) = point 0 0 0 from Prod.ext rfl (by simp [point]),
    point_inj] at hv
  obtain ⟨h1, h2, h3⟩ := hv
  have h0 : v 0 = 0 := (mul_eq_zero.1 h3).resolve_left
    (mul_ne_zero (by positivity) (squashSlope_pos one_pos _).ne')
  rw [h0] at h1 h2
  obtain ⟨hY, hZ⟩ := quarter_solve (A := climb (q 0)) (Y := 3 * squashSlope 5 (q 1) * v 1)
    (Z := 3 * squashSlope 5 (q 2) * v 2) (by linear_combination 32 * h1)
    (by linear_combination 32 * h2)
  have hp : ∀ k, (3 * squashSlope 5 (q k) : ℝ) ≠ 0 := fun k =>
    mul_ne_zero (by norm_num) (squashSlope_pos (by norm_num) _).ne'
  have e1 := (mul_eq_zero.1 hY).resolve_left (hp 1)
  have e2 := (mul_eq_zero.1 hZ).resolve_left (hp 2)
  ext k
  fin_cases k <;> assumption

theorem fderiv_bandChart_vertical {q : EuclideanSpace ℝ (Fin 3)} (hq : q 2 = 0) :
    fderiv ℝ bandChart q (EuclideanSpace.single 2 1) =
      (3 * squashSlope 5 0 / 32) • point (climb (q 0) - 1) (climb (q 0)) 0 := by
  rw [fderiv_bandChart_apply, smul_point, point_inj]
  simp [hq]
  constructor <;> ring

theorem bandChart_time_abs_lt (q : EuclideanSpace ℝ (Fin 3)) : |(bandChart q).1| < 1 / 4 := by
  have hA := climb_mem (q 0)
  have hY := (abs_sideways_lt (q 1)).le
  have hZ := (abs_sideways_lt (q 2)).le
  have ha : |climb (q 0)| ≤ 5 / 4 := abs_le.2 ⟨by linarith [hA.1], hA.2.le⟩
  have hb : |1 - climb (q 0)| ≤ 5 / 4 := abs_le.2 ⟨by linarith [hA.2], by linarith [hA.1]⟩
  have h : |climb (q 0) * sideways (q 1) - (1 - climb (q 0)) * sideways (q 2)| ≤ 15 / 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul ha hY (abs_nonneg _) (by norm_num),
      mul_le_mul hb hZ (abs_nonneg _) (by norm_num)]
  show |(climb (q 0) * sideways (q 1) - (1 - climb (q 0)) * sideways (q 2)) / 32| < 1 / 4
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
  linarith

theorem bandChart_side_pos (q : EuclideanSpace ℝ (Fin 3)) : 0 < (bandChart q).2.re := by
  have hA := climb_mem (q 0)
  have hY := (abs_sideways_lt (q 1)).le
  have hZ := (abs_sideways_lt (q 2)).le
  have ha : |climb (q 0)| ≤ 5 / 4 := abs_le.2 ⟨by linarith [hA.1], hA.2.le⟩
  have hb : |1 - climb (q 0)| ≤ 5 / 4 := abs_le.2 ⟨by linarith [hA.2], by linarith [hA.1]⟩
  have h : |(1 - climb (q 0)) * sideways (q 1) + climb (q 0) * sideways (q 2)| ≤ 15 / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul hb hY (abs_nonneg _) (by norm_num),
      mul_le_mul ha hZ (abs_nonneg _) (by norm_num)]
  rw [bandChart, point_snd_re]
  linarith [(abs_le.1 h).1]

theorem norm_bandChart_snd_lt (q : EuclideanSpace ℝ (Fin 3)) : ‖(bandChart q).2‖ < 8 := by
  have hA := climb_mem (q 0)
  refine (norm_add_le _ _).trans_lt ?_
  simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_I, mul_one]
  have hY := (abs_sideways_lt (q 1)).le
  have hZ := (abs_sideways_lt (q 2)).le
  have ha : |climb (q 0)| ≤ 5 / 4 := abs_le.2 ⟨by linarith [hA.1], hA.2.le⟩
  have hb : |1 - climb (q 0)| ≤ 5 / 4 := abs_le.2 ⟨by linarith [hA.2], by linarith [hA.1]⟩
  have h : |(1 - climb (q 0)) * sideways (q 1) + climb (q 0) * sideways (q 2)| ≤ 15 / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul hb hY (abs_nonneg _) (by norm_num),
      mul_le_mul ha hZ (abs_nonneg _) (by norm_num)]
  have h1 : |1 + ((1 - climb (q 0)) * sideways (q 1) + climb (q 0) * sideways (q 2)) / 32| ≤ 2 :=
    abs_le.2 ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩
  have h2 : |climb (q 0) - 1| ≤ 2 := abs_le.2 ⟨by linarith [hA.1], by linarith [hA.2]⟩
  linarith

/-- A point at height `-1` across from time `0` is on the lower side of the band. -/
theorem eq_of_bandChart_lower {q : EuclideanSpace ℝ (Fin 3)} {n : ℤ} {x : ℝ}
    (h : bandChart q = point n x (-1)) : n = 0 ∧ q 0 = -1 ∧ q 2 = 0 ∧
      x = 1 + sideways (q 1) / 32 := by
  have hn : n = 0 := by
    have h1 := bandChart_time_abs_lt q
    rw [h] at h1
    have hlt : |(n : ℝ)| < 1 := lt_trans h1 (by norm_num)
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  obtain ⟨a, b, d⟩ := point_inj.1 h
  have h0 : climb (q 0) = 0 := by linarith
  rw [h0] at a b
  subst hn
  have hZ : sideways (q 2) = 0 := by push_cast at a; linarith
  refine ⟨rfl, strictMono_climb.injective (h0.trans climb_neg_one.symm),
    strictMono_sideways.injective (hZ.trans sideways_zero.symm), ?_⟩
  linarith

/-- A point at height `0` is on the upper side of the chart. -/
theorem eq_of_bandChart_upper {q : EuclideanSpace ℝ (Fin 3)} {t r : ℝ}
    (h : bandChart q = point t r 0) :
    q 0 = 1 ∧ r = 1 + sideways (q 2) / 32 ∧ t = sideways (q 1) / 32 := by
  obtain ⟨a, b, d⟩ := point_inj.1 h
  have h0 : climb (q 0) = 1 := by linarith
  rw [h0] at a b
  exact ⟨strictMono_climb.injective (h0.trans climb_one.symm), by linarith, by linarith⟩

theorem bandTime_eq_of_le {u : ℝ} (h : u ≤ 1 / 2) : bandTime u = -ramp (u + 1 / 2) / 32 := by
  rw [bandTime, ramp_of_one_le (x := 63 / 2 - u) (by linarith)]; ring

theorem bandTime_eq_of_ge {u : ℝ} (h : 61 / 2 ≤ u) :
    bandTime u = -1 + ramp (63 / 2 - u) / 32 := by
  rw [bandTime, ramp_of_one_le (x := u + 1 / 2) (by linarith)]; ring

theorem bandSide_eq_of_le {u : ℝ} (h : u ≤ 1 / 2) : bandSide u = 1 - ramp (1 / 2 - u) / 32 := by
  rw [bandSide, ramp_of_nonpos (x := u - 61 / 2) (by linarith)]; ring

theorem bandSide_eq_of_ge {u : ℝ} (h : 61 / 2 ≤ u) : bandSide u = 1 + ramp (u - 61 / 2) / 32 := by
  rw [bandSide, ramp_of_nonpos (x := 1 / 2 - u) (by linarith)]; ring

theorem bandHeight_eq_of_le {u : ℝ} (h : u ≤ 1 / 2) :
    bandHeight u = -(ramp (1 / 2 - u) / (ramp (1 / 2 - u) + ramp (u + 1 / 2))) := by
  rw [bandHeight, share_of_ge (u := 31 - u) (by linarith), sub_zero, share]

theorem bandHeight_eq_of_ge {u : ℝ} (h : 61 / 2 ≤ u) :
    bandHeight u = -(ramp (u - 61 / 2) / (ramp (u - 61 / 2) + ramp (63 / 2 - u))) := by
  rw [bandHeight, share_of_ge (u := u) (by linarith), share,
    show 1 / 2 - (31 - u) = u - 61 / 2 by ring, show 31 - u + 1 / 2 = 63 / 2 - u by ring]
  ring

/-- At a corner the arc of the slide lies in the band. -/
theorem exists_bandChart_eq {u : ℝ}
    (hu : u ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∪ Icc (61 / 2 : ℝ) (63 / 2)) :
    ∃ (q : EuclideanSpace ℝ (Fin 3)) (n : ℤ), q ∈ bandCube ∧
      bandPoint u = point ((bandChart q).1 + n) (bandChart q).2.re (bandChart q).2.im := by
  have key : ∀ {P D : ℝ}, 0 ≤ P → 0 ≤ D → 0 < P + D → P + D ≤ 1 → ∀ σ : ℝ, |σ| = 1 →
      ∃ q : EuclideanSpace ℝ (Fin 3), q ∈ bandCube ∧
        bandChart q = point (σ * P / 32) (1 + σ * D / 32) (-(D / (D + P))) := by
    intro P D hP hD hpos hle σ hσ
    obtain ⟨x, hx, hxA⟩ := exists_climb_eq (r := P / (D + P))
      ⟨div_nonneg hP (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    obtain ⟨y, hy, hyν⟩ := exists_sideways_eq (r := σ * (P + D))
      (by rw [abs_mul, hσ, one_mul, abs_of_pos hpos]; linarith)
    refine ⟨!₂[x, y, 0], fun k => ?_, ?_⟩
    · fin_cases k <;> simp <;> linarith
    · have hne : D + P ≠ 0 := by linarith
      simp only [bandChart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hxA, hyν, sideways_zero, point_inj, mul_zero, sub_zero, add_zero]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  have hm : ∀ x, x ≤ (1 : ℝ) → 0 ≤ x → ramp x ≤ x := fun x _ hx =>
    (ramp_le_max x).trans (max_le le_rfl hx)
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨q, hq, he⟩ := key (ramp_nonneg (u + 1 / 2)) (ramp_nonneg (1 / 2 - u))
      (by linarith [share_denom_pos u])
      (by linarith [hm (u + 1 / 2) (by linarith) (by linarith),
        hm (1 / 2 - u) (by linarith) (by linarith)])
      (-1) (by norm_num)
    refine ⟨q, 0, hq, ?_⟩
    rw [bandPoint_apply, he, point_inj, point_snd_re, point_snd_im, bandTime_eq_of_le h2,
      bandSide_eq_of_le h2, bandHeight_eq_of_le h2]
    refine ⟨?_, ?_, rfl⟩
    · simp [point, neg_div]
    · ring
  · obtain ⟨q, hq, he⟩ := key (ramp_nonneg (63 / 2 - u)) (ramp_nonneg (u - 61 / 2))
      (by
        have := share_denom_pos (31 - u)
        rw [show 1 / 2 - (31 - u) = u - 61 / 2 by ring, show 31 - u + 1 / 2 = 63 / 2 - u by ring]
          at this
        linarith)
      (by linarith [hm (63 / 2 - u) (by linarith) (by linarith),
        hm (u - 61 / 2) (by linarith) (by linarith)])
      1 (by norm_num)
    refine ⟨q, -1, hq, ?_⟩
    rw [bandPoint_apply, he, point_inj, point_snd_re, point_snd_im, bandTime_eq_of_ge h1,
      bandSide_eq_of_ge h1, bandHeight_eq_of_ge h1]
    refine ⟨?_, ?_, rfl⟩
    · simp [point]; ring
    · ring

/-- Where the arc of the slide meets the chart it is in the plane of the band, off its middle
line. -/
theorem mem_band_of_bandChart_eq {q : EuclideanSpace ℝ (Fin 3)} {u : ℝ} {n : ℤ}
    (h : bandChart q = point (bandTime u + n) (bandSide u) (bandHeight u)) :
    q 1 ≠ 0 ∧ q 2 = 0 ∧ climb (q 0) = 1 + bandHeight u := by
  obtain ⟨a, b, d⟩ := point_inj.1 h
  have hA : climb (q 0) = 1 + bandHeight u := by linarith
  have ht := bandChart_time_abs_lt q
  rw [h] at ht
  replace ht : |bandTime u + n| < 1 / 4 := ht
  suffices h' : sideways (q 2) = 0 ∧ sideways (q 1) ≠ 0 from
    ⟨fun h0 => h'.2 (by rw [h0, sideways_zero]),
      strictMono_sideways.injective (h'.1.trans sideways_zero.symm), hA⟩
  have solve : ∀ {A Y Z T E Y₀ : ℝ}, A * Y - (1 - A) * Z = T → (1 - A) * Y + A * Z = E →
      T = A * Y₀ → E = (1 - A) * Y₀ → Y₀ ≠ 0 → Z = 0 ∧ Y ≠ 0 :=
        fun {A Y Z T E Y₀} e1 e2 e3 e4 e5 => by
    obtain ⟨f1, f2⟩ := quarter_solve (A := A) (Y := Y - Y₀) (Z := Z)
      (by linear_combination e1 + e3) (by linear_combination e2 + e4)
    exact ⟨f2, by rwa [sub_eq_zero.1 f1]⟩
  have hint : ∀ k : ℤ, |bandTime u + n - (bandTime u + k)| < 1 → n = k := fun k hk => by
    have : |((n - k : ℤ) : ℝ)| < 1 := by push_cast; simpa using hk
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))
  rw [abs_lt] at ht
  rcases le_or_gt u (1 / 2) with hl | hl
  · obtain rfl : n = 0 := hint 0 (by
      have h1 := (bandTime_mem u).2
      have h2 := antitone_bandTime hl
      rw [bandTime_of_mid le_rfl (by norm_num)] at h2
      rw [abs_lt]; push_cast; constructor <;> linarith)
    have hpos := share_denom_pos u
    have hc := div_mul_cancel₀ (ramp (1 / 2 - u)) hpos.ne'
    refine solve (A := climb (q 0)) (T := 32 * bandTime u) (E := 32 * (bandSide u - 1))
      (Y₀ := -(ramp (1 / 2 - u) + ramp (u + 1 / 2))) (by push_cast at a; linarith)
        (by linarith) ?_ ?_
      (by linarith)
    · rw [hA, bandTime_eq_of_le hl, bandHeight_eq_of_le hl]; linear_combination -hc
    · rw [hA, bandSide_eq_of_le hl, bandHeight_eq_of_le hl]; linear_combination hc
  · rcases le_or_gt u (61 / 2) with hm | hm
    · refine solve (A := climb (q 0)) (T := 32 * (bandTime u + n)) (E := 32 * (bandSide u - 1))
        (Y₀ := 32 * (bandTime u + n)) (by linarith) (by linarith) ?_ ?_ ?_
      · rw [hA, bandHeight_of_mid hl.le hm]; ring
      · rw [hA, bandHeight_of_mid hl.le hm, bandSide_of_mid hl.le hm]; ring
      · intro h0
        have h1 : bandTime u = ((-n : ℤ) : ℝ) := by push_cast; linarith
        rw [bandTime_of_mid hl.le hm] at h1
        have c : (-1 : ℤ) < -n ∧ -n < 0 := by
          constructor <;> [exact_mod_cast (by linarith : (-1 : ℝ) < ((-n : ℤ) : ℝ));
            exact_mod_cast (by linarith : ((-n : ℤ) : ℝ) < 0)]
        omega
    · obtain rfl : n = 1 := hint 1 (by
        have h1 := (bandTime_mem u).1
        have h2 := antitone_bandTime hm.le
        rw [bandTime_of_mid (u := 61 / 2) (by norm_num) le_rfl] at h2
        rw [abs_lt]; push_cast; constructor <;> linarith)
      have hpos := share_denom_pos (31 - u)
      rw [show 1 / 2 - (31 - u) = u - 61 / 2 by ring, show 31 - u + 1 / 2 = 63 / 2 - u by ring]
        at hpos
      have hc := div_mul_cancel₀ (ramp (u - 61 / 2)) hpos.ne'
      refine solve (A := climb (q 0)) (T := 32 * (bandTime u + 1)) (E := 32 * (bandSide u - 1))
        (Y₀ := ramp (u - 61 / 2) + ramp (63 / 2 - u)) (by push_cast at a; linarith) (by linarith)
        ?_ ?_ hpos.ne'
      · rw [hA, bandTime_eq_of_ge hm.le, bandHeight_eq_of_ge hm.le]; linear_combination hc
      · rw [hA, bandSide_eq_of_ge hm.le, bandHeight_eq_of_ge hm.le]; linear_combination -hc

end Canon.LayerCrossing
