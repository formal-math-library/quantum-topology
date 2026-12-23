import Canon.Other.Proofs.Lemmas.Knot.FigureEight.Curve
import Canon.Other.Proofs.Lemmas.Topology.LipschitzMotion
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# A twelve-sided figure eight

The figure eight curve winds uniformly round the vertical axis. A polygon with twelve vertices is
followed at the same angle, and at every time the straight interpolation of radius and height stays
injective, so a homeomorphism of space carries the curve to the polygon.
-/

noncomputable section

open Real Set
open scoped ContDiff NNReal Topology

namespace Canon.KnotExample

/-- The radii of the twelve vertices, repeating every six. -/
def polygonRadius (m : ℤ) : ℝ :=
  if m % 6 = 0 then 3 else if m % 6 = 1 ∨ m % 6 = 5 then 5 / 2 else if m % 6 = 3 then 1 else 3 / 2

/-- The heights of the twelve vertices, repeating every three. -/
def polygonHeight (m : ℤ) : ℝ := if m % 3 = 1 then 1 else if m % 3 = 2 then -1 else 0

/-- The vertices, each a quarter turn after the one before. -/
def polygonVertex (m : ℤ) : Fin 3 → ℝ :=
  ![polygonRadius m * cos (m * (π / 2)), polygonRadius m * sin (m * (π / 2)), polygonHeight m]

/-- The radii repeat every six. -/
theorem polygonRadius_add_six_mul (m k : ℤ) : polygonRadius (m + 6 * k) = polygonRadius m := by
  simp [polygonRadius]

/-- The heights repeat every three. -/
theorem polygonHeight_add_three_mul (m k : ℤ) : polygonHeight (m + 3 * k) = polygonHeight m := by
  simp [polygonHeight]

/-- The radii lie between one and three. -/
theorem one_le_polygonRadius (m : ℤ) : 1 ≤ polygonRadius m := by
  unfold polygonRadius
  split_ifs <;> norm_num

/-- The angle since the vertex `m`. -/
def sideAngle (m : ℤ) (t : ℝ) : ℝ := 6 * π * t - m * (π / 2)

/-- The inverse radius along the line through two successive vertices. -/
def sideDensity (m : ℤ) (t : ℝ) : ℝ :=
  cos (sideAngle m t) / polygonRadius m + sin (sideAngle m t) / polygonRadius (m + 1)

/-- The proportion of the later vertex along a side. -/
def sideShare (m : ℤ) (t : ℝ) : ℝ :=
  sin (sideAngle m t) / polygonRadius (m + 1) / sideDensity m t

/-- Radius and height along a side. -/
def sidePolar (m : ℤ) (t : ℝ) : ℝ × ℝ :=
  ((sideDensity m t)⁻¹,
    (1 - sideShare m t) * polygonHeight m + sideShare m t * polygonHeight (m + 1))

/-- The radius and height of the polygon as functions of the time. -/
def polygonPolar (t : ℝ) : ℝ × ℝ := sidePolar ⌊12 * t⌋ t

/-- The times of a side. -/
def sideInterval (m : ℤ) : Set ℝ := Icc ((m : ℝ) / 12) (((m : ℝ) + 1) / 12)

/-- Along a side the angle lies in a quarter turn. -/
theorem sideAngle_mem {m : ℤ} {t : ℝ} (ht : t ∈ sideInterval m) :
    sideAngle m t ∈ Icc 0 (π / 2) := by
  obtain ⟨h1, h2⟩ := ht
  unfold sideAngle
  constructor <;> nlinarith [Real.pi_pos]

/-- Cosine and sine of the angle along a side are non-negative, with total at least one. -/
theorem sideAngle_trig {m : ℤ} {t : ℝ} (ht : t ∈ sideInterval m) :
    0 ≤ cos (sideAngle m t) ∧ 0 ≤ sin (sideAngle m t) ∧
      1 ≤ cos (sideAngle m t) + sin (sideAngle m t) := by
  obtain ⟨h1, h2⟩ := sideAngle_mem ht
  have hc := cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2⟩
  have hs := sin_nonneg_of_nonneg_of_le_pi h1 (by linarith [Real.pi_pos])
  exact ⟨hc, hs, by nlinarith [sin_sq_add_cos_sq (sideAngle m t)]⟩

/-- The inverse radius is positive and at most two along a side. -/
theorem sideDensity_bounds {m : ℤ} {t : ℝ} (ht : t ∈ sideInterval m) :
    0 < sideDensity m t ∧ sideDensity m t ≤ 2 := by
  obtain ⟨hc, hs, h1⟩ := sideAngle_trig ht
  have r0 := one_le_polygonRadius m
  have r1 := one_le_polygonRadius (m + 1)
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hc with h | h
    · exact add_pos_of_nonneg_of_pos (div_nonneg hc (by linarith))
        (div_pos (by linarith) (by linarith))
    · exact add_pos_of_pos_of_nonneg (div_pos h (by linarith)) (div_nonneg hs (by linarith))
  · have := div_le_self hc r0
    have := div_le_self hs r1
    have := cos_le_one (sideAngle m t)
    have := sin_le_one (sideAngle m t)
    unfold sideDensity
    linarith

/-- At the start of a side stands its first vertex, at the end the second. -/
theorem sideShare_ends (m : ℤ) :
    sideShare m ((m : ℝ) / 12) = 0 ∧ sideShare m (((m : ℝ) + 1) / 12) = 1 ∧
      sideDensity m ((m : ℝ) / 12) = (polygonRadius m)⁻¹ ∧
      sideDensity m (((m : ℝ) + 1) / 12) = (polygonRadius (m + 1))⁻¹ := by
  have e0 : sideAngle m ((m : ℝ) / 12) = 0 := by unfold sideAngle; ring
  have e1 : sideAngle m (((m : ℝ) + 1) / 12) = π / 2 := by unfold sideAngle; ring
  have := one_le_polygonRadius (m + 1)
  simp [sideShare, sideDensity, e0, e1, (show polygonRadius (m + 1) ≠ 0 by linarith)]

/-- The polygon is given on a side by the formula of that side. -/
theorem polygonPolar_eq {m : ℤ} {t : ℝ} (ht : t ∈ sideInterval m) :
    polygonPolar t = sidePolar m t := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · have hfl : ⌊12 * t⌋ = m + 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    obtain ⟨-, a, -, b⟩ := sideShare_ends m
    obtain ⟨c, -, d, -⟩ := sideShare_ends (m + 1)
    push_cast at c d
    rw [polygonPolar, hfl, sidePolar, sidePolar, h, a, b, c, d]
    simp
  · have hfl : ⌊12 * t⌋ = m := Int.floor_eq_iff.2 ⟨by linarith [ht.1], by linarith⟩
    rw [polygonPolar, hfl]

/-- Every time lies on a side. -/
theorem mem_sideInterval_floor (t : ℝ) : t ∈ sideInterval ⌊12 * t⌋ :=
  ⟨by linarith [Int.floor_le (12 * t)], by linarith [Int.lt_floor_add_one (12 * t)]⟩

/-- The sides repeat after six, with a half turn more. -/
theorem sidePolar_add_six (m : ℤ) (t : ℝ) : sidePolar (m + 6) (t + 1 / 2) = sidePolar m t := by
  have e : sideAngle (m + 6) (t + 1 / 2) = sideAngle m t := by
    unfold sideAngle; push_cast; ring
  have r := fun j : ℤ => polygonRadius_add_six_mul j 1
  have z := fun j : ℤ => polygonHeight_add_three_mul j 2
  simp only [sidePolar, sideShare, sideDensity, e]
  rw [show m + 6 + 1 = m + 1 + 6 * 1 by ring, show m + 6 = m + 6 * 1 by ring, r, r,
    show m + 6 * 1 = m + 3 * 2 by ring, show m + 1 + 6 * 1 = m + 1 + 3 * 2 by ring, z, z]

/-- Radius and height of the polygon repeat after half the time. -/
theorem polygonPolar_periodic : Function.Periodic polygonPolar (1 / 2) := fun t => by
  rw [polygonPolar, polygonPolar, show 12 * (t + 1 / 2) = 12 * t + ((6 : ℤ) : ℝ) by push_cast; ring,
    Int.floor_add_intCast, sidePolar_add_six]

/-! ### The interpolation -/

/-- Radius and height interpolated between the curve at `u = 0` and the polygon at `u = 1`. -/
def morphPolar (u t : ℝ) : ℝ × ℝ :=
  ((1 - u) * eightRadius t + u * (polygonPolar t).1,
    (1 - u) * sin (8 * π * t) + u * (polygonPolar t).2)

/-- The point with given radius and height at the angle of the time `t`. -/
def axialPoint (p : ℝ × ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![p.1 * cos (6 * π * t), p.1 * sin (6 * π * t), p.2]

/-- The interpolated closed curves. -/
def morphCurve (u t : ℝ) : Fin 3 → ℝ := axialPoint (morphPolar u t) t

/-- Radius and height of the interpolation repeat after half the time. -/
theorem morphPolar_periodic (u : ℝ) : Function.Periodic (morphPolar u) (1 / 2) := fun t => by
  simp only [morphPolar, eightRadius, polygonPolar_periodic t]
  rw [show 4 * π * (t + 1 / 2) = 4 * π * t + (1 : ℤ) * (2 * π) by push_cast; ring,
    show 8 * π * (t + 1 / 2) = 8 * π * t + (2 : ℤ) * (2 * π) by push_cast; ring,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- The curves are closed. -/
theorem morphCurve_periodic (u : ℝ) : Function.Periodic (morphCurve u) 1 := fun t => by
  have h := (morphPolar_periodic u).nat_mul 2 t
  norm_num at h
  rw [morphCurve, morphCurve, axialPoint, axialPoint, h,
    show 6 * π * (t + 1) = 6 * π * t + (3 : ℤ) * (2 * π) by push_cast; ring,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- The interpolated radius is at least one half. -/
theorem half_le_morphPolar {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    1 / 2 ≤ (morphPolar u t).1 := by
  obtain ⟨hp, hle⟩ := sideDensity_bounds (mem_sideInterval_floor t)
  have h1 : 1 / 2 ≤ (polygonPolar t).1 := by
    rw [polygonPolar, sidePolar, one_div]
    exact inv_anti₀ hp hle
  have h2 : 1 / 2 ≤ eightRadius t := by
    unfold eightRadius; linarith [neg_one_le_cos (4 * π * t)]
  obtain ⟨hu0, hu1⟩ := hu
  simp only [morphPolar]
  nlinarith

/-- A combination of two positive numbers is positive. -/
theorem combination_pos {u a b : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - u) * a + u * b := by
  obtain ⟨hu0, hu1⟩ := hu
  rcases eq_or_lt_of_le hu0 with rfl | h
  · simpa using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ha.le) (mul_pos h hb)

/-- The radius of the curve a third of the time later differs by a sine. -/
theorem eightRadius_add_third (t : ℝ) :
    eightRadius (t + 1 / 3) - eightRadius t = -√3 * sin (4 * π * t + 2 * π / 3) := by
  have e2 : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have s2 : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  have h3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  rw [eightRadius, eightRadius, show 4 * π * (t + 1 / 3) =
    4 * π * t + 2 * π / 3 + 2 * π / 3 by ring]
  simp only [cos_add, sin_add, e2, s2]
  linear_combination (cos (4 * π * t) / 4) * h3

/-- Side by side comparison of the polygon with itself a third of the time later. -/
theorem polygon_third {m : ℤ} {t : ℝ} (ht : t ∈ sideInterval m) :
    (polygonPolar t).1 = (cos (sideAngle m t) / polygonRadius m +
        sin (sideAngle m t) / polygonRadius (m + 1))⁻¹ ∧
      (polygonPolar (t + 1 / 3)).1 = (cos (sideAngle m t) / polygonRadius (m + 4) +
        sin (sideAngle m t) / polygonRadius (m + 4 + 1))⁻¹ := by
  have ht' : t + 1 / 3 ∈ sideInterval (m + 4) := by
    obtain ⟨h1, h2⟩ := ht
    constructor <;> push_cast <;> linarith
  have e : sideAngle (m + 4) (t + 1 / 3) = sideAngle m t := by
    unfold sideAngle; push_cast; ring
  rw [polygonPolar_eq ht, polygonPolar_eq ht', sidePolar, sidePolar, sideDensity, sideDensity, e]
  exact ⟨rfl, rfl⟩

/-- Between two ties the polygon and the curve rank a time against the one a third later alike. -/
theorem morphPolar_lt {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h1 : 1 / 12 < t) (h2 : t < 7 / 12)
    (h3 : t ≠ 4 / 12) : (morphPolar u (t + 1 / 3)).1 ≠ (morphPolar u t).1 := by
  have hπ := Real.pi_pos
  have hs3 : 0 < √3 := by positivity
  have hd := eightRadius_add_third t
  intro h
  simp only [morphPolar] at h
  obtain ⟨m, hm, ht⟩ : ∃ m : ℤ, m = ⌊12 * t⌋ ∧ t ∈ sideInterval m :=
    ⟨_, rfl, mem_sideInterval_floor t⟩
  obtain ⟨e, e'⟩ := polygon_third ht
  obtain ⟨hc, hs, hsum⟩ := sideAngle_trig ht
  have hlo : ((m : ℝ)) ≤ 12 * t := hm ▸ Int.floor_le _
  have hhi : 12 * t < m + 1 := hm ▸ Int.lt_floor_add_one _
  have hm1 : 1 ≤ m := hm ▸ Int.le_floor.2 (by push_cast; linarith)
  have hm6 : m ≤ 6 := Int.lt_add_one_iff.1 (hm ▸ Int.floor_lt.2 (by push_cast; linarith))
  have hend : sideAngle m t < π / 2 := by unfold sideAngle; nlinarith
  have hcpos : 0 < cos (sideAngle m t) :=
    cos_pos_of_mem_Ioo ⟨by linarith [(sideAngle_mem ht).1], hend⟩
  have hstart : (m : ℝ) < 12 * t → 0 < sin (sideAngle m t) := fun h =>
    sin_pos_of_pos_of_lt_pi (by unfold sideAngle; nlinarith) (by linarith)
  rcases lt_or_gt_of_ne h3 with h4 | h4
  · have hneg : sin (4 * π * t + 2 * π / 3) < 0 := by
      rw [← sin_sub_two_pi]
      exact sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)
    have hlt : (polygonPolar t).1 < (polygonPolar (t + 1 / 3)).1 := by
      have hm3 : m ≤ 3 := Int.lt_add_one_iff.1 (hm ▸ Int.floor_lt.2 (by push_cast; linarith))
      rw [e, e']
      refine inv_strictAnti₀ ?_ ?_
      · exact add_pos_of_pos_of_nonneg (div_pos hcpos (by linarith [one_le_polygonRadius (m + 4)]))
          (div_nonneg hs (by linarith [one_le_polygonRadius (m + 4 + 1)]))
      · interval_cases m <;> norm_num [polygonRadius] at * <;>
          first | nlinarith [hcpos] | nlinarith [hstart (by linarith)]
    have hp := combination_pos hu (mul_pos hs3 (neg_pos.2 hneg)) (sub_pos.2 hlt)
    rw [show eightRadius (t + 1 / 3) = eightRadius t + -√3 * sin (4 * π * t + 2 * π / 3) by
      linarith] at h
    ring_nf at h hp
    linarith
  · have hpos : 0 < sin (4 * π * t + 2 * π / 3) := by
      rw [← sin_sub_two_pi]
      exact sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
    have hlt : (polygonPolar (t + 1 / 3)).1 < (polygonPolar t).1 := by
      have hm4 : 4 ≤ m := hm ▸ Int.le_floor.2 (by push_cast; linarith)
      rw [e, e']
      refine inv_strictAnti₀ ?_ ?_
      · exact add_pos_of_pos_of_nonneg (div_pos hcpos (by linarith [one_le_polygonRadius m]))
          (div_nonneg hs (by linarith [one_le_polygonRadius (m + 1)]))
      · interval_cases m <;> norm_num [polygonRadius] at * <;>
          first | nlinarith [hcpos] | nlinarith [hstart (by linarith)]
    have hp := combination_pos hu (mul_pos hs3 hpos) (sub_pos.2 hlt)
    rw [show eightRadius (t + 1 / 3) = eightRadius t + -√3 * sin (4 * π * t + 2 * π / 3) by
      linarith] at h
    ring_nf at h hp
    linarith

/-- At a tie the heights differ. -/
theorem morphPolar_tie {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (k : ℤ) :
    (morphPolar u ((3 * k + 5 : ℝ) / 12)).2 < (morphPolar u ((3 * k + 1 : ℝ) / 12)).2 := by
  have hs : 0 < sin (2 * π / 3) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hz : ∀ j : ℤ, (polygonPolar ((j : ℝ) / 12)).2 = polygonHeight j := fun j => by
    rw [polygonPolar_eq (m := j) ⟨le_rfl, by linarith⟩, sidePolar, (sideShare_ends j).1]
    ring
  have a : sin (8 * π * ((3 * k + 1 : ℝ) / 12)) = sin (2 * π / 3) := by
    rw [show 8 * π * ((3 * k + 1 : ℝ) / 12) = 2 * π / 3 + k * (2 * π) by ring,
      sin_add_int_mul_two_pi]
  have b : sin (8 * π * ((3 * k + 5 : ℝ) / 12)) = -sin (2 * π / 3) := by
    rw [show 8 * π * ((3 * k + 5 : ℝ) / 12) = -(2 * π / 3) + ((k + 2 : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, sin_add_int_mul_two_pi, sin_neg]
  have za : (polygonPolar ((3 * k + 1 : ℝ) / 12)).2 = 1 := by
    have := hz (1 + 3 * k)
    rw [polygonHeight_add_three_mul] at this
    push_cast at this
    rw [show (3 * k + 1 : ℝ) = 1 + 3 * k by ring, this]
    norm_num [polygonHeight]
  have zb : (polygonPolar ((3 * k + 5 : ℝ) / 12)).2 = -1 := by
    have := hz (5 + 3 * k)
    rw [polygonHeight_add_three_mul] at this
    push_cast at this
    rw [show (3 * k + 5 : ℝ) = 5 + 3 * k by ring, this]
    norm_num [polygonHeight]
  simp only [morphPolar, a, b, za, zb]
  nlinarith [combination_pos hu hs one_pos]

/-- Radius and height never agree with those a third of the time later. -/
theorem morphPolar_ne {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    morphPolar u (t + 1 / 3) ≠ morphPolar u t := by
  obtain ⟨j, h1, h2⟩ : ∃ j : ℤ, 1 / 12 ≤ t - j * (1 / 2) ∧ t - j * (1 / 2) < 7 / 12 :=
    ⟨⌊2 * t - 1 / 6⌋, by linarith [Int.floor_le (2 * t - 1 / 6)],
      by linarith [Int.lt_floor_add_one (2 * t - 1 / 6)]⟩
  have hper := (morphPolar_periodic u).int_mul j
  rw [← sub_add_cancel t (j * (1 / 2)), add_right_comm (t - (j : ℝ) * (1 / 2)), hper, hper]
  generalize t - (j : ℝ) * (1 / 2) = s at h1 h2
  intro h
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · have := morphPolar_tie hu 0
    norm_num at this h
    linarith [congrArg Prod.snd h]
  by_cases h4 : s = 4 / 12
  · subst h4
    have := morphPolar_tie hu 1
    norm_num at this h
    linarith [congrArg Prod.snd h]
  exact morphPolar_lt hu h1' h2 h4 (congrArg Prod.fst h)

/-- The interpolated curves are simple. -/
theorem morphCurve_eq_imp {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (h : morphCurve u s = morphCurve u t) : ∃ k : ℤ, s - t = k := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [morphCurve, axialPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  have hR : (morphPolar u s).1 = (morphPolar u t).1 := by
    refine (pow_left_inj₀ (by linarith [half_le_morphPolar hu s])
      (by linarith [half_le_morphPolar hu t]) two_ne_zero).1 ?_
    have := congrArg₂ (fun a b => a ^ 2 + b ^ 2) h0 h1
    linear_combination this - (morphPolar u s).1 ^ 2 * sin_sq_add_cos_sq (6 * π * s) +
      (morphPolar u t).1 ^ 2 * sin_sq_add_cos_sq (6 * π * t)
  rw [hR] at h0 h1
  have hne : (morphPolar u t).1 ≠ 0 := by linarith [half_le_morphPolar hu t]
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hne h0) (mul_left_cancel₀ hne h1))
  have hn' : 3 * (s - t) = n := mul_left_cancel₀ (mul_ne_zero two_ne_zero pi_ne_zero)
    (by linear_combination hn)
  have hper : ∀ (a : ℝ) (j : ℤ), morphPolar u (a + j) = morphPolar u a := fun a j => by
    have := (morphPolar_periodic u).int_mul (2 * j) a
    push_cast at this
    rwa [show (2 : ℝ) * j * (1 / 2) = j by ring] at this
  have hp : morphPolar u s = morphPolar u t := Prod.ext hR h2
  obtain ⟨q, rfl | rfl | rfl⟩ : ∃ q, n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 :=
    ⟨n / 3, by omega⟩ <;> push_cast at hn'
  · exact ⟨q, by linarith⟩
  · refine absurd hp ?_
    rw [show s = t + 1 / 3 + (q : ℝ) by linarith, hper]
    exact morphPolar_ne hu t
  · refine absurd hp.symm ?_
    rw [show t = s + 1 / 3 + ((-q - 1 : ℤ) : ℝ) by push_cast; linarith, hper]
    exact morphPolar_ne hu s

/-! ### Continuity and bounds -/

/-- The displacement of a point from the curve to the polygon. -/
def morphShift (t : ℝ) : Fin 3 → ℝ := morphCurve 1 t - morphCurve 0 t

/-- The motion is straight. -/
theorem morphCurve_eq (u t : ℝ) : morphCurve u t = morphCurve 0 t + u • morphShift t := by
  funext i
  fin_cases i <;> simp [morphShift, morphCurve, axialPoint, morphPolar] <;> ring

/-- On each side the polygon is smooth. -/
theorem contDiffOn_side (m : ℤ) :
    ContDiffOn ℝ 1 (fun t => axialPoint (sidePolar m t) t) (sideInterval m) := by
  have ha : ContDiff ℝ 1 (sideAngle m) := by unfold sideAngle; fun_prop
  have hD : ContDiffOn ℝ 1 (sideDensity m) (sideInterval m) :=
    ((ha.cos.div_const _).add (ha.sin.div_const _)).contDiffOn
  have hne : ∀ t ∈ sideInterval m, sideDensity m t ≠ 0 := fun t ht => (sideDensity_bounds ht).1.ne'
  have hS : ContDiffOn ℝ 1 (sideShare m) (sideInterval m) :=
    (ha.sin.div_const _).contDiffOn.div hD hne
  have hR := hD.inv hne
  have hZ : ContDiffOn ℝ 1 (fun t => (sidePolar m t).2) (sideInterval m) :=
    ((contDiffOn_const.sub hS).mul contDiffOn_const).add (hS.mul contDiffOn_const)
  have h6 : ContDiff ℝ 1 fun t : ℝ => 6 * π * t := by fun_prop
  refine contDiffOn_pi.2 fun i => ?_
  fin_cases i
  · exact hR.mul h6.cos.contDiffOn
  · exact hR.mul h6.sin.contDiffOn
  · exact hZ

/-- The curve in coordinates is smooth. -/
theorem contDiff_morphCurve_zero : ContDiff ℝ 1 (morphCurve 0) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [morphCurve, axialPoint, morphPolar, eightRadius] <;> fun_prop

/-- The polygon follows the formula of a side along it. -/
theorem morphCurve_one_eq {m : ℤ} {t : ℝ} (ht : t ∈ sideInterval m) :
    morphCurve 1 t = axialPoint (sidePolar m t) t := by
  simp [morphCurve, morphPolar, polygonPolar_eq ht]

/-- The displacement is Lipschitz. -/
theorem exists_lipschitzWith_morphShift : ∃ L : ℝ≥0, ∀ s t,
    ‖morphShift s - morphShift t‖ ≤ L * |s - t| := by
  have hside : ∀ m : ℤ, ∃ K : ℝ≥0, LipschitzOnWith K morphShift (sideInterval m) := fun m => by
    obtain ⟨K, hK⟩ := ((contDiffOn_side m).sub
      contDiff_morphCurve_zero.contDiffOn).exists_lipschitzOnWith (n := 1) one_ne_zero
        (convex_Icc _ _) isCompact_Icc
    refine ⟨K, fun a ha b hb => ?_⟩
    simpa [morphShift, morphCurve_one_eq ha, morphCurve_one_eq hb] using hK ha hb
  choose K hK using hside
  set L : ℝ≥0 := ∑ i ∈ Finset.range 12, K i
  have hper : Function.Periodic morphShift 1 := fun t => by
    simp [morphShift, morphCurve_periodic 1 t, morphCurve_periodic 0 t]
  have hall : ∀ (m : ℤ), ∀ x ∈ sideInterval m, ∀ y ∈ sideInterval m,
      ‖morphShift y - morphShift x‖ ≤ L * ‖y - x‖ := by
    intro m x hx y hy
    have key : ∀ z ∈ sideInterval m, z - ((m / 12 : ℤ) : ℝ) ∈ sideInterval ((m % 12).toNat : ℤ) ∧
        morphShift (z - ((m / 12 : ℤ) : ℝ)) = morphShift z := fun z hz => by
      obtain ⟨z1, z2⟩ := hz
      have he : (((m % 12).toNat : ℤ) : ℝ) = (m : ℝ) - 12 * ((m / 12 : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega), Int.emod_def]
        push_cast; ring
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [he]; linarith
      · rw [he]; linarith
      · simpa [sub_eq_add_neg] using (hper.int_mul (-(m / 12))) z
    obtain ⟨hx', ex⟩ := key x hx
    obtain ⟨hy', ey⟩ := key y hy
    have hle := (hK ((m % 12).toNat : ℤ)).norm_sub_le hy' hx'
    rw [ex, ey, sub_sub_sub_cancel_right] at hle
    refine hle.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact_mod_cast Finset.single_le_sum (f := fun i : ℕ => K i) (fun _ _ => bot_le)
      (Finset.mem_range.2 (by omega : (m % 12).toNat < 12))
  refine ⟨L, fun s t => ?_⟩
  have := norm_sub_le_of_eventually_le (L := (L : ℝ)) convex_univ (f := morphShift)
    (fun x _ => ?_) (mem_univ t) (mem_univ s)
  · simpa [Real.norm_eq_abs] using this
  rw [nhdsWithin_univ]
  set m : ℤ := ⌊12 * x⌋
  obtain ⟨hx1, hx2⟩ := mem_sideInterval_floor x
  have hx2' : x < ((m : ℝ) + 1) / 12 := by linarith [Int.lt_floor_add_one (12 * x)]
  rcases eq_or_lt_of_le hx1 with he | hlt
  · filter_upwards [Ioo_mem_nhds (show ((m : ℝ) - 1) / 12 < x by linarith) hx2'] with y hy
    rcases le_total x y with hxy | hxy
    · exact hall m x ⟨hx1, hx2⟩ y ⟨hx1.trans hxy, hy.2.le⟩
    · refine hall (m - 1) x ⟨?_, ?_⟩ y ⟨?_, ?_⟩ <;> push_cast <;> linarith [hy.1]
  · filter_upwards [Ioo_mem_nhds hlt hx2'] with y hy
    exact hall m x ⟨hx1, hx2⟩ y ⟨hy.1.le, hy.2.le⟩

/-- The displacement is continuous. -/
theorem continuous_morphShift : Continuous morphShift := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_morphShift
  exact (LipschitzWith.of_dist_le_mul (K := L) fun s t => by
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]; exact hL s t).continuous

/-- Nearby times give points at comparable distance. -/
theorem three_mul_abs_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s t : ℝ} (h : |s - t| ≤ 1 / 12) :
    3 * |s - t| ≤ ‖morphCurve u s - morphCurve u t‖ := by
  set Δ := morphCurve u s - morphCurve u t with hΔ
  set R := (morphPolar u s).1
  set R' := (morphPolar u t).1
  have hR : 1 / 2 ≤ R := half_le_morphPolar hu s
  have hR' : 1 / 2 ≤ R' := half_le_morphPolar hu t
  have e : R * R' * sin (6 * π * s - 6 * π * t) =
      Δ 1 * (R' * cos (6 * π * t)) - Δ 0 * (R' * sin (6 * π * t)) := by
    simp only [hΔ, sin_sub, Pi.sub_apply, morphCurve, axialPoint, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hb : ∀ (i : Fin 3) (c : ℝ), |c| ≤ 1 → |Δ i * (R' * c)| ≤ R' * ‖Δ‖ := fun i c hc => by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ R')]
    calc |Δ i| * (R' * |c|) ≤ ‖Δ‖ * (R' * 1) := mul_le_mul
          (Real.norm_eq_abs (Δ i) ▸ norm_le_pi_norm Δ i)
          (mul_le_mul_of_nonneg_left hc (by linarith))
          (mul_nonneg (by linarith) (abs_nonneg c)) (norm_nonneg Δ)
      _ = R' * ‖Δ‖ := by ring
  have h1 : R * |sin (6 * π * s - 6 * π * t)| ≤ 2 * ‖Δ‖ := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < R' by linarith)
    calc R' * (R * |sin (6 * π * s - 6 * π * t)|) = |R * R' * sin (6 * π * s - 6 * π * t)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ R),
            abs_of_nonneg (by linarith : 0 ≤ R')]
          ring
      _ ≤ R' * (2 * ‖Δ‖) := by
          rw [e]
          refine (abs_sub _ _).trans ?_
          linarith [hb 1 _ (abs_cos_le_one (6 * π * t)), hb 0 _ (abs_sin_le_one (6 * π * t))]
  have habs : |6 * π * s - 6 * π * t| = 6 * π * |s - t| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6 * π)]
  have h2 := mul_abs_le_abs_sin (x := 6 * π * s - 6 * π * t)
    (by rw [habs]; nlinarith [Real.pi_pos])
  rw [habs, show 2 / π * (6 * π * |s - t|) = 12 * |s - t| by field_simp; ring] at h2
  nlinarith [abs_nonneg (sin (6 * π * s - 6 * π * t))]

/-- The relative displacement is bounded by the distance at every time. -/
theorem exists_shift_bound : ∃ L : ℝ≥0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t,
    ‖morphShift s - morphShift t‖ ≤ L * ‖morphCurve u s - morphCurve u t‖ := by
  obtain ⟨L₀, hL₀⟩ := exists_lipschitzWith_morphShift
  have hper : Function.Periodic morphShift 1 := fun t => by
    simp [morphShift, morphCurve_periodic 1 t, morphCurve_periodic 0 t]
  let F : ℝ × ℝ × ℝ → ℝ := fun q => ‖morphCurve q.1 (q.2.1 + q.2.2) - morphCurve q.1 q.2.1‖
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (1 / 12 : ℝ) (11 / 12)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hF : Continuous F := by
    have hc0 := contDiff_morphCurve_zero.continuous
    have hd := continuous_morphShift
    have : F = fun q => ‖(morphCurve 0 (q.2.1 + q.2.2) + q.1 • morphShift (q.2.1 + q.2.2)) -
        (morphCurve 0 q.2.1 + q.1 • morphShift q.2.1)‖ :=
      funext fun q => by simp only [F, ← morphCurve_eq]
    rw [this]
    fun_prop
  obtain ⟨q₀, hq₀, hmin⟩ := hK.exists_isMinOn
    ⟨(0, 0, 1 / 2), by norm_num⟩ hF.continuousOn
  have hpos : 0 < F q₀ := by
    obtain ⟨hu, -, hd⟩ := hq₀
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    obtain ⟨k, hk⟩ := morphCurve_eq_imp hu h
    rw [add_sub_cancel_left] at hk
    rw [hk] at hd
    obtain ⟨h1, h2⟩ := hd
    have h1' : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
    have h2' : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    omega
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_morphShift.continuousOn
  have hM' : ∀ t, ‖morphShift t‖ ≤ M := fun t => by
    rw [show morphShift t = morphShift (Int.fract t) by
      have := hper.int_mul (-⌊t⌋) t
      rwa [mul_one, Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor, eq_comm] at this]
    exact hM _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  refine ⟨L₀ + Real.toNNReal (2 * M / F q₀), fun u hu s t => ?_⟩
  rw [NNReal.coe_add, add_mul]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
  have hnn := norm_nonneg (morphCurve u s - morphCurve u t)
  set d := Int.fract (s - t)
  set j : ℤ := ⌊s - t⌋
  have hs : ∀ k : ℤ, morphShift (s - k) = morphShift s ∧ morphCurve u (s - k) = morphCurve u s :=
    fun k => ⟨by simpa [sub_eq_add_neg] using hper.int_mul (-k) s,
      by simpa [sub_eq_add_neg] using (morphCurve_periodic u).int_mul (-k) s⟩
  have near : ∀ k : ℤ, |s - k - t| ≤ 1 / 12 →
      ‖morphShift s - morphShift t‖ ≤ L₀ * ‖morphCurve u s - morphCurve u t‖ := fun k hk => by
    have h3 := three_mul_abs_le hu hk
    have h4 := hL₀ (s - k) t
    rw [(hs k).1] at h4
    rw [(hs k).2] at h3
    exact h4.trans (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (s - k - t)]) L₀.2)
  have hd0 : s - j - t = d := by simp only [d, j, Int.fract]; ring
  rcases le_or_gt d (1 / 12) with h1 | h1
  · refine le_add_of_le_of_nonneg (near j ?_) (by positivity)
    rw [hd0, abs_of_nonneg (Int.fract_nonneg _)]
    exact h1
  rcases le_or_gt (11 / 12) d with h2 | h2
  · refine le_add_of_le_of_nonneg (near (j + 1) ?_) (by positivity)
    have := Int.fract_lt_one (s - t)
    push_cast
    rw [show s - ((j : ℝ) + 1) - t = d - 1 by linarith, abs_of_nonpos (by linarith)]
    linarith
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have hper' := morphCurve_periodic u
    have hFle : F q₀ ≤ ‖morphCurve u s - morphCurve u t‖ := by
      have hmem : (u, Int.fract t, d) ∈
          Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (1 / 12 : ℝ) (11 / 12) :=
        ⟨hu, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, h1.le, h2.le⟩
      refine (hmin hmem).trans (le_of_eq ?_)
      have a1 : morphCurve u (Int.fract t) = morphCurve u t := by
        have := hper'.int_mul (-⌊t⌋) t
        rwa [mul_one, Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at this
      have a2 : morphCurve u (Int.fract t + d) = morphCurve u s := by
        have := hper'.int_mul (-(⌊t⌋ + j)) s
        rw [show s + ((-(⌊t⌋ + j) : ℤ) : ℝ) * 1 = Int.fract t + d by
          simp only [d, j, Int.fract]; push_cast; ring] at this
        exact this
      simp only [F, a1, a2]
    rw [Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hpos]
    have := (norm_sub_le (morphShift s) (morphShift t)).trans (add_le_add (hM' s) (hM' t))
    nlinarith

/-! ### The homeomorphism -/

/-- The points of the polygon. -/
def polygonPoints : Set (Fin 3 → ℝ) :=
  ⋃ m ∈ Finset.range 12, segment ℝ (polygonVertex m) (polygonVertex (m + 1))

/-- Along a side the polygon is affine in the share of the later vertex. -/
theorem morphCurve_one_eq_lineMap {m : ℤ} {t : ℝ} (ht : t ∈ sideInterval m) :
    morphCurve 1 t = (1 - sideShare m t) • polygonVertex m +
      sideShare m t • polygonVertex (m + 1) := by
  have hD := (sideDensity_bounds ht).1.ne'
  have r0 : polygonRadius m ≠ 0 := by linarith [one_le_polygonRadius m]
  have r1 : polygonRadius (m + 1) ≠ 0 := by linarith [one_le_polygonRadius (m + 1)]
  have hθ : 6 * π * t = sideAngle m t + m * (π / 2) := by unfold sideAngle; ring
  have hq : ((m : ℝ) + 1) * (π / 2) = m * (π / 2) + π / 2 := by ring
  have hc : 1 - sideShare m t = cos (sideAngle m t) / polygonRadius m / sideDensity m t := by
    rw [sideShare, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD, sideDensity]
    ring
  rw [morphCurve_one_eq ht]
  funext i
  fin_cases i <;>
    simp [axialPoint, polygonVertex, sidePolar, Int.cast_add, Int.cast_one, hθ, hq, cos_add,
      sin_add, hc]
  all_goals simp only [sideShare]; field_simp; ring

/-- The polygon traced out is the union of its sides. -/
theorem range_morphCurve_one : range (morphCurve 1) = polygonPoints := by
  have hcont : ∀ m : ℤ, ContinuousOn (sideShare m) (sideInterval m) := fun m => by
    unfold sideShare sideDensity sideAngle
    exact ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun t ht => (sideDensity_bounds ht).1.ne'
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    have hfr : morphCurve 1 (Int.fract t) = morphCurve 1 t := by
      have := (morphCurve_periodic 1).int_mul (-⌊t⌋) t
      rwa [mul_one, Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at this
    set x := Int.fract t
    obtain ⟨hc, hs, -⟩ := sideAngle_trig (mem_sideInterval_floor x)
    have hD := (sideDensity_bounds (mem_sideInterval_floor x)).1
    have hm0 : 0 ≤ ⌊12 * x⌋ := Int.floor_nonneg.2 (by linarith [Int.fract_nonneg t])
    have hm : ⌊12 * x⌋ < 12 := Int.floor_lt.2 (by push_cast; linarith [Int.fract_lt_one t])
    simp only [polygonPoints, mem_iUnion]
    refine ⟨⌊12 * x⌋.toNat, Finset.mem_range.2 (by omega), ?_⟩
    rw [Int.toNat_of_nonneg hm0, ← hfr, morphCurve_one_eq_lineMap (mem_sideInterval_floor x)]
    refine ⟨_, _, ?_, ?_, sub_add_cancel 1 _, rfl⟩
    · rw [sub_nonneg, sideShare, div_le_one hD, sideDensity]
      exact le_add_of_nonneg_left (div_nonneg hc (by linarith [one_le_polygonRadius ⌊12 * x⌋]))
    · exact div_nonneg (div_nonneg hs (by linarith [one_le_polygonRadius (⌊12 * x⌋ + 1)])) hD.le
  · simp only [polygonPoints, iUnion_subset_iff]
    rintro m - x ⟨a, b, ha, hb, hab, rfl⟩
    have hle : ((m : ℤ) : ℝ) / 12 ≤ (((m : ℤ) : ℝ) + 1) / 12 := by linarith
    obtain ⟨e0, e1, -, -⟩ := sideShare_ends (m : ℤ)
    obtain ⟨t, ht, htb⟩ := intermediate_value_Icc hle (hcont m)
      (show b ∈ Icc (sideShare (m : ℤ) _) (sideShare (m : ℤ) _) by
        rw [e0, e1]; exact ⟨hb, by linarith⟩)
    exact ⟨t, by rw [morphCurve_one_eq_lineMap ht, htb, show a = 1 - b by linarith]⟩

/-- The image of the figure eight is the range of the curve. -/
theorem image_eightKnot :
    eightKnot.image = (WithLp.toLp 2) '' range (morphCurve 0) := by
  rw [← range_comp]
  ext x
  simp only [Link.image, mem_iUnion, mem_range, Function.comp_apply]
  constructor
  · rintro ⟨-, t, rfl⟩
    exact ⟨t, by simp [morphCurve, axialPoint, morphPolar, eightKnot, eightCurve]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨⟨0, Nat.zero_lt_one⟩, t,
      by simp [morphCurve, axialPoint, morphPolar, eightKnot, eightCurve]⟩

/-- A homeomorphism of space carries the figure eight to the polygon. -/
theorem exists_homeomorph_polygonPoints :
    ∃ Θ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      Θ '' eightKnot.image = WithLp.toLp 2 '' polygonPoints := by
  obtain ⟨L, hL⟩ := exists_shift_bound
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_straightMotion (morphCurve 0) morphShift (L := L)
    fun u hu s t => by rw [← morphCurve_eq, ← morphCurve_eq]; exact hL u hu s t
  refine ⟨((PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).trans Φ).trans
    (PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).symm, ?_⟩
  rw [image_eightKnot, ← range_morphCurve_one, ← range_comp, ← range_comp, ← range_comp]
  congr 1
  funext t
  simp [hΦ, morphShift, PiLp.homeomorph]

end Canon.KnotExample
