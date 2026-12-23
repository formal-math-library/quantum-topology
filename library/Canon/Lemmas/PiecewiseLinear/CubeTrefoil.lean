/-
A polygonal trefoil on the boundary of the cube and its knottedness.
-/
import Canon.Lemmas.PiecewiseLinear.PolygonImage
import Canon.Lemmas.Knot.SphereTrefoil
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A knotted polygon on the boundary of the cube

The boundary of the cube `[-1, 1]⁴ = [-1, 1]² × [-1, 1]²` contains the torus of the points both of
whose halves lie on the boundary of the square `[-1, 1]²`.  The point
`(squareWave u, squareWave (u - 2))` runs once around the boundary of the square, at constant
speed, while `u` runs through a period `8` of the square wave.  So the curve
`t ↦ (squareWave (2 t), squareWave (2 t - 2), squareWave (3 t), squareWave (3 t - 2))` lies on the
torus and runs twice around the first square and three times around the second; it is a closed
polygon with twenty vertices.

The radial map `Knot.squareToDisc` of the plane carries every square `max (|a|, |b|) = ρ` onto the
round circle of radius `ρ`, the point with the parameter `u` going to the point with the angle
`π u / 4`.  The product of two copies of it induces a homeomorphism of the round `3`-sphere that
carries the subset over the polygon onto the trefoil curve `s ↦ (s², s³) / √2` of
`Knot.SphereTrefoil.curve`, which is knotted.

## Main results

* `Knot.isPolygonal_range_cubeTrefoilCurve`: the trefoil curve `Knot.cubeTrefoilCurve` runs
  through a polygonal knot, which lies on the boundary of the cube
  (`Knot.range_cubeTrefoilCurve_subset_sphere`).
* `Knot.image_cubeToRoundHomeomorph_cubeTrefoil`: a homeomorphism of the round sphere carries the
  subset over this polygon onto the trefoil curve `Knot.SphereTrefoil.curve`.
* `Knot.not_exists_homeomorph_image_cubeTrefoil`: no homeomorphism of the sphere carries the
  subset over the polygon onto the great circle `x₂ = x₃ = 0`.
-/

open Set Metric

namespace Knot

/-! ### The square wave -/

/-- The square wave of period `8`: it is `1` on `[-1, 1]`, falls linearly to `-1` on `[1, 3]`, is
`-1` on `[3, 5]` and rises linearly to `1` on `[5, 7]`. -/
noncomputable def squareWave (u : ℝ) : ℝ :=
  max (-1) (min 1 (|8 * Int.fract (u / 8) - 4| - 2))

/-- The square wave has period `8`. -/
theorem squareWave_add_int_mul (u : ℝ) (n : ℤ) : squareWave (u + 8 * n) = squareWave u := by
  have h : (u + 8 * n) / 8 = u / 8 + n := by ring
  rw [squareWave, h, Int.fract_add_intCast, squareWave]

/-- On the period `[8 k - 1, 8 k + 7]` the square wave is `|u - 8 k - 4| - 2` cut off at `-1` and
at `1`. -/
theorem squareWave_of_mem {u : ℝ} (k : ℤ) (h1 : 8 * (k : ℝ) - 1 ≤ u) (h2 : u ≤ 8 * k + 7) :
    squareWave u = max (-1) (min 1 (|u - 8 * k - 4| - 2)) := by
  rcases lt_or_ge u (8 * k) with h | h
  · have hfl : ⌊u / 8⌋ = k - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hfr : Int.fract (u / 8) = u / 8 - (k - 1) := by
      rw [← Int.self_sub_floor, hfl]
      push_cast
      ring
    have e : 8 * (u / 8 - ((k : ℝ) - 1)) - 4 = u - 8 * k + 4 := by ring
    rw [squareWave, hfr, e, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
      min_eq_left (by linarith), min_eq_left (by linarith)]
  · have hfl : ⌊u / 8⌋ = k := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    have hfr : Int.fract (u / 8) = u / 8 - k := by
      rw [← Int.self_sub_floor, hfl]
    rw [squareWave, hfr]
    congr 3
    ring_nf

/-- On `[8 k - 1, 8 k + 1]` the square wave is `1`. -/
theorem squareWave_of_mem_zero {u : ℝ} (k : ℤ) (h1 : 8 * (k : ℝ) - 1 ≤ u) (h2 : u ≤ 8 * k + 1) :
    squareWave u = 1 := by
  rw [squareWave_of_mem k h1 (by linarith), abs_of_nonpos (by linarith),
    min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- On `[8 k + 1, 8 k + 3]` the square wave is `2 + 8 k - u`. -/
theorem squareWave_of_mem_one {u : ℝ} (k : ℤ) (h1 : 8 * (k : ℝ) + 1 ≤ u) (h2 : u ≤ 8 * k + 3) :
    squareWave u = 2 + 8 * k - u := by
  rw [squareWave_of_mem k (by linarith) (by linarith), abs_of_nonpos (by linarith),
    min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- On `[8 k + 3, 8 k + 5]` the square wave is `-1`. -/
theorem squareWave_of_mem_two {u : ℝ} (k : ℤ) (h1 : 8 * (k : ℝ) + 3 ≤ u) (h2 : u ≤ 8 * k + 5) :
    squareWave u = -1 := by
  rcases abs_cases (u - 8 * k - 4) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rw [squareWave_of_mem k (by linarith) (by linarith), h, min_eq_right (by linarith),
      max_eq_left (by linarith)]

/-- On `[8 k + 5, 8 k + 7]` the square wave is `u - 8 k - 6`. -/
theorem squareWave_of_mem_three {u : ℝ} (k : ℤ) (h1 : 8 * (k : ℝ) + 5 ≤ u) (h2 : u ≤ 8 * k + 7) :
    squareWave u = u - 8 * k - 6 := by
  rw [squareWave_of_mem k (by linarith) h2, abs_of_nonneg (by linarith),
    min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- The four pieces of the square wave and of its shift by `2`. -/
theorem squareWave_cases (u : ℝ) : ∃ (k : ℤ) (w : ℝ), u = w + 8 * k ∧
    ((-1 ≤ w ∧ w ≤ 1 ∧ squareWave u = 1 ∧ squareWave (u - 2) = w) ∨
      (1 ≤ w ∧ w ≤ 3 ∧ squareWave u = 2 - w ∧ squareWave (u - 2) = 1) ∨
      (3 ≤ w ∧ w ≤ 5 ∧ squareWave u = -1 ∧ squareWave (u - 2) = 4 - w) ∨
      (5 ≤ w ∧ w ≤ 7 ∧ squareWave u = w - 6 ∧ squareWave (u - 2) = -1)) := by
  set k : ℤ := ⌊(u + 1) / 8⌋ with hk
  have hk1 : (k : ℝ) ≤ (u + 1) / 8 := Int.floor_le _
  have hk2 : (u + 1) / 8 < k + 1 := Int.lt_floor_add_one _
  refine ⟨k, u - 8 * k, by ring, ?_⟩
  by_cases c1 : u - 8 * k ≤ 1
  · refine Or.inl ⟨by linarith, c1, squareWave_of_mem_zero k (by linarith) (by linarith), ?_⟩
    rw [squareWave_of_mem_three (k - 1) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    ring
  by_cases c2 : u - 8 * k ≤ 3
  · refine Or.inr (Or.inl ⟨by linarith, c2, ?_,
      squareWave_of_mem_zero k (by linarith) (by linarith)⟩)
    rw [squareWave_of_mem_one k (by linarith) (by linarith)]
    ring
  by_cases c3 : u - 8 * k ≤ 5
  · refine Or.inr (Or.inr (Or.inl ⟨by linarith, c3,
      squareWave_of_mem_two k (by linarith) (by linarith), ?_⟩))
    rw [squareWave_of_mem_one k (by linarith) (by linarith)]
    ring
  · refine Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, ?_,
      squareWave_of_mem_two k (by linarith) (by linarith)⟩))
    rw [squareWave_of_mem_three k (by linarith) (by linarith)]

/-- The point `(squareWave u, squareWave (u - 2))` lies on the boundary of the square
`[-1, 1]²`. -/
theorem max_abs_squareWave (u : ℝ) : max |squareWave u| |squareWave (u - 2)| = 1 := by
  obtain ⟨k, w, -, h | h | h | h⟩ := squareWave_cases u
  · obtain ⟨h1, h2, e1, e2⟩ := h
    rw [e1, e2, abs_one, max_eq_left (abs_le.2 ⟨h1, h2⟩)]
  · obtain ⟨h1, h2, e1, e2⟩ := h
    rw [e1, e2, abs_one, max_eq_right (abs_le.2 ⟨by linarith, by linarith⟩)]
  · obtain ⟨h1, h2, e1, e2⟩ := h
    rw [e1, e2, abs_neg, abs_one, max_eq_left (abs_le.2 ⟨by linarith, by linarith⟩)]
  · obtain ⟨h1, h2, e1, e2⟩ := h
    rw [e1, e2, abs_neg, abs_one, max_eq_right (abs_le.2 ⟨by linarith, by linarith⟩)]

/-- Every point of the boundary of the square `[-1, 1]²` is
`(squareWave u, squareWave (u - 2))` for some `u`. -/
theorem exists_squareWave_eq {a b : ℝ} (h : max |a| |b| = 1) :
    ∃ u, squareWave u = a ∧ squareWave (u - 2) = b := by
  have ha : |a| ≤ 1 := h ▸ le_max_left _ _
  have hb : |b| ≤ 1 := h ▸ le_max_right _ _
  rw [abs_le] at ha hb
  have h1 : |a| = 1 ∨ |b| = 1 := by
    rcases max_choice |a| |b| with h' | h'
    · exact Or.inl (h' ▸ h)
    · exact Or.inr (h' ▸ h)
  rcases h1 with h1 | h1
  · rcases (abs_eq (by norm_num)).1 h1 with rfl | rfl
    · refine ⟨b, squareWave_of_mem_zero 0 (by norm_num; linarith) (by norm_num; linarith), ?_⟩
      rw [squareWave_of_mem_three (-1) (by norm_num; linarith) (by norm_num; linarith)]
      push_cast
      ring
    · refine ⟨4 - b, squareWave_of_mem_two 0 (by norm_num; linarith) (by norm_num; linarith), ?_⟩
      rw [squareWave_of_mem_one 0 (by norm_num; linarith) (by norm_num; linarith)]
      push_cast
      ring
  · rcases (abs_eq (by norm_num)).1 h1 with rfl | rfl
    · refine ⟨2 - a, ?_, squareWave_of_mem_zero 0 (by norm_num; linarith) (by norm_num; linarith)⟩
      rw [squareWave_of_mem_one 0 (by norm_num; linarith) (by norm_num; linarith)]
      push_cast
      ring
    · refine ⟨a + 6, ?_, squareWave_of_mem_two 0 (by norm_num; linarith) (by norm_num; linarith)⟩
      rw [squareWave_of_mem_three 0 (by norm_num; linarith) (by norm_num; linarith)]
      push_cast
      ring

/-- Between two consecutive odd integers the square wave is affine. -/
theorem exists_squareWave_eq_affine (m : ℤ) :
    ∃ α β : ℝ, ∀ u ∈ Icc (2 * (m : ℝ) - 1) (2 * m + 1), squareWave u = α * u + β := by
  have hm : (m : ℝ) = 4 * ((m / 4 : ℤ) : ℝ) + ((m % 4 : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_add_emod m 4).symm
  have h4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> rw [h] at hm <;> push_cast at hm
  · exact ⟨0, 1, fun u hu => by
      rw [squareWave_of_mem_zero (m / 4) (by linarith [hu.1]) (by linarith [hu.2])]; ring⟩
  · exact ⟨-1, 2 + 8 * ((m / 4 : ℤ) : ℝ), fun u hu => by
      rw [squareWave_of_mem_one (m / 4) (by linarith [hu.1]) (by linarith [hu.2])]; ring⟩
  · exact ⟨0, -1, fun u hu => by
      rw [squareWave_of_mem_two (m / 4) (by linarith [hu.1]) (by linarith [hu.2])]; ring⟩
  · exact ⟨1, -(8 * ((m / 4 : ℤ) : ℝ)) - 6, fun u hu => by
      rw [squareWave_of_mem_three (m / 4) (by linarith [hu.1]) (by linarith [hu.2])]; ring⟩

/-- The map `(a, b) ↦ √2 (sin (π a / 4) cos (π b / 4), cos (π a / 4) sin (π b / 4))` carries the
point `(squareWave u, squareWave (u - 2))` of the boundary of the square to the point of the unit
circle with the angle `π u / 4`. -/
theorem squareWave_trig (u : ℝ) :
    √2 * Real.sin (Real.pi * squareWave u / 4) * Real.cos (Real.pi * squareWave (u - 2) / 4) =
        Real.cos (Real.pi * u / 4) ∧
      √2 * Real.cos (Real.pi * squareWave u / 4) * Real.sin (Real.pi * squareWave (u - 2) / 4) =
        Real.sin (Real.pi * u / 4) := by
  have hs : √2 * (√2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]
    norm_num
  obtain ⟨k, w, hu, h⟩ := squareWave_cases u
  have hang : Real.pi * u / 4 = Real.pi * w / 4 + k * (2 * Real.pi) := by
    rw [hu]
    ring
  rw [hang, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  rcases h with ⟨-, -, e1, e2⟩ | ⟨-, -, e1, e2⟩ | ⟨-, -, e1, e2⟩ | ⟨-, -, e1, e2⟩
  · rw [e1, e2, mul_one, Real.sin_pi_div_four, Real.cos_pi_div_four]
    exact ⟨by linear_combination Real.cos (Real.pi * w / 4) * hs,
      by linear_combination Real.sin (Real.pi * w / 4) * hs⟩
  · have e3 : Real.pi * (2 - w) / 4 = Real.pi / 2 - Real.pi * w / 4 := by ring
    rw [e1, e2, mul_one, e3, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    exact ⟨by linear_combination Real.cos (Real.pi * w / 4) * hs,
      by linear_combination Real.sin (Real.pi * w / 4) * hs⟩
  · have e3 : Real.pi * (4 - w) / 4 = Real.pi - Real.pi * w / 4 := by ring
    have e4 : Real.pi * -1 / 4 = -(Real.pi / 4) := by ring
    rw [e1, e2, e3, e4, Real.sin_neg, Real.cos_neg, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    exact ⟨by linear_combination Real.cos (Real.pi * w / 4) * hs,
      by linear_combination Real.sin (Real.pi * w / 4) * hs⟩
  · have e3 : Real.pi * (w - 6) / 4 = Real.pi * w / 4 + Real.pi / 2 - 2 * Real.pi := by ring
    have e4 : Real.pi * -1 / 4 = -(Real.pi / 4) := by ring
    rw [e1, e2, e3, e4, Real.sin_neg, Real.cos_neg, Real.sin_sub_two_pi, Real.cos_sub_two_pi,
      Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_pi_div_four,
      Real.cos_pi_div_four]
    exact ⟨by linear_combination Real.cos (Real.pi * w / 4) * hs,
      by linear_combination Real.sin (Real.pi * w / 4) * hs⟩

/-- Two real numbers `u`, `v` for which the angles `π u / 4` and `π v / 4` have the same cosine
and the same sine differ by a multiple of `8`. -/
theorem exists_int_eq_add_eight_mul_of_cos_eq_of_sin_eq {u v : ℝ}
    (hc : Real.cos (Real.pi * u / 4) = Real.cos (Real.pi * v / 4))
    (hs : Real.sin (Real.pi * u / 4) = Real.sin (Real.pi * v / 4)) : ∃ n : ℤ, u = v + 8 * n := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  refine ⟨n, ?_⟩
  have hpi := Real.pi_pos
  have : Real.pi * (u - v - 8 * n) = 0 := by linear_combination 4 * hn
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hpi.ne'
  · linarith

/-- The point `(squareWave u, squareWave (u - 2))` determines `u` up to a multiple of `8`. -/
theorem exists_int_of_squareWave_eq {u v : ℝ} (h1 : squareWave u = squareWave v)
    (h2 : squareWave (u - 2) = squareWave (v - 2)) : ∃ n : ℤ, u = v + 8 * n := by
  apply exists_int_eq_add_eight_mul_of_cos_eq_of_sin_eq
  · rw [← (squareWave_trig u).1, ← (squareWave_trig v).1, h1, h2]
  · rw [← (squareWave_trig u).2, ← (squareWave_trig v).2, h1, h2]

/-! ### The trefoil curve on the boundary of the cube -/

/-- The trefoil curve on the boundary of the cube `[-1, 1]⁴`: while the point
`(squareWave u, squareWave (u - 2))` runs once around the boundary of the square, the curve runs
twice around the boundary of the first square factor and three times around that of the
second. -/
noncomputable def cubeTrefoilCurve (t : ℝ) : Fin 4 → ℝ :=
  ![squareWave (2 * t), squareWave (2 * t - 2), squareWave (3 * t), squareWave (3 * t - 2)]

/-- The trefoil curve on the boundary of the cube has period `8`. -/
theorem cubeTrefoilCurve_add_int_mul (t : ℝ) (n : ℤ) :
    cubeTrefoilCurve (t + 8 * n) = cubeTrefoilCurve t := by
  have e1 : 2 * (t + 8 * n) = 2 * t + 8 * ((2 * n : ℤ) : ℝ) := by push_cast; ring
  have e2 : 2 * (t + 8 * n) - 2 = 2 * t - 2 + 8 * ((2 * n : ℤ) : ℝ) := by push_cast; ring
  have e3 : 3 * (t + 8 * n) = 3 * t + 8 * ((3 * n : ℤ) : ℝ) := by push_cast; ring
  have e4 : 3 * (t + 8 * n) - 2 = 3 * t - 2 + 8 * ((3 * n : ℤ) : ℝ) := by push_cast; ring
  simp only [cubeTrefoilCurve]
  rw [e2, e4, e1, e3, squareWave_add_int_mul, squareWave_add_int_mul, squareWave_add_int_mul,
    squareWave_add_int_mul]

/-- The trefoil curve runs on the boundary of the cube. -/
theorem norm_cubeTrefoilCurve (t : ℝ) : ‖cubeTrefoilCurve t‖ = 1 := by
  rw [← max_abs_eq_norm]
  show max (max |squareWave (2 * t)| |squareWave (2 * t - 2)|)
    (max |squareWave (3 * t)| |squareWave (3 * t - 2)|) = 1
  rw [max_abs_squareWave, max_abs_squareWave, max_self]

/-- Within a period the trefoil curve on the boundary of the cube passes through no point
twice. -/
theorem injOn_cubeTrefoilCurve (a : ℝ) : InjOn cubeTrefoilCurve (Ico a (a + 8)) := by
  intro t ht t' ht' h
  have h0 : squareWave (2 * t) = squareWave (2 * t') := congrFun h 0
  have h1 : squareWave (2 * t - 2) = squareWave (2 * t' - 2) := congrFun h 1
  have h2 : squareWave (3 * t) = squareWave (3 * t') := congrFun h 2
  have h3 : squareWave (3 * t - 2) = squareWave (3 * t' - 2) := congrFun h 3
  obtain ⟨n, hn⟩ := exists_int_of_squareWave_eq h0 h1
  obtain ⟨m, hm⟩ := exists_int_of_squareWave_eq h2 h3
  have hmn : ((m - n : ℤ) : ℝ) = (t - t') / 8 := by
    push_cast
    linarith
  have hlt : |((m - n : ℤ) : ℝ)| < 1 := by
    rw [hmn, abs_lt]
    constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
  have h0' : m - n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  rw [h0'] at hmn
  push_cast at hmn
  linarith

/-- On an interval on which neither `2 t` nor `3 t` passes an odd integer the trefoil curve is
affine. -/
theorem exists_cubeTrefoilCurve_eq_affine {a b : ℝ} (m₁ m₂ : ℤ)
    (h1 : 2 * (m₁ : ℝ) - 1 ≤ 2 * a) (h2 : 2 * b ≤ 2 * m₁ + 1)
    (h3 : 2 * (m₂ : ℝ) - 1 ≤ 3 * a) (h4 : 3 * b ≤ 2 * m₂ + 1) :
    ∃ A B : Fin 4 → ℝ, ∀ t ∈ Icc a b, cubeTrefoilCurve t = AffineMap.lineMap B (A + B) t := by
  obtain ⟨α₁, β₁, e1⟩ := exists_squareWave_eq_affine m₁
  obtain ⟨α₂, β₂, e2⟩ := exists_squareWave_eq_affine (m₁ - 1)
  obtain ⟨α₃, β₃, e3⟩ := exists_squareWave_eq_affine m₂
  obtain ⟨α₄, β₄, e4⟩ := exists_squareWave_eq_affine (m₂ - 1)
  push_cast at e2 e4
  refine ⟨![2 * α₁, 2 * α₂, 3 * α₃, 3 * α₄], ![β₁, β₂ - 2 * α₂, β₃, β₄ - 2 * α₄],
    fun t ht => ?_⟩
  have f1 := e1 (2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have f2 := e2 (2 * t - 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have f3 := e3 (3 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have f4 := e4 (3 * t - 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  funext i
  fin_cases i <;> simp [cubeTrefoilCurve, AffineMap.lineMap_apply, f1, f2, f3, f4] <;> ring

/-- On an interval on which neither `2 t` nor `3 t` passes an odd integer the trefoil curve runs
through a straight segment. -/
theorem image_cubeTrefoilCurve_Icc {a b : ℝ} (hab : a ≤ b) (m₁ m₂ : ℤ)
    (h1 : 2 * (m₁ : ℝ) - 1 ≤ 2 * a) (h2 : 2 * b ≤ 2 * m₁ + 1)
    (h3 : 2 * (m₂ : ℝ) - 1 ≤ 3 * a) (h4 : 3 * b ≤ 2 * m₂ + 1) :
    cubeTrefoilCurve '' Icc a b = segment ℝ (cubeTrefoilCurve a) (cubeTrefoilCurve b) := by
  obtain ⟨A, B, hAB⟩ := exists_cubeTrefoilCurve_eq_affine m₁ m₂ h1 h2 h3 h4
  rw [hAB a (left_mem_Icc.2 hab), hAB b (right_mem_Icc.2 hab), ← image_segment,
    segment_eq_Icc hab]
  exact image_congr hAB

/-- The parameters at which the trefoil curve on the boundary of the cube turns: those between
`1/3` and `25/3` at which `2 t` or `3 t` is an odd integer. -/
noncomputable def cubeTrefoilParameter : Fin 21 → ℝ :=
  ![1 / 3, 1 / 2, 1, 3 / 2, 5 / 3, 7 / 3, 5 / 2, 3, 7 / 2, 11 / 3, 13 / 3, 9 / 2, 5, 11 / 2,
    17 / 3, 19 / 3, 13 / 2, 7, 15 / 2, 23 / 3, 25 / 3]

/-- The turning parameters increase. -/
theorem strictMono_cubeTrefoilParameter : StrictMono cubeTrefoilParameter := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> simp [cubeTrefoilParameter, Fin.succ] <;> norm_num

/-- The last turning parameter is the first one plus a period. -/
theorem cubeTrefoilParameter_last :
    cubeTrefoilParameter (Fin.last 20) = cubeTrefoilParameter 0 + 8 := by
  simp [cubeTrefoilParameter, Fin.last]
  norm_num

/-- Between two consecutive turning parameters neither `2 t` nor `3 t` passes an odd integer. -/
theorem exists_cubeTrefoilParameter_mem (i : Fin 20) : ∃ m₁ m₂ : ℤ,
    2 * (m₁ : ℝ) - 1 ≤ 2 * cubeTrefoilParameter i.castSucc ∧
      2 * cubeTrefoilParameter i.succ ≤ 2 * m₁ + 1 ∧
      2 * (m₂ : ℝ) - 1 ≤ 3 * cubeTrefoilParameter i.castSucc ∧
      3 * cubeTrefoilParameter i.succ ≤ 2 * m₂ + 1 := by
  refine ⟨(![0, 1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 6, 7, 7, 8, 8] : Fin 20 → ℤ) i,
    (![1, 1, 2, 2, 3, 4, 4, 5, 5, 6, 7, 7, 8, 8, 9, 10, 10, 11, 11, 12] : Fin 20 → ℤ) i, ?_⟩
  fin_cases i <;> simp [cubeTrefoilParameter, Fin.succ] <;> norm_num

/-- The set of the points of the trefoil curve on the boundary of the cube is the image of one
period. -/
theorem range_cubeTrefoilCurve :
    range cubeTrefoilCurve =
      cubeTrefoilCurve '' Icc (cubeTrefoilParameter 0) (cubeTrefoilParameter (Fin.last 20)) := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  rw [cubeTrefoilParameter_last]
  set k : ℤ := ⌊(t - cubeTrefoilParameter 0) / 8⌋ with hk
  have hk1 : (k : ℝ) ≤ (t - cubeTrefoilParameter 0) / 8 := Int.floor_le _
  have hk2 : (t - cubeTrefoilParameter 0) / 8 < k + 1 := Int.lt_floor_add_one _
  refine ⟨t + 8 * ((-k : ℤ) : ℝ), ⟨?_, ?_⟩, cubeTrefoilCurve_add_int_mul t (-k)⟩
  · push_cast
    linarith
  · push_cast
    linarith

/-- The trefoil curve on the boundary of the cube runs through a polygonal knot, with twenty
vertices. -/
theorem isPolygonal_range_cubeTrefoilCurve : IsPolygonal (range cubeTrefoilCurve) := by
  rw [range_cubeTrefoilCurve]
  refine isPolygonal_image_Icc_of_image_eq_segment cubeTrefoilParameter
    strictMono_cubeTrefoilParameter cubeTrefoilCurve ?_ ?_ fun i => ?_
  · have h : cubeTrefoilParameter (Fin.last 20) = cubeTrefoilParameter 0 + 8 * (1 : ℤ) := by
      rw [cubeTrefoilParameter_last]
      norm_num
    rw [h, cubeTrefoilCurve_add_int_mul]
  · rw [cubeTrefoilParameter_last]
    exact injOn_cubeTrefoilCurve _
  · obtain ⟨m₁, m₂, h1, h2, h3, h4⟩ := exists_cubeTrefoilParameter_mem i
    exact image_cubeTrefoilCurve_Icc (strictMono_cubeTrefoilParameter Fin.castSucc_lt_succ).le
      m₁ m₂ h1 h2 h3 h4

/-- The trefoil curve lies on the boundary of the cube. -/
theorem range_cubeTrefoilCurve_subset_sphere :
    range cubeTrefoilCurve ⊆ sphere (0 : Fin 4 → ℝ) 1 := by
  rintro _ ⟨t, rfl⟩
  exact mem_sphere_zero_iff_norm.2 (norm_cubeTrefoilCurve t)

/-! ### The radial map from squares to circles -/

/-- The radial map of the plane that carries each square `max (|a|, |b|) = ρ` onto the round
circle of radius `ρ` at constant speed: on the square of size `1` it is
`(a, b) ↦ √2 (sin (π a / 4) cos (π b / 4), cos (π a / 4) sin (π b / 4))`. -/
noncomputable def squareToDisc (p : ℝ × ℝ) : ℝ × ℝ :=
  (max |p.1| |p.2| * (√2 * Real.sin (Real.pi * (p.1 / max |p.1| |p.2|) / 4) *
      Real.cos (Real.pi * (p.2 / max |p.1| |p.2|) / 4)),
    max |p.1| |p.2| * (√2 * Real.cos (Real.pi * (p.1 / max |p.1| |p.2|) / 4) *
      Real.sin (Real.pi * (p.2 / max |p.1| |p.2|) / 4)))

/-- The radial map sends the point of the square of size `ρ` with the parameter `u` to the point
of the circle of radius `ρ` with the angle `π u / 4`. -/
theorem squareToDisc_mul_squareWave {ρ : ℝ} (hρ : 0 ≤ ρ) (u : ℝ) :
    squareToDisc (ρ * squareWave u, ρ * squareWave (u - 2)) =
      (ρ * Real.cos (Real.pi * u / 4), ρ * Real.sin (Real.pi * u / 4)) := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simp [squareToDisc]
  have hmax : max |ρ * squareWave u| |ρ * squareWave (u - 2)| = ρ := by
    rw [abs_mul, abs_mul, abs_of_pos hρ, ← mul_max_of_nonneg _ _ hρ.le, max_abs_squareWave,
      mul_one]
  simp only [squareToDisc, hmax, mul_div_cancel_left₀ _ hρ.ne']
  rw [(squareWave_trig u).1, (squareWave_trig u).2]

/-- Every point of the plane lies on a square `max (|a|, |b|) = ρ`, at some parameter `u`. -/
theorem exists_eq_mul_squareWave (p : ℝ × ℝ) : ∃ ρ u : ℝ, 0 ≤ ρ ∧
    p = (ρ * squareWave u, ρ * squareWave (u - 2)) := by
  have hρ : 0 ≤ max |p.1| |p.2| := le_max_of_le_left (abs_nonneg _)
  rcases hρ.eq_or_lt with h0 | hpos
  · have h1 : |p.1| ≤ 0 := h0 ▸ le_max_left _ _
    have h2 : |p.2| ≤ 0 := h0 ▸ le_max_right _ _
    refine ⟨0, 0, le_rfl, Prod.ext ?_ ?_⟩
    · simpa using abs_nonpos_iff.1 h1
    · simpa using abs_nonpos_iff.1 h2
  · have hmax : max (abs (p.1 / max |p.1| |p.2|)) (abs (p.2 / max |p.1| |p.2|)) = 1 := by
      rw [abs_div, abs_div, abs_of_pos hpos, max_div_div_right hpos.le, div_self hpos.ne']
    obtain ⟨u, hu1, hu2⟩ := exists_squareWave_eq hmax
    refine ⟨max |p.1| |p.2|, u, hρ, Prod.ext ?_ ?_⟩
    · rw [hu1, mul_div_cancel₀ _ hpos.ne']
    · rw [hu2, mul_div_cancel₀ _ hpos.ne']

/-- The radial map from squares to circles is injective. -/
theorem injective_squareToDisc : Function.Injective squareToDisc := by
  intro p q h
  obtain ⟨ρ, u, hρ, rfl⟩ := exists_eq_mul_squareWave p
  obtain ⟨σ, v, hσ, rfl⟩ := exists_eq_mul_squareWave q
  rw [squareToDisc_mul_squareWave hρ, squareToDisc_mul_squareWave hσ, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hsq : ρ ^ 2 = σ ^ 2 := by
    have e1 := Real.cos_sq_add_sin_sq (Real.pi * u / 4)
    have e2 := Real.cos_sq_add_sin_sq (Real.pi * v / 4)
    calc ρ ^ 2 = (ρ * Real.cos (Real.pi * u / 4)) ^ 2 + (ρ * Real.sin (Real.pi * u / 4)) ^ 2 := by
          linear_combination -ρ ^ 2 * e1
      _ = (σ * Real.cos (Real.pi * v / 4)) ^ 2 + (σ * Real.sin (Real.pi * v / 4)) ^ 2 := by
          rw [h1, h2]
      _ = σ ^ 2 := by linear_combination σ ^ 2 * e2
  have hρσ : ρ = σ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h
    · have : ρ = 0 := by linarith
      linarith
  subst hρσ
  rcases hρ.eq_or_lt with rfl | hpos
  · simp
  · obtain ⟨n, hn⟩ := exists_int_eq_add_eight_mul_of_cos_eq_of_sin_eq (mul_left_cancel₀ hpos.ne' h1)
      (mul_left_cancel₀ hpos.ne' h2)
    have e2 : v + 8 * n - 2 = v - 2 + 8 * n := by ring
    rw [hn, e2, squareWave_add_int_mul, squareWave_add_int_mul]

/-- The radial map from squares to circles is surjective. -/
theorem surjective_squareToDisc : Function.Surjective squareToDisc := by
  intro q
  refine ⟨(‖(⟨q.1, q.2⟩ : ℂ)‖ * squareWave (4 * Complex.arg ⟨q.1, q.2⟩ / Real.pi),
    ‖(⟨q.1, q.2⟩ : ℂ)‖ * squareWave (4 * Complex.arg ⟨q.1, q.2⟩ / Real.pi - 2)), ?_⟩
  have hpi := Real.pi_pos.ne'
  have e : Real.pi * (4 * Complex.arg ⟨q.1, q.2⟩ / Real.pi) / 4 = Complex.arg ⟨q.1, q.2⟩ := by
    field_simp
  rw [squareToDisc_mul_squareWave (norm_nonneg _), e, Complex.norm_mul_cos_arg,
    Complex.norm_mul_sin_arg]

/-- The radial map from squares to circles commutes with positive rescalings. -/
theorem squareToDisc_smul {c : ℝ} (hc : 0 < c) (p : ℝ × ℝ) :
    squareToDisc (c * p.1, c * p.2) = (c * (squareToDisc p).1, c * (squareToDisc p).2) := by
  obtain ⟨ρ, u, hρ, rfl⟩ := exists_eq_mul_squareWave p
  rw [← mul_assoc, ← mul_assoc, squareToDisc_mul_squareWave (mul_nonneg hc.le hρ),
    squareToDisc_mul_squareWave hρ, mul_assoc, mul_assoc]

/-- The radial map from squares to circles is continuous. -/
theorem continuous_squareToDisc : Continuous squareToDisc := by
  have hρ : Continuous fun p : ℝ × ℝ => max |p.1| |p.2| := by fun_prop
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : max |p.1| |p.2| = 0
  · have h0 : squareToDisc p = (0, 0) := by simp [squareToDisc, hp]
    have hb : ∀ x y : ℝ, ‖√2 * Real.sin x * Real.cos y‖ ≤ √2 := by
      intro x y
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      calc √2 * ‖Real.sin x‖ * ‖Real.cos y‖ ≤ √2 * 1 * 1 := by
            gcongr
            · exact Real.abs_sin_le_one x
            · exact Real.abs_cos_le_one y
        _ = √2 := by ring
    have hb' : ∀ x y : ℝ, ‖√2 * Real.cos x * Real.sin y‖ ≤ √2 := by
      intro x y
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      calc √2 * ‖Real.cos x‖ * ‖Real.sin y‖ ≤ √2 * 1 * 1 := by
            gcongr
            · exact Real.abs_cos_le_one x
            · exact Real.abs_sin_le_one y
        _ = √2 := by ring
    have ht : Filter.Tendsto (fun q : ℝ × ℝ => max |q.1| |q.2|) (nhds p) (nhds 0) := by
      have := hρ.continuousAt (x := p)
      rwa [ContinuousAt, hp] at this
    rw [ContinuousAt, h0]
    refine Filter.Tendsto.prodMk_nhds ?_ ?_
    · exact ht.zero_mul_isBoundedUnder_le (Filter.isBoundedUnder_of ⟨√2, fun q => hb _ _⟩)
    · exact ht.zero_mul_isBoundedUnder_le (Filter.isBoundedUnder_of ⟨√2, fun q => hb' _ _⟩)
  · have hd : ContinuousAt (fun q : ℝ × ℝ => q.1 / max |q.1| |q.2|) p :=
      continuousAt_fst.div hρ.continuousAt hp
    have hd' : ContinuousAt (fun q : ℝ × ℝ => q.2 / max |q.1| |q.2|) p :=
      continuousAt_snd.div hρ.continuousAt hp
    unfold squareToDisc
    fun_prop

/-! ### A homeomorphism of the round sphere -/

/-- The product of two copies of the radial map from squares to circles, a map of
`ℝ⁴ = ℝ² × ℝ²`. -/
noncomputable def cubeToBall (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(squareToDisc (y 0, y 1)).1, (squareToDisc (y 0, y 1)).2, (squareToDisc (y 2, y 3)).1,
    (squareToDisc (y 2, y 3)).2]

/-- The product of the radial maps is injective. -/
theorem injective_cubeToBall : Function.Injective cubeToBall := by
  intro y y' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [cubeToBall, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  have e1 := injective_squareToDisc (Prod.ext h0 h1)
  have e2 := injective_squareToDisc (Prod.ext h2 h3)
  rw [Prod.mk.injEq] at e1 e2
  funext i
  fin_cases i
  · exact e1.1
  · exact e1.2
  · exact e2.1
  · exact e2.2

/-- The product of the radial maps is surjective. -/
theorem surjective_cubeToBall : Function.Surjective cubeToBall := by
  intro z
  obtain ⟨p, hp⟩ := surjective_squareToDisc (z 0, z 1)
  obtain ⟨q, hq⟩ := surjective_squareToDisc (z 2, z 3)
  refine ⟨![p.1, p.2, q.1, q.2], ?_⟩
  funext i
  fin_cases i <;> simp [cubeToBall, hp, hq]

/-- The product of the radial maps is continuous. -/
theorem continuous_cubeToBall : Continuous cubeToBall := by
  have h1 : Continuous fun y : Fin 4 → ℝ => squareToDisc (y 0, y 1) :=
    continuous_squareToDisc.comp (by fun_prop)
  have h2 : Continuous fun y : Fin 4 → ℝ => squareToDisc (y 2, y 3) :=
    continuous_squareToDisc.comp (by fun_prop)
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst.comp h1
  · exact continuous_snd.comp h1
  · exact continuous_fst.comp h2
  · exact continuous_snd.comp h2

/-- The product of the radial maps commutes with positive rescalings. -/
theorem cubeToBall_smul {c : ℝ} (hc : 0 < c) (y : Fin 4 → ℝ) :
    cubeToBall (c • y) = c • cubeToBall y := by
  funext i
  fin_cases i <;>
    simp [cubeToBall, squareToDisc_smul hc (y 0, y 1), squareToDisc_smul hc (y 2, y 3)]

/-- The product of the radial maps fixes the origin. -/
theorem cubeToBall_zero : cubeToBall 0 = 0 := by
  funext i
  fin_cases i <;> simp [cubeToBall, squareToDisc]

/-- The product of the radial maps sends no other point to the origin. -/
theorem cubeToBall_ne_zero {y : Fin 4 → ℝ} (hy : y ≠ 0) : cubeToBall y ≠ 0 := fun h =>
  hy (injective_cubeToBall (h.trans cubeToBall_zero.symm))

/-- The product of the radial maps carries the trefoil curve on the boundary of the cube to the
curve `t ↦ (cos (π t / 2), sin (π t / 2), cos (3 π t / 4), sin (3 π t / 4))`. -/
theorem cubeToBall_cubeTrefoilCurve (t : ℝ) :
    cubeToBall (cubeTrefoilCurve t) = ![Real.cos (Real.pi * (2 * t) / 4),
      Real.sin (Real.pi * (2 * t) / 4), Real.cos (Real.pi * (3 * t) / 4),
      Real.sin (Real.pi * (3 * t) / 4)] := by
  have e1 := squareToDisc_mul_squareWave zero_le_one (2 * t)
  have e2 := squareToDisc_mul_squareWave zero_le_one (3 * t)
  rw [one_mul, one_mul, one_mul, one_mul] at e1 e2
  funext i
  fin_cases i <;> simp [cubeToBall, cubeTrefoilCurve, e1, e2]

/-- The map of the round `3`-sphere to itself induced by the product of the radial maps from
squares to circles. -/
noncomputable def cubeToRound (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  roundNormalize (cubeToBall (x : EuclideanSpace ℝ (Fin 4)).ofLp)

/-- The induced map of the round sphere is continuous. -/
theorem continuous_cubeToRound : Continuous cubeToRound := by
  have h1 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeToBall (x : EuclideanSpace ℝ (Fin 4)).ofLp :=
    continuous_cubeToBall.comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  exact continuousOn_roundNormalize.comp_continuous h1
    fun x => cubeToBall_ne_zero (ofLp_ne_zero_of_mem_sphere x)

/-- The induced map of the round sphere is injective. -/
theorem injective_cubeToRound : Function.Injective cubeToRound := by
  intro x x' h
  have hx := ofLp_ne_zero_of_mem_sphere x
  have hx' := ofLp_ne_zero_of_mem_sphere x'
  have h1 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    cubeNormalize (z : EuclideanSpace ℝ (Fin 4)).ofLp) h
  simp only [cubeToRound] at h1
  rw [cubeNormalize_roundNormalize (cubeToBall_ne_zero hx),
    cubeNormalize_roundNormalize (cubeToBall_ne_zero hx'), cubeNormalize_eq, cubeNormalize_eq,
    ← cubeToBall_smul (inv_pos.2 (norm_pos_iff.2 (cubeToBall_ne_zero hx))),
    ← cubeToBall_smul (inv_pos.2 (norm_pos_iff.2 (cubeToBall_ne_zero hx')))] at h1
  have h2 := congrArg roundNormalize (injective_cubeToBall h1)
  rwa [roundNormalize_smul (inv_pos.2 (norm_pos_iff.2 (cubeToBall_ne_zero hx))) hx,
    roundNormalize_smul (inv_pos.2 (norm_pos_iff.2 (cubeToBall_ne_zero hx'))) hx',
    roundNormalize_coe, roundNormalize_coe] at h2

/-- The induced map of the round sphere is surjective. -/
theorem surjective_cubeToRound : Function.Surjective cubeToRound := by
  intro z
  obtain ⟨y, hy⟩ := surjective_cubeToBall (z : EuclideanSpace ℝ (Fin 4)).ofLp
  have hz := ofLp_ne_zero_of_mem_sphere z
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hz (hy ▸ cubeToBall_zero)
  have hpos : 0 < ‖WithLp.toLp 2 y‖⁻¹ := by
    refine inv_pos.2 (norm_pos_iff.2 fun h0 => hy0 ?_)
    simpa using congrArg WithLp.ofLp h0
  refine ⟨roundNormalize y, ?_⟩
  have e1 : (roundNormalize y : EuclideanSpace ℝ (Fin 4)).ofLp = ‖WithLp.toLp 2 y‖⁻¹ • y := by
    rw [coe_roundNormalize hy0]
    rfl
  rw [cubeToRound, e1, cubeToBall_smul hpos, hy, roundNormalize_smul hpos hz, roundNormalize_coe]

/-- The homeomorphism of the round `3`-sphere induced by the product of the radial maps from
squares to circles. -/
noncomputable def cubeToRoundHomeomorph :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective cubeToRound ⟨injective_cubeToRound, surjective_cubeToRound⟩)
    continuous_cubeToRound

/-! ### The polygon is a trefoil -/

/-- The coordinates of the points of the round trefoil curve. -/
theorem coe_curve_exp (θ : ℝ) :
    (SphereTrefoil.curve (Circle.exp θ) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos (2 * θ) / √2, Real.sin (2 * θ) / √2, Real.cos (3 * θ) / √2,
        Real.sin (3 * θ) / √2] := by
  have e2 : ((2 : ℕ) : ℂ) * (θ * Complex.I) = ((2 * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have e3 : ((3 : ℕ) : ℂ) * (θ * Complex.I) = ((3 * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  show SphereTrefoil.pt ((Circle.exp θ : ℂ) ^ 2) ((Circle.exp θ : ℂ) ^ 3) = _
  rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, e2, e3, SphereTrefoil.pt,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The homeomorphism of the round sphere carries the point over the point of the trefoil curve
of the cube with the parameter `t` to the point of the round trefoil curve with the angle
`π t / 4`. -/
theorem cubeToRound_roundNormalize_cubeTrefoilCurve (t : ℝ) :
    cubeToRound (roundNormalize (cubeTrefoilCurve t)) =
      SphereTrefoil.curve (Circle.exp (Real.pi * t / 4)) := by
  have hG : cubeTrefoilCurve t ≠ 0 := by
    intro h
    have h1 := norm_cubeTrefoilCurve t
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have hpos : 0 < ‖WithLp.toLp 2 (cubeTrefoilCurve t)‖⁻¹ := by
    refine inv_pos.2 (norm_pos_iff.2 fun h0 => hG ?_)
    simpa using congrArg WithLp.ofLp h0
  have e1 : (roundNormalize (cubeTrefoilCurve t) : EuclideanSpace ℝ (Fin 4)).ofLp =
      ‖WithLp.toLp 2 (cubeTrefoilCurve t)‖⁻¹ • cubeTrefoilCurve t := by
    rw [coe_roundNormalize hG]
    rfl
  rw [cubeToRound, e1, cubeToBall_smul hpos, roundNormalize_smul hpos (cubeToBall_ne_zero hG)]
  have hW := cubeToBall_ne_zero hG
  rw [cubeToBall_cubeTrefoilCurve] at hW ⊢
  apply Subtype.ext
  rw [coe_roundNormalize hW, coe_curve_exp]
  have hn : ‖(WithLp.toLp 2 ![Real.cos (Real.pi * (2 * t) / 4),
      Real.sin (Real.pi * (2 * t) / 4), Real.cos (Real.pi * (3 * t) / 4),
      Real.sin (Real.pi * (3 * t) / 4)] : EuclideanSpace ℝ (Fin 4))‖ = √2 := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    have h1 := Real.cos_sq_add_sin_sq (Real.pi * (2 * t) / 4)
    have h2 := Real.cos_sq_add_sin_sq (Real.pi * (3 * t) / 4)
    simp
    linarith
  have a2 : 2 * (Real.pi * t / 4) = Real.pi * (2 * t) / 4 := by ring
  have a3 : 3 * (Real.pi * t / 4) = Real.pi * (3 * t) / 4 := by ring
  rw [hn, a2, a3]
  ext i
  fin_cases i <;> simp [div_eq_inv_mul]

/-- The homeomorphism `Knot.cubeToRoundHomeomorph` of the round sphere carries the subset over
the trefoil curve of the boundary of the cube onto the trefoil curve `s ↦ (s², s³) / √2`. -/
theorem image_cubeToRoundHomeomorph_cubeTrefoil :
    cubeToRoundHomeomorph '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp ∈ range cubeTrefoilCurve} =
      range SphereTrefoil.curve := by
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨t, ht⟩, rfl⟩
    have hxt : x = roundNormalize (cubeTrefoilCurve t) := by
      rw [ht]
      exact (roundNormalize_cubeNormalize_coe x).symm
    show cubeToRound x ∈ _
    rw [hxt, cubeToRound_roundNormalize_cubeTrefoilCurve]
    exact mem_range_self _
  · rintro _ ⟨s, rfl⟩
    have hpi := Real.pi_pos.ne'
    have e : Real.pi * (4 * Complex.arg (s : ℂ) / Real.pi) / 4 = Complex.arg (s : ℂ) := by
      field_simp
    refine ⟨roundNormalize (cubeTrefoilCurve (4 * Complex.arg (s : ℂ) / Real.pi)), ?_, ?_⟩
    · rw [mem_ofPred_eq,
        cubeNormalize_roundNormalize_of_norm_eq_one (norm_cubeTrefoilCurve _)]
      exact mem_range_self _
    · show cubeToRound _ = _
      rw [cubeToRound_roundNormalize_cubeTrefoilCurve, e, Circle.exp_arg]

/-- The subset of the round sphere over the trefoil curve of the boundary of the cube is knotted:
no homeomorphism of the sphere onto itself carries it onto the great circle `x₂ = x₃ = 0`. -/
theorem not_exists_homeomorph_image_cubeTrefoil :
    ¬ ∃ ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ψ '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp ∈ range cubeTrefoilCurve} =
        {x | x.1 2 = 0 ∧ x.1 3 = 0} := by
  rintro ⟨ψ, hψ⟩
  refine SphereTrefoil.not_exists_homeomorph_image_range_curve
    ⟨cubeToRoundHomeomorph.symm.trans ψ, ?_⟩
  have e : (fun x => (cubeToRoundHomeomorph.symm.trans ψ) (cubeToRoundHomeomorph x)) = ψ := by
    funext x
    simp
  rw [← image_cubeToRoundHomeomorph_cubeTrefoil, image_image, e]
  exact hψ

end Knot
