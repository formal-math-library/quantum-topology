/-
The dumbbell of the neck over the strip between the holes: two straight strips.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.NeckDumbbell

/-!
# The box of the neck

For `g ≥ 2` the dumbbell `Surface.StandardModel.neckDumbbell g` of the neck is a band round the
holes `0` and `1` of the standard surface of genus `g`.  This file shows that over the strip
`|x - x₀| ≤ 1 / (5 g)` between the two holes it consists of the two straight horizontal strips
`||y| - 1 / (20 g)| ≤ 1 / (1600 g)`.

## Main statements

* `Surface.StandardModel.one_add_cos_le_of_abs_re_le`,
  `Surface.StandardModel.one_add_cos_le_of_abs_im_le`: the points over the strip between the
  holes, and the points of the two straight strips over it, have angles near `π` in the
  two-centre coordinate.
* `Surface.StandardModel.abs_abs_im_sub_le_of_mem_neckDumbbell`: the points of the dumbbell
  over `|x - x₀| ≤ 1 / (5 g)` lie in the two straight strips.
* `Surface.StandardModel.mem_neckDumbbell_of_abs_le`: the points of the two straight strips
  over `|x - x₀| ≤ 1 / (5 g)` are points of the dumbbell.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.TwoCentre

variable {g : ℕ}

/-! ### The angles of the box -/

/-- The angle of the rays through the box of the neck: for a point `X + i Y` with `u = X ^ 2`
at most `(3/5) ^ 2 ρ ^ 2` and `v = Y ^ 2` at most `(243/1600) ^ 2 ρ ^ 2`, whose two-centre
coordinate `(X + i Y) ^ 2 - 9 ρ ^ 2` has the radius `R` and an angle of cosine `c`, the number
`1 + c` is at most `1/4000`. -/
private theorem neckBox_angle {P u v R c : ℝ} (hP : 0 < P) (hu : u ≤ 9 / 25 * P) (hv0 : 0 ≤ v)
    (hv : v ≤ (243 / 1600) ^ 2 * P) (hR : 0 < R)
    (hRsq : R ^ 2 = (9 * P + v - u) ^ 2 + 4 * (u * v)) (hc : u - v = R * c + 9 * P) :
    1 + c ≤ 1 / 4000 := by
  have hD : 216 / 25 * P ≤ 9 * P + v - u := by linarith
  have huv : u * v ≤ 9 / 25 * P * ((243 / 1600) ^ 2 * P) := mul_le_mul hu hv hv0 (by positivity)
  have h1 : 3999 * R ≤ 4000 * (9 * P + v - u) := by
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith [mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 216 / 25 * P) hD]
  by_contra hcon
  rw [not_le] at hcon
  nlinarith

section Angle

variable {P u v R c : ℝ}

/-- The angle of a point with `u = X²`, `v = Y²` of the two-centre coordinate, of radius `R`
and cosine `c`, for the focal distance `3ρ`, `P = ρ²`: if `|X| ≤ 3/5 ρ`, then
`1 + c ≤ 1/45`. -/
private theorem neckBox_angle_of_re (hP : 0 < P) (hu : u ≤ 9 / 25 * P) (hv0 : 0 ≤ v)
    (hR : 0 < R) (hRsq : R ^ 2 = (9 * P + v - u) ^ 2 + 4 * (u * v))
    (hc : u - v = R * c + 9 * P) : 1 + c ≤ 1 / 45 := by
  have hA : 0 ≤ 9 * P + v - u := by linarith
  have h44 : 44 * R ≤ 45 * (9 * P + v - u) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    linarith [sq_nonneg (9 * P - u - v), mul_nonneg (sub_nonneg.2 hu) hv0, mul_nonneg hP.le hv0]
  have h5 : R * (1 + c) ≤ R * (1 / 45) := by linarith
  exact le_of_mul_le_mul_left h5 hR

end Angle

/-! ### The box in the two-centre coordinate -/

section Point

variable {s R : ℝ} {W : ℂ}

/-- The square of the radius of a point of the two-centre coordinate with the focal distance
`3ρ`. -/
private theorem neckBox_radius_sq
    (hW : W ^ 2 = (R : ℂ) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) +
      ((3 * holeRadius g : ℝ) : ℂ) ^ 2) :
    R ^ 2 = (9 * holeRadius g ^ 2 + W.im ^ 2 - W.re ^ 2) ^ 2 + 4 * (W.re ^ 2 * W.im ^ 2) ∧
      W.re ^ 2 - W.im ^ 2 = R * Real.cos (2 * Real.pi * s) + 9 * holeRadius g ^ 2 := by
  obtain ⟨h1, h2⟩ := re_sq_sub_im_sq_and_of_sq_eq hW
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  constructor
  · linear_combination (9 * holeRadius g ^ 2 + W.im ^ 2 - W.re ^ 2 -
      R * Real.cos (2 * Real.pi * s)) * h1 -
        (2 * W.re * W.im + R * Real.sin (2 * Real.pi * s)) * h2 - R ^ 2 * hcs
  · rw [h1]
    ring

/-- The bound `|X| ≤ 3/5 ρ` in terms of the square. -/
private theorem neckBox_re_sq_le (hx : |W.re| ≤ 3 / 5 * holeRadius g) :
    W.re ^ 2 ≤ 9 / 25 * holeRadius g ^ 2 := by
  have := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
  linarith

/-- **The angles of the box of the neck.**  A point `W` of the two-centre coordinates with the
focal distance `3ρ` and `|re W| ≤ 3/5 ρ` has, for every radius, an angle with
`1 + cos ≤ 1/45`. -/
theorem one_add_cos_le_of_abs_re_le (hg : 0 < g) (hR : 0 < R)
    (hW : W ^ 2 = (R : ℂ) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) +
      ((3 * holeRadius g : ℝ) : ℂ) ^ 2)
    (hx : |W.re| ≤ 3 / 5 * holeRadius g) : 1 + Real.cos (2 * Real.pi * s) ≤ 1 / 45 := by
  have hP : 0 < holeRadius g ^ 2 := pow_pos (holeRadius_pos hg) 2
  obtain ⟨hRsq, hc⟩ := neckBox_radius_sq hW
  exact neckBox_angle_of_re hP (neckBox_re_sq_le hx) (sq_nonneg _) hR hRsq hc

/-- **The angles of the strips of the neck.**  A point `W` of the two-centre coordinates with
the focal distance `3ρ`, `|re W| ≤ 3/5 ρ` and `|im W| ≤ (3/20 + 3/1600) ρ` has an angle with
`1 + cos ≤ 1/4000`, at which the levels of the dumbbell are horizontal lines. -/
theorem one_add_cos_le_of_abs_im_le (hg : 0 < g) (hR : 0 < R)
    (hW : W ^ 2 = (R : ℂ) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) +
      ((3 * holeRadius g : ℝ) : ℂ) ^ 2)
    (hx : |W.re| ≤ 3 / 5 * holeRadius g)
    (hy : |W.im| ≤ (3 / 20 + 3 / 1600) * holeRadius g) :
    1 + Real.cos (2 * Real.pi * s) ≤ 1 / 4000 := by
  have hP : 0 < holeRadius g ^ 2 := pow_pos (holeRadius_pos hg) 2
  obtain ⟨hRsq, hc⟩ := neckBox_radius_sq hW
  have hv : W.im ^ 2 ≤ (243 / 1600) ^ 2 * holeRadius g ^ 2 := by
    have := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
    linarith
  exact neckBox_angle hP (neckBox_re_sq_le hx) (sq_nonneg _) hv hR hRsq hc

/-- The box of the neck, for a point `W` of the two-centre coordinates with the focal
distance `3ρ`: between the inner and the outer radius of the dumbbell, the points with
`|re W| ≤ 3/5 ρ` have `||im W| - 3/20 ρ| ≤ 3/1600 ρ`. -/
theorem abs_abs_im_sub_le_of_neckInner_le (hg : 2 ≤ g) (hR1 : neckInner g s ≤ R)
    (hR2 : R ≤ neckOuter g s)
    (hW : W ^ 2 = (R : ℂ) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) +
      ((3 * holeRadius g : ℝ) : ℂ) ^ 2)
    (hx : |W.re| ≤ 3 / 5 * holeRadius g) :
    |(|W.im|) - 3 / 20 * holeRadius g| ≤ 3 / 1600 * holeRadius g := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hR : 0 < R := lt_of_lt_of_le (neckInner_pos hg s) hR1
  have h45 := one_add_cos_le_of_abs_re_le hg0 hR hW hx
  have hα : Real.cos (2 * Real.pi * s) < 1 := by linarith
  rcases le_or_gt (1 + Real.cos (2 * Real.pi * s)) (1 / 4000) with hz | hz
  · -- the edges are horizontal lines
    rw [neckInner, neckLevel_of_le hz] at hR1
    rw [neckOuter, neckLevel_of_le hz] at hR2
    have h1 : ¬ |W.im| < (3 / 20 + 3 / 1600 * -1) * holeRadius g := fun h =>
      not_lt.2 hR1 ((abs_im_lt_iff_lt_horizRadius (mul_pos (by norm_num) hρ) hα hR.le hW).1 h)
    have h2 := (abs_im_le_iff_le_horizRadius (mul_pos (by norm_num) hρ) hα hR.le hW).2 hR2
    rw [not_lt] at h1
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · -- elsewhere the outer edge keeps the points off the box or in the lower strip
    exfalso
    obtain ⟨hcos, hsin⟩ := cos_neg_and_sq_mul_sin_sq_lt_of_lt hρ
      (show 1 + Real.cos (2 * Real.pi * s) < 1 / 20 by linarith)
      (show (49 / 50 : ℝ) ≤ 1 - 1 / 100 by norm_num)
    have hcut : neckCut (1 / 40) (1 / 25) s = 1 := neckCut_of_le (by norm_num) (by linarith)
    rw [neckOuter, neckLevel, hcut, sub_self, zero_mul, zero_add, one_mul] at hR2
    have hle := hR2.trans (mix_le (neckCut_nonneg _ _ s) (neckCut_le_one _ _ s)
      (le_max_left _ _) fun _ => le_max_right _ _)
    rcases le_max_iff.1 hle with h | h
    · have h4 := le_abs_re_of_le_vertRadius (mul_pos (by norm_num) hρ) (by nlinarith) hcos hsin
        hR h hW
      linarith
    · have h4 := (abs_im_le_iff_le_horizRadius (mul_pos (by norm_num) hρ) hα hR.le hW).2 h
      have h5 := one_add_cos_le_of_abs_im_le hg0 hR hW hx (by linarith)
      linarith

end Point

/-! ### The box of the neck -/

/-- The lengths of the box in terms of the radius of the holes. -/
private theorem neckBox_lengths (hg : 2 ≤ g) :
    (1 : ℝ) / (5 * g) = 3 / 5 * holeRadius g ∧ (1 : ℝ) / (20 * g) = 3 / 20 * holeRadius g ∧
      (1 : ℝ) / (1600 * g) = 3 / 1600 * holeRadius g := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  unfold holeRadius
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **The box of the neck.**  The points of the dumbbell over the box `|x - x₀| ≤ 1 / (5 g)`
lie in the two horizontal strips `||y| - 1 / (20 g)| ≤ 1 / (1600 g)`. -/
theorem abs_abs_im_sub_le_of_mem_neckDumbbell (hg : 2 ≤ g) {z : ℂ} (hz : z ∈ neckDumbbell g)
    (hre : |z.re - neckCentre g| ≤ 1 / (5 * g)) :
    |(|z.im|) - 1 / (20 * g)| ≤ 1 / (1600 * g) := by
  obtain ⟨e1, e2, e3⟩ := neckBox_lengths hg
  rw [e1] at hre
  rw [e2, e3]
  obtain ⟨s, R, hR1, hR2, rfl⟩ := hz
  have hW : (loopChart (neckCentre g) (3 * holeRadius g) (s, R) - (neckCentre g : ℂ)) ^ 2 =
      (R : ℂ) * Complex.exp (((2 * Real.pi * (2 * s) : ℝ) : ℂ) * Complex.I) +
        ((3 * holeRadius g : ℝ) : ℂ) ^ 2 := by
    rw [loopChart_sub_sq, curve_eq_exp, add_comm]
  have h := abs_abs_im_sub_le_of_neckInner_le hg hR1 hR2 hW
    (by simpa only [Complex.sub_re, Complex.ofReal_re] using hre)
  simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using h

/-- **The straight strips of the dumbbell.**  The points of the two horizontal strips
`||y| - 1 / (20 g)| ≤ 1 / (1600 g)` over `|x - x₀| ≤ 1 / (5 g)` are points of the dumbbell. -/
theorem mem_neckDumbbell_of_abs_le (hg : 2 ≤ g) {z : ℂ}
    (hre : |z.re - neckCentre g| ≤ 1 / (5 * g))
    (him : |(|z.im|) - 1 / (20 * g)| ≤ 1 / (1600 * g)) : z ∈ neckDumbbell g := by
  have hg0 : 0 < g := by omega
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  have hρ := holeRadius_pos hg0
  have hρg : holeRadius g = 1 / (3 * g) := rfl
  have e5 : (1 : ℝ) / (5 * g) = 3 / 5 * holeRadius g := by
    rw [hρg]
    field_simp
  have e20 : (1 : ℝ) / (20 * g) = 3 / 20 * holeRadius g := by
    rw [hρg]
    field_simp
  have e1600 : (1 : ℝ) / (1600 * g) = 3 / 1600 * holeRadius g := by
    rw [hρg]
    field_simp
  have hWre : (z - (neckCentre g : ℂ)).re = z.re - neckCentre g := by simp
  have hWim : (z - (neckCentre g : ℂ)).im = z.im := by simp
  rw [← hWre, e5] at hre
  rw [← hWim, e20, e1600] at him
  obtain ⟨hY1, hY2⟩ := abs_le.1 him
  have hu : (z - (neckCentre g : ℂ)).re ^ 2 ≤ 9 / 25 * holeRadius g ^ 2 := by
    have := sq_le_sq' (abs_le.1 hre).1 (abs_le.1 hre).2
    nlinarith
  have hv : (z - (neckCentre g : ℂ)).im ^ 2 ≤ (243 / 1600) ^ 2 * holeRadius g ^ 2 := by
    have h1 : |(z - (neckCentre g : ℂ)).im| ≤ 243 / 1600 * holeRadius g := by linarith
    have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    nlinarith
  have hne : (z - (neckCentre g : ℂ)) ^ 2 ≠ ((3 * holeRadius g : ℝ) : ℂ) ^ 2 := by
    intro h
    have h1 := congrArg Complex.re h
    rw [← Complex.ofReal_pow, Complex.ofReal_re, sq, Complex.mul_re] at h1
    nlinarith [sq_nonneg (z - (neckCentre g : ℂ)).im]
  obtain ⟨R, α, hR, hsq⟩ := exists_sq_eq_of_ne hne
  have e : 2 * Real.pi * (α / (2 * Real.pi)) = α := by
    have := Real.pi_ne_zero
    field_simp
  have h1 : (z - (neckCentre g : ℂ)) ^ 2 =
      ((3 * holeRadius g : ℝ) : ℂ) ^ 2 + R * curve (α / (2 * Real.pi)) := by
    rw [hsq, curve_eq_exp, e]
    ring
  obtain ⟨h2, h3⟩ := re_sq_sub_im_sq_and_of_sq_eq hsq
  have hRsq : R ^ 2 = (9 * holeRadius g ^ 2 + (z - (neckCentre g : ℂ)).im ^ 2 -
      (z - (neckCentre g : ℂ)).re ^ 2) ^ 2 +
        4 * ((z - (neckCentre g : ℂ)).re ^ 2 * (z - (neckCentre g : ℂ)).im ^ 2) := by
    have h4 := Real.sin_sq_add_cos_sq α
    have h5 : R ^ 2 = (R * Real.cos α) ^ 2 + (R * Real.sin α) ^ 2 := by
      linear_combination (-R ^ 2) * h4
    rw [h5, ← h3]
    have h6 : R * Real.cos α = -(9 * holeRadius g ^ 2 + (z - (neckCentre g : ℂ)).im ^ 2 -
        (z - (neckCentre g : ℂ)).re ^ 2) := by linarith
    rw [h6]
    ring
  have hc : 1 + Real.cos α ≤ 1 / 4000 :=
    neckBox_angle (pow_pos hρ 2) hu (sq_nonneg _) hv hR hRsq (by linarith)
  have hα : Real.cos α < 1 := by linarith
  have hτ₁ : 0 < (3 / 20 + 3 / 1600 * (-1 : ℝ)) * holeRadius g := by positivity
  have hτ₂ : 0 < (3 / 20 + 3 / 1600 * (1 : ℝ)) * holeRadius g := by positivity
  rw [mem_neckDumbbell_iff hg hR h1, neckInner, neckOuter, neckLevel_of_le (by rwa [e]),
    neckLevel_of_le (by rwa [e]), e]
  constructor
  · by_contra hlt
    have h4 := (abs_im_lt_iff_lt_horizRadius hτ₁ hα hR.le hsq).2 (not_le.1 hlt)
    linarith
  · exact (abs_im_le_iff_le_horizRadius hτ₂ hα hR.le hsq).1 (by linarith)

end Surface.StandardModel
