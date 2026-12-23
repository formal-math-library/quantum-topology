/-
The profile of a surface pushed into the ball along its boundary.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The profile of a pushed surface

A surface pushed into the ball runs down the radii over its boundary curve and turns into the
surface at a depth `ρ`.  In the half-plane spanned by the radius and the distance `u` from the
boundary along the surface this is a broken line, run through in three phases: the descent, in
which the disc coordinate of the normal plane turns to the angle of the surface, the turn, and
the horizontal part.  A small normal coordinate `z = q + s i` is carried along, `q` sideways on
the descent and upwards on the horizontal part.

## Main definitions and results

* `TopologicalFour.SolvableAlgebraic.pushRadius`, `TopologicalFour.SolvableAlgebraic.pushDisc`:
  radius and disc coordinate of the point with parameters `(u, z)`.
* `TopologicalFour.SolvableAlgebraic.push_injective`: the parameters are determined by the point.
-/

open Set

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

/-- The descent of the profile, `24 u` up to the value `1`. -/
def phaseA (u : ℝ) : ℝ := min 1 (24 * u)

/-- The turn of the profile, between `24 u = 1` and `24 u = 2`. -/
def phaseB (u : ℝ) : ℝ := min 1 (max 0 (24 * u - 1))

/-- The horizontal part of the profile, between `24 u = 2` and `24 u = 3`. -/
def phaseD (u : ℝ) : ℝ := min 1 (max 0 (24 * u - 2))

/-- The radius of the point with parameters `(u, z)`, `q = re z`. -/
def pushRadius (ρ l u q : ℝ) : ℝ :=
  ρ + (1 - phaseA u) * (1 - ρ - l) + (1 - phaseB u) * l + phaseB u * q

/-- The disc coordinate of the point with parameters `(u, z)`. -/
def pushDisc (θ u : ℝ) (z : ℂ) : ℂ :=
  (((1 - phaseD u) * z.re + phaseD u / 8 : ℝ) + z.im * Complex.I) *
    Complex.exp ((θ * phaseA u : ℝ) * Complex.I)

/-- The descent is continuous. -/
@[fun_prop] theorem continuous_phaseA : Continuous phaseA := by
  unfold phaseA; fun_prop

/-- The turn is continuous. -/
@[fun_prop] theorem continuous_phaseB : Continuous phaseB := by
  unfold phaseB; fun_prop

/-- The horizontal part is continuous. -/
@[fun_prop] theorem continuous_phaseD : Continuous phaseD := by
  unfold phaseD; fun_prop

/-- Up to `u = 1 / 8` the three phases add up to `24 u`. -/
theorem phase_add (u : ℝ) (hu : u ≤ 1 / 8) : phaseA u + phaseB u + phaseD u = 24 * u := by
  simp only [phaseA, phaseB, phaseD, min_def, max_def]
  split_ifs <;> linarith

/-- The phases come one after the other. -/
theorem phase_cases (u : ℝ) :
    (phaseA u < 1 ∧ phaseB u = 0 ∧ phaseD u = 0) ∨
      (phaseA u = 1 ∧ phaseB u ∈ Ico (0 : ℝ) 1 ∧ phaseD u = 0) ∨
      (phaseA u = 1 ∧ phaseB u = 1 ∧ phaseD u ∈ Icc (0 : ℝ) 1) := by
  simp only [phaseA, phaseB, phaseD, mem_Ico, mem_Icc]
  rcases lt_or_ge (24 * u) 1 with h | h
  · left
    simp [min_eq_right h.le, h, max_eq_left (show 24 * u - 1 ≤ 0 by linarith),
      max_eq_left (show 24 * u - 2 ≤ 0 by linarith)]
  rcases lt_or_ge (24 * u) 2 with h' | h'
  · right; left
    rw [min_eq_left h, max_eq_right (show 0 ≤ 24 * u - 1 by linarith),
      min_eq_right (show 24 * u - 1 ≤ 1 by linarith),
      max_eq_left (show 24 * u - 2 ≤ 0 by linarith)]
    exact ⟨rfl, ⟨by linarith, by linarith⟩, min_eq_right zero_le_one⟩
  · right; right
    rw [min_eq_left h, max_eq_right (show 0 ≤ 24 * u - 1 by linarith),
      min_eq_left (show 1 ≤ 24 * u - 1 by linarith),
      max_eq_right (show 0 ≤ 24 * u - 2 by linarith)]
    exact ⟨rfl, rfl, le_min zero_le_one (by linarith), min_le_left _ _⟩

/-- The turning factor of the disc coordinate has length one. -/
theorem norm_exp_phase (θ u : ℝ) : ‖Complex.exp ((θ * phaseA u : ℝ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The boundary of the profile: radius one and the given disc coordinate. -/
theorem push_zero (ρ l θ : ℝ) (z : ℂ) :
    pushRadius ρ l 0 z.re = 1 ∧ pushDisc θ 0 z = z := by
  refine ⟨?_, by simp [pushDisc, phaseA, phaseD, Complex.re_add_im]⟩
  simp [pushRadius, phaseA, phaseB]
  ring

/-- The end of the profile: the depth moved by `q`, and the point at distance `1 / 8`. -/
theorem push_eighth (ρ l θ : ℝ) (z : ℂ) :
    pushRadius ρ l (1 / 8) z.re = ρ + z.re ∧
      pushDisc θ (1 / 8) z =
        (((1 / 8 : ℝ) : ℂ) + z.im * Complex.I) * Complex.exp (θ * Complex.I) := by
  norm_num [pushRadius, pushDisc, phaseA, phaseB, phaseD]

/-- The disc coordinate stays small. -/
theorem norm_pushDisc_le (θ u : ℝ) {z : ℂ} : ‖pushDisc θ u z‖ ≤ 1 / 8 + 2 * ‖z‖ := by
  have hd : phaseD u ∈ Icc (0 : ℝ) 1 := by
    rcases phase_cases u with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> simp_all
  rw [pushDisc, norm_mul, norm_exp_phase, mul_one]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  have h1 : |(1 - phaseD u) * z.re + phaseD u / 8| ≤ |z.re| + 1 / 8 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - phaseD u by linarith [hd.2])]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hd.1])
    · rw [abs_of_nonneg (by linarith [hd.1])]
      linarith [hd.2]
  linarith [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]

/-- A point of the profile at a radius at most `ρ + l` has, in the disc, the coordinates
`(x + s i) e^{iθ}` with `x` at most `1 / 8` in absolute value. -/
theorem pushDisc_eq_of_phaseA {θ u : ℝ} (ha : phaseA u = 1) {z : ℂ} (hz : |z.re| ≤ 1 / 8) :
    pushDisc θ u z = (((1 - phaseD u) * z.re + phaseD u / 8 : ℝ) + z.im * Complex.I) *
        Complex.exp (θ * Complex.I) ∧ |(1 - phaseD u) * z.re + phaseD u / 8| ≤ 1 / 8 := by
  refine ⟨by rw [pushDisc, ha, mul_one], ?_⟩
  have hd : phaseD u ∈ Icc (0 : ℝ) 1 := by
    rcases phase_cases u with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> simp_all
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hd.1 (sub_nonneg.2 hz1), hd.1, hd.2]

/-- The radius is above `ρ + l` exactly on the descent. -/
theorem lt_pushRadius_iff {ρ l u q : ℝ} (hρ : ρ + l < 1) (hq : q < l) :
    ρ + l < pushRadius ρ l u q ↔ phaseA u < 1 := by
  rcases phase_cases u with ⟨ha, hb, -⟩ | ⟨ha, hb, -⟩ | ⟨ha, hb, -⟩
  · simp only [pushRadius, hb, ha, iff_true]
    nlinarith
  · simp only [pushRadius, ha, lt_irrefl, iff_false, not_lt]
    nlinarith [hb.1, hb.2]
  · simp only [pushRadius, ha, hb, lt_irrefl, iff_false, not_lt]
    linarith

/-- For a nonnegative parameter the radius is positive and at most one, and one only at the
boundary. -/
theorem pushRadius_mem {ρ l u q : ℝ} (hρ : ρ + l < 1) (hu : 0 ≤ u) (hq : |q| < l)
    (hρq : |q| < ρ) :
    0 < pushRadius ρ l u q ∧ pushRadius ρ l u q ≤ 1 ∧ (pushRadius ρ l u q = 1 ↔ u = 0) := by
  obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
  obtain ⟨hq3, hq4⟩ := abs_lt.1 hρq
  rcases phase_cases u with ⟨ha, hb, -⟩ | ⟨ha, hb, -⟩ | ⟨ha, hb, -⟩
  · have ha' : phaseA u = 24 * u := by
      rw [phaseA, min_eq_right]
      by_contra h
      rw [phaseA, min_eq_left (not_le.1 h).le] at ha
      exact lt_irrefl _ ha
    simp only [pushRadius, hb]
    rw [ha'] at ha ⊢
    refine ⟨by nlinarith, by nlinarith, fun h => ?_, fun h => by rw [h]; ring⟩
    have : 24 * u * (1 - ρ - l) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h' <;> linarith
  · have hpos : 0 < pushRadius ρ l u q := by
      simp only [pushRadius, ha]
      nlinarith [hb.1, hb.2]
    have hlt : pushRadius ρ l u q < 1 := by
      simp only [pushRadius, ha]
      nlinarith [hb.1, hb.2]
    refine ⟨hpos, hlt.le, iff_of_false hlt.ne fun h => ?_⟩
    rw [h] at ha
    norm_num [phaseA] at ha
  · simp only [pushRadius, ha, hb]
    refine ⟨by linarith, by linarith, iff_of_false (by linarith) fun h => ?_⟩
    rw [h] at ha
    norm_num [phaseA] at ha

/-- The parameters of a point of the profile are determined by its radius and disc coordinate. -/
theorem push_injective {ρ l θ u u' : ℝ} {z z' : ℂ} (hρ : ρ + l < 1) (hl : l ≤ 1 / 8)
    (hu : u ≤ 1 / 8) (hu' : u' ≤ 1 / 8) (hz : |z.re| < l) (hz' : |z'.re| < l)
    (hr : pushRadius ρ l u z.re = pushRadius ρ l u' z'.re)
    (hw : pushDisc θ u z = pushDisc θ u' z') : u = u' ∧ z = z' := by
  obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
  obtain ⟨hz3, hz4⟩ := abs_lt.1 hz'
  by_cases ha : phaseA u < 1
  · have ha' : phaseA u' < 1 := by
      rw [← lt_pushRadius_iff hρ hz4, ← hr]
      exact (lt_pushRadius_iff hρ hz2).2 ha
    rcases phase_cases u with ⟨-, hb, hd⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rcases phase_cases u' with ⟨-, hb', hd'⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · have hA : phaseA u = phaseA u' := by
          simp only [pushRadius, hb, hb'] at hr
          have hne : (1 : ℝ) - ρ - l ≠ 0 := by linarith
          exact mul_left_cancel₀ hne (by linarith)
        refine ⟨by linarith [phase_add u hu, phase_add u' hu'], ?_⟩
        simp only [pushDisc, hd, hd', sub_zero, one_mul, zero_div, add_zero, hA,
          Complex.re_add_im] at hw
        exact mul_right_cancel₀ (Complex.exp_ne_zero _) hw
      · exact absurd h ha'.ne
      · exact absurd h ha'.ne
    · exact absurd h ha.ne
    · exact absurd h ha.ne
  · have ha' : ¬phaseA u' < 1 := by
      rw [← lt_pushRadius_iff hρ hz4, ← hr, lt_pushRadius_iff hρ hz2]
      exact ha
    have hA : phaseA u = 1 := le_antisymm (min_le_left _ _) (not_lt.1 ha)
    have hA' : phaseA u' = 1 := le_antisymm (min_le_left _ _) (not_lt.1 ha')
    obtain ⟨hre, him⟩ : (1 - phaseD u) * z.re + phaseD u / 8 =
        (1 - phaseD u') * z'.re + phaseD u' / 8 ∧ z.im = z'.im := by
      simp only [pushDisc, hA, hA'] at hw
      have h := mul_right_cancel₀ (Complex.exp_ne_zero _) hw
      exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
    have hsum : phaseB u = phaseB u' → phaseD u = phaseD u' → u = u' := fun hb hd => by
      linarith [phase_add u hu, phase_add u' hu']
    simp only [pushRadius, hA, hA'] at hr
    rcases phase_cases u with ⟨h, -⟩ | ⟨-, hb, hd⟩ | ⟨-, hb, hd⟩
    · exact absurd h ha
    · rcases phase_cases u' with ⟨h, -⟩ | ⟨-, hb', hd'⟩ | ⟨-, hb', hd'⟩
      · exact absurd h ha'
      · rw [hd, hd'] at hre
        have hre' : z.re = z'.re := by linarith
        rw [← hre'] at hr
        refine ⟨hsum ?_ (hd.trans hd'.symm), Complex.ext hre' him⟩
        exact mul_left_cancel₀ (show (l - z.re) ≠ 0 by linarith) (by linarith)
      · rw [hd] at hre
        rw [hb'] at hr
        exfalso
        nlinarith [hb.1, hb.2, hd'.1, hd'.2]
    · rcases phase_cases u' with ⟨h, -⟩ | ⟨-, hb', hd'⟩ | ⟨-, hb', hd'⟩
      · exact absurd h ha'
      · rw [hd'] at hre
        rw [hb] at hr
        exfalso
        nlinarith [hb'.1, hb'.2, hd.1, hd.2]
      · rw [hb, hb'] at hr
        have hre' : z.re = z'.re := by linarith
        rw [← hre'] at hre
        refine ⟨hsum (hb.trans hb'.symm) ?_, Complex.ext hre' him⟩
        exact mul_left_cancel₀ (show (1 / 8 - z.re) ≠ 0 by linarith) (by linarith)

end TopologicalFour.SolvableAlgebraic
