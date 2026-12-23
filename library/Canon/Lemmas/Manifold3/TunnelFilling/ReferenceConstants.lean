/-
The measurements of a reference solid torus with tunnels across its hole.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Manifold3.TunnelFilling.Bend
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Measurements of the reference configuration

The reference configuration with `t` tunnels is a solid torus of outer radius `1` and inner
radius `1 - 2 r`, `r = 1 / (3 (t + 1))`, with tunnels along the chords `x = gap t i` of its hole.
The parts of the line `y = z = 0` left free are the holes of the standard handlebody of genus
`t + 1`: the intervals of radius `r` about the points `centre t j`.

## Main results

* `Manifold3.TunnelFilling.hole_iff`: the free parts of the line are the holes.
-/

noncomputable section

namespace Manifold3.TunnelFilling

variable {t : ℕ}

/-- The radius of the holes of the standard handlebody of genus `t + 1`. -/
def rad (t : ℕ) : ℝ := 1 / (3 * ((t : ℝ) + 1))

/-- The inner radius of the reference solid torus. -/
def inner (t : ℕ) : ℝ := 1 - 2 * rad t

/-- The difference of the squares of the radii of the reference solid torus. -/
def margin (t : ℕ) : ℝ := 1 - inner t ^ 2

/-- The position of the `i`-th chord. -/
def gap (t : ℕ) (i : Fin t) : ℝ := -1 + 6 * rad t * ((i : ℝ) + 1)

/-- The centre of the `j`-th hole of the standard handlebody of genus `t + 1`. -/
def centre (t : ℕ) (j : Fin (t + 1)) : ℝ := -1 + 3 * rad t * (2 * (j : ℝ) + 1)

/-- The square of the width of a tunnel. -/
def widthSq (t : ℕ) : ℝ := (2 * rad t) ^ 2 / bendSq (5 / 4) (1 / 2)

/-- The square of the height of a tunnel. -/
def heightSq (t : ℕ) : ℝ := margin t ^ 2 / 25

/-- The bound on the squared longitudinal coordinate of the charts of the tunnels. -/
def reach (t : ℕ) : ℝ := 1 + margin t ^ 2 / 16

/-- The radius of the holes is positive. -/
theorem rad_pos (t : ℕ) : 0 < rad t := by unfold rad; positivity

/-- Three times the number of holes times their radius is one. -/
theorem mul_rad (t : ℕ) : 3 * ((t : ℝ) + 1) * rad t = 1 := by
  unfold rad
  field_simp

/-- The radius of the holes is at most one third. -/
theorem rad_le (t : ℕ) : rad t ≤ 1 / 3 := by
  have := mul_rad t
  nlinarith [rad_pos t, mul_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ t) (rad_pos t).le]

/-- The inner radius is positive. -/
theorem inner_pos (t : ℕ) : 0 < inner t := by
  have := rad_le t
  unfold inner
  linarith

/-- The inner radius is less than one. -/
theorem inner_lt_one (t : ℕ) : inner t < 1 := by
  have := rad_pos t
  unfold inner
  exact sub_lt_self _ (mul_pos zero_lt_two this)

/-- The difference of the squared radii is positive. -/
theorem margin_pos (t : ℕ) : 0 < margin t := by
  have := inner_pos t
  have := inner_lt_one t
  unfold margin
  nlinarith

/-- The difference of the squared radii is at most one. -/
theorem margin_le_one (t : ℕ) : margin t ≤ 1 := by
  unfold margin
  exact sub_le_self _ (sq_nonneg (inner t))

/-- The height of a tunnel is positive. -/
theorem heightSq_pos (t : ℕ) : 0 < heightSq t := by
  have := margin_pos t
  unfold heightSq
  positivity

/-- The bound on the longitudinal coordinate exceeds one. -/
theorem one_lt_reach (t : ℕ) : 1 < reach t := by
  have := margin_pos t
  unfold reach
  nlinarith

/-- The value of the bend at one half lies between two thirds and one. -/
theorem bend_half_mem : 2 / 3 ≤ bendSq (5 / 4) (1 / 2) ∧ bendSq (5 / 4) (1 / 2) < 1 := by
  constructor
  · rw [bendSq, le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    have : √((1 / 2 : ℝ) ^ 2 + ((5 / 4) ^ 2 - 1)) ≤ 15 / 16 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  · have h := strictMono_bendSq (K := 5 / 4) (by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    rwa [bendSq_one (by norm_num)] at h

/-- The width of a tunnel is positive. -/
theorem widthSq_pos (t : ℕ) : 0 < widthSq t := by
  have := rad_pos t
  have := bend_half_mem.1
  unfold widthSq
  positivity

/-- The width of a tunnel is at most `√6` radii. -/
theorem widthSq_le (t : ℕ) : widthSq t ≤ 6 * rad t ^ 2 := by
  have h := bend_half_mem.1
  rw [widthSq, div_le_iff₀ (lt_of_lt_of_le (by norm_num) h)]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (rad t))]

/-- The chords are six radii away from the ends. -/
theorem abs_gap_le (i : Fin t) : |gap t i| ≤ 1 - 6 * rad t := by
  have hr := rad_pos t
  have h := mul_rad t
  have hi : (i : ℝ) + 1 ≤ t := by exact_mod_cast i.2
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  unfold gap
  rw [abs_le]
  constructor <;> nlinarith

/-- Different chords are six radii apart. -/
theorem le_abs_gap_sub {i j : Fin t} (h : i ≠ j) : 6 * rad t ≤ |gap t i - gap t j| := by
  have hr := rad_pos t
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    have h2 : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := fun h3 => h (Fin.ext (by omega))
    exact_mod_cast Int.one_le_abs h2
  rw [show gap t i - gap t j = 6 * rad t * ((i : ℝ) - j) by unfold gap; ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 6 * rad t)]
  nlinarith

/-- The centres are the centres of the standard handlebody. -/
theorem centre_eq (j : Fin (t + 1)) :
    centre t j = -1 + (2 * (j : ℝ) + 1) / ((t + 1 : ℕ) : ℝ) := by
  unfold centre rad
  push_cast
  field_simp

/-- The radius is the radius of the standard handlebody. -/
theorem rad_eq (t : ℕ) : rad t = 1 / (3 * ((t + 1 : ℕ) : ℝ)) := by
  unfold rad
  push_cast
  rfl

/-- The centres of the holes are one radius inside the inner circle. -/
theorem abs_centre_le (j : Fin (t + 1)) : |centre t j| ≤ 1 - 3 * rad t := by
  have hr := rad_pos t
  have h := mul_rad t
  have hj : (j : ℝ) ≤ t := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  unfold centre
  rw [abs_le]
  constructor <;> nlinarith

/-- Different holes are six radii apart. -/
theorem le_abs_centre_sub {i j : Fin (t + 1)} (h : i ≠ j) :
    6 * rad t ≤ |centre t i - centre t j| := by
  have hr := rad_pos t
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    have h2 : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := fun h3 => h (Fin.ext (by omega))
    exact_mod_cast Int.one_le_abs h2
  rw [show centre t i - centre t j = 6 * rad t * ((i : ℝ) - j) by unfold centre; ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 6 * rad t)]
  exact le_mul_of_one_le_right (mul_nonneg (by norm_num) hr.le) h1

/-- **The free parts of the line are the holes.**  A point inside the inner circle is more than
two radii away from every chord exactly when it is less than one radius away from a centre. -/
theorem hole_iff {x : ℝ} :
    (|x| < inner t ∧ ∀ i, 2 * rad t < |x - gap t i|) ↔ ∃ j, |x - centre t j| < rad t := by
  have hr := rad_pos t
  have hn := mul_rad t
  constructor
  · rintro ⟨hx, hgap⟩
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    unfold inner at hx1 hx2
    set k := ⌊(x + 1) / (6 * rad t)⌋ with hk
    have hk1 := Int.floor_le ((x + 1) / (6 * rad t))
    have hk2 := Int.lt_floor_add_one ((x + 1) / (6 * rad t))
    rw [← hk, le_div_iff₀ (by positivity)] at hk1
    rw [← hk, div_lt_iff₀ (by positivity)] at hk2
    have hk0 : 0 ≤ k := Int.floor_nonneg.2 (div_nonneg (by linarith) (by positivity))
    have hkt : k ≤ t := by
      have : (k : ℝ) < (t : ℝ) + 1 := by
        by_contra h
        rw [not_lt] at h
        nlinarith
      have : k < (t : ℤ) + 1 := by exact_mod_cast this
      omega
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hk0
    rw [ha] at hk1 hk2 hkt
    push_cast at hk1 hk2
    have hat : a ≤ t := by omega
    refine ⟨⟨a, Nat.lt_succ_of_le hat⟩, abs_lt.2 ⟨?_, ?_⟩⟩
    · rcases Nat.eq_zero_or_pos a with ha0 | ha0
      · simp only [centre, ha0, Nat.cast_zero]
        linarith
      · have h := hgap ⟨a - 1, by omega⟩
        have hc : ((a - 1 : ℕ) : ℝ) + 1 = a := by
          rw [Nat.cast_sub ha0]
          simp
        simp only [gap, hc] at h
        rw [abs_of_nonneg (by linarith)] at h
        simp only [centre]
        linarith
    · rcases hat.eq_or_lt with hat' | hat'
      · simp only [centre, hat']
        nlinarith
      · have h := hgap ⟨a, hat'⟩
        simp only [gap] at h
        rw [abs_of_nonpos (by linarith)] at h
        simp only [centre]
        linarith
  · rintro ⟨j, hj⟩
    have hcj := abs_le.1 (abs_centre_le j)
    obtain ⟨h1, h2⟩ := abs_lt.1 hj
    refine ⟨abs_lt.2 ⟨by unfold inner; linarith, by unfold inner; linarith⟩, fun i => ?_⟩
    unfold centre at h1 h2
    unfold gap
    rw [lt_abs]
    rcases lt_or_ge (i : ℕ) j with hij | hij
    · have : (i : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
      left
      nlinarith
    · have : ((j : ℕ) : ℝ) ≤ i := by exact_mod_cast hij
      right
      nlinarith

end Manifold3.TunnelFilling
