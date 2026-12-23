import Canon.Other.Proofs.Manifold.HeegaardSplitting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Polar coordinates in the disc with holes

Polar coordinates about a point of the disc with `g` holes below their centres on the imaginary
axis. Near the centre everything is in the disc; the sector over the `i`th hole meets the disc
just beyond that hole; along the sides of that sector every radius up to there is in the disc; in
the middle of the sector the radius of the centre of the hole is in the hole; far out is outside.

## Main definitions

* `Canon.DiscPolar.axisDepth`, `Canon.DiscPolar.polar`: the centre and the coordinates;
* `Canon.DiscPolar.sectorTime`: the parameter of the ray through a point of the real axis.
-/

noncomputable section

open Real Set Metric
open scoped Real

namespace Canon.DiscPolar

variable {g : ℕ}

/-- The depth of the centre of the polar coordinates. -/
def axisDepth (g : ℕ) : ℝ := 3 * g + 3 / 2

/-- The point at a radius and an angle, measured in turns. -/
def polar (g : ℕ) (r t : ℝ) : ℂ :=
  ⟨r * cos (2 * π * t), r * sin (2 * π * t) - axisDepth g⟩

/-- The parameter of the ray through a point of the real axis. -/
def sectorTime (g : ℕ) (x : ℝ) : ℝ := (π / 2 - arctan (x / axisDepth g)) / (2 * π)

/-- The distance of the centre of the `i`th hole from the centre of the coordinates. -/
def holeDistance (g : ℕ) (i : Fin g) : ℝ := √((3 * ((i : ℝ) + 1)) ^ 2 + axisDepth g ^ 2)

lemma axisDepth_pos (g : ℕ) : 0 < axisDepth g := by
  unfold axisDepth; positivity

lemma sectorTime_mem (g : ℕ) (x : ℝ) : sectorTime g x ∈ Ioo (0 : ℝ) (1 / 2) := by
  have h := arctan_mem_Ioo (x / axisDepth g)
  have := pi_pos
  rw [sectorTime, mem_Ioo, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith [h.1, h.2]

lemma sectorTime_strictAnti (g : ℕ) : StrictAnti (sectorTime g) := fun a b h => by
  have := arctan_strictMono (div_lt_div_of_pos_right h (axisDepth_pos g))
  have := pi_pos
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- A time between those of two rays is that of a ray between them. -/
lemma exists_sectorTime_eq {a b t : ℝ} (ht : t ∈ Icc (sectorTime g b) (sectorTime g a)) :
    ∃ x ∈ Icc a b, sectorTime g x = t := by
  have hD := axisDepth_pos g
  have hlo := (sectorTime_mem g b).1.trans_le ht.1
  have hhi := ht.2.trans_lt (sectorTime_mem g a).2
  have := pi_pos
  have hx : sectorTime g (axisDepth g * tan (π / 2 - 2 * π * t)) = t := by
    rw [sectorTime, mul_div_cancel_left₀ _ hD.ne', arctan_tan (by nlinarith) (by nlinarith)]
    field_simp
    ring
  exact ⟨_, ⟨(sectorTime_strictAnti g).le_iff_ge.1 (hx.trans_le ht.2),
    (sectorTime_strictAnti g).le_iff_ge.1 (ht.1.trans_eq hx.symm)⟩, hx⟩

/-- The direction of the ray through a point of the real axis. -/
lemma cos_sin_sectorTime (g : ℕ) (x : ℝ) :
    cos (2 * π * sectorTime g x) = x / √(x ^ 2 + axisDepth g ^ 2) ∧
      sin (2 * π * sectorTime g x) = axisDepth g / √(x ^ 2 + axisDepth g ^ 2) := by
  have hD := axisDepth_pos g
  rw [sectorTime, mul_div_cancel₀ _ two_pi_pos.ne', cos_pi_div_two_sub, sin_pi_div_two_sub,
    sin_arctan, cos_arctan]
  have : √(x ^ 2 + axisDepth g ^ 2) = axisDepth g * √(1 + (x / axisDepth g) ^ 2) := by
    rw [← sqrt_sq hD.le, ← sqrt_mul (sq_nonneg _)]
    congr 1
    rw [sqrt_sq hD.le]
    field_simp
    ring
  rw [this]
  constructor <;> field_simp

/-- The squared distance of a point from the origin. -/
lemma norm_polar_sq (r t : ℝ) : ‖polar g r t‖ ^ 2 =
    r ^ 2 - 2 * r * axisDepth g * sin (2 * π * t) + axisDepth g ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, polar]
  linear_combination r ^ 2 * sin_sq_add_cos_sq (2 * π * t)

/-- The squared distance of a point from a point of the real axis. -/
lemma norm_polar_sub_sq (r t a : ℝ) : ‖polar g r t - a‖ ^ 2 =
    (r * cos (2 * π * t) - a) ^ 2 + (r * sin (2 * π * t) - axisDepth g) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, polar]
  simp
  ring

/-- A point of the disc off all the closed holes is inside the disc with holes. -/
lemma mem_interior_of_lt {q : ℂ} (h : ‖q‖ < 3 * g + 2)
    (h' : ∀ i : Fin g, 1 < ‖q - ((3 * ((i : ℝ) + 1) : ℝ) : ℂ)‖) :
    q ∈ interior (discWithHoles g) := by
  refine mem_interior.2 ⟨ball (0 : ℂ) (3 * g + 2) \
      ⋃ i : Fin g, closedBall (3 * ((i : ℂ) + 1)) 1,
    sdiff_subset_sdiff ball_subset_closedBall (iUnion_mono fun i => ball_subset_closedBall),
    isOpen_ball.sdiff (isClosed_iUnion_of_finite fun i => isClosed_closedBall), ?_, ?_⟩
  · simpa using h
  · simp only [mem_iUnion, mem_closedBall, not_exists, not_le, dist_eq_norm]
    intro i
    simpa using h' i

/-- Points far out are outside the disc with holes. -/
lemma notMem_of_lt {r : ℝ} (hr : 7 * (g : ℝ) + 7 < r) (t : ℝ) :
    polar g r t ∉ discWithHoles g := by
  intro h
  have h1 : ‖polar g r t‖ ≤ 3 * g + 2 := by simpa [discWithHoles] using h.1
  have h2 : ‖polar g r t‖ ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [norm_polar_sq] at h2
  have := sin_le_one (2 * π * t)
  have := axisDepth_pos g
  have hle : axisDepth g = 3 * g + 3 / 2 := rfl
  have hs : r * axisDepth g * sin (2 * π * t) ≤ r * axisDepth g :=
    mul_le_of_le_one_right (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) g]) this.le)
      (by linarith)
  nlinarith [Nat.cast_nonneg (α := ℝ) g]

/-- Points near the centre are inside the disc with holes. -/
lemma mem_interior_of_le {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ 1 / 4) (t : ℝ) :
    polar g r t ∈ interior (discWithHoles g) := by
  have hD : axisDepth g = 3 * g + 3 / 2 := rfl
  have hg := Nat.cast_nonneg (α := ℝ) g
  have hs1 := sin_le_one (2 * π * t)
  have hs2 := neg_one_le_sin (2 * π * t)
  refine mem_interior_of_lt ?_ fun i => ?_
  · rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), norm_polar_sq]
    nlinarith [mul_nonneg (mul_nonneg h0 (axisDepth_pos g).le)
      (by linarith : 0 ≤ 1 + sin (2 * π * t))]
  · have him : r * sin (2 * π * t) ≤ 1 / 4 := by nlinarith
    rw [← sq_lt_sq₀ zero_le_one (norm_nonneg _), norm_polar_sub_sq]
    nlinarith [sq_nonneg (r * cos (2 * π * t) - 3 * ((i : ℝ) + 1))]

variable (i : Fin g) {x r : ℝ}

/-- The centre of a hole lies between the origin and the last centre. -/
lemma hole_bounds : 3 ≤ 3 * ((i : ℝ) + 1) ∧ 3 * ((i : ℝ) + 1) ≤ 3 * g := by
  have hi : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have := Nat.cast_nonneg (α := ℝ) (i : ℕ)
  constructor <;> linarith

/-- Off the middle of its sector a ray keeps away from a hole. -/
lemma one_lt_of_far {a : ℝ} (hx : |x| ≤ axisDepth g) (ha : 29 / 20 ≤ |x - a|) :
    1 < ‖polar g r (sectorTime g x) - (a : ℂ)‖ := by
  obtain ⟨hc, hs⟩ := cos_sin_sectorTime g x
  have hD := axisDepth_pos g
  set v := √(x ^ 2 + axisDepth g ^ 2) with hv
  have hv0 : 0 < v := sqrt_pos.2 (by positivity)
  have hv2 : v ^ 2 = x ^ 2 + axisDepth g ^ 2 := sq_sqrt (by positivity)
  rw [← sq_lt_sq₀ zero_le_one (norm_nonneg _), norm_polar_sub_sq, hc, hs]
  have key : (axisDepth g * (a - x) / v) ^ 2 ≤
      (r * (x / v) - a) ^ 2 + (r * (axisDepth g / v) - axisDepth g) ^ 2 := by
    have e : (r * (x / v) - a) ^ 2 + (r * (axisDepth g / v) - axisDepth g) ^ 2 =
        (axisDepth g * (a - x) / v) ^ 2 + (r - (a * x + axisDepth g ^ 2) / v) ^ 2 := by
      field_simp
      linear_combination (a ^ 2 + axisDepth g ^ 2 - r ^ 2) * hv2
    rw [e]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine lt_of_lt_of_le ?_ key
  rw [one_pow, div_pow, one_lt_div (by positivity), hv2]
  have hx2 : x ^ 2 ≤ axisDepth g ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos hD])
  have ha2 : (29 / 20 : ℝ) ^ 2 ≤ (a - x) ^ 2 := by
    rw [← sq_abs (a - x), abs_sub_comm]
    exact pow_le_pow_left₀ (by norm_num) ha 2
  nlinarith

variable (hx : |x - 3 * ((i : ℝ) + 1)| ≤ 3 / 2)
include hx

lemma abs_le_axisDepth : |x| ≤ axisDepth g := by
  have := hole_bounds i
  have := abs_le.1 hx
  rw [abs_le, axisDepth]
  constructor <;> linarith

/-- The sector over a hole keeps away from the other holes. -/
lemma one_lt_of_ne {j : Fin g} (hj : j ≠ i) :
    1 < ‖polar g r (sectorTime g x) - ((3 * ((j : ℝ) + 1) : ℝ) : ℂ)‖ := by
  refine one_lt_of_far (abs_le_axisDepth i hx) ?_
  have := abs_le.1 hx
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with h | h
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [abs_of_nonneg] <;> linarith
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [abs_of_nonpos] <;> linarith

/-- In the sector over a hole the disc reaches beyond that hole. -/
lemma norm_lt_of_le (h0 : 0 ≤ r) (hr : r ≤ holeDistance g i + 21 / 20) :
    ‖polar g r (sectorTime g x)‖ < 3 * g + 2 := by
  obtain ⟨-, hs⟩ := cos_sin_sectorTime g x
  have hD := axisDepth_pos g
  have hD4 : 9 / 2 ≤ axisDepth g := by
    have := hole_bounds i
    rw [axisDepth]
    linarith
  rw [show (3 : ℝ) * g + 2 = axisDepth g + 1 / 2 by rw [axisDepth]; ring,
    ← sq_lt_sq₀ (norm_nonneg _) (by positivity), norm_polar_sq, hs]
  set D := axisDepth g
  set v := √(x ^ 2 + D ^ 2)
  have hv0 : 0 < v := sqrt_pos.2 (by positivity)
  have hv2 : v ^ 2 = x ^ 2 + D ^ 2 := sq_sqrt (by positivity)
  have hs0 : (0 : ℝ) < √2 := by positivity
  have hs2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hx2 : x ^ 2 ≤ D ^ 2 := sq_le_sq.2 (by rw [abs_of_pos hD]; exact abs_le_axisDepth i hx)
  have hv : v ≤ √2 * D := by
    rw [← sq_le_sq₀ hv0.le (by positivity), mul_pow, hs2, hv2]
    linarith
  have hs3 : √2 ≤ 71 / 50 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hd : holeDistance g i ≤ √2 * D - 17 / 20 := by
    have hb := hole_bounds i
    have hpos : (0 : ℝ) ≤ √2 * D - 17 / 20 := by
      have : 1 ≤ √2 := one_le_sqrt.2 one_le_two
      nlinarith
    rw [holeDistance, sqrt_le_iff]
    refine ⟨hpos, ?_⟩
    have h3 : 3 * ((i : ℝ) + 1) ≤ D - 3 / 2 := hb.2.trans_eq
      (by show _ = axisDepth g - _; rw [axisDepth]; ring)
    nlinarith [mul_le_mul_of_nonneg_right hs3 hD.le]
  have hr' : r ≤ √2 * D + 1 / 5 := by linarith
  have h2 : √2 * r * D ≤ 2 * r * D * (D / v) := by
    rw [mul_div_assoc', le_div_iff₀ hv0]
    calc √2 * r * D * v ≤ √2 * r * D * (√2 * D) := by gcongr
      _ = √2 ^ 2 * r * D * D := by ring
      _ = 2 * r * D * D := by rw [hs2]
  nlinarith [mul_le_mul_of_nonneg_left hr' h0, mul_le_mul_of_nonneg_right hs3 hD.le]

/-- The sector over a hole, just beyond the hole, is inside the disc with holes. -/
lemma mem_interior_beyond (hr : holeDistance g i + 1 < r) (hr' : r ≤ holeDistance g i + 21 / 20) :
    polar g r (sectorTime g x) ∈ interior (discWithHoles g) := by
  have hd0 : 0 ≤ holeDistance g i := sqrt_nonneg _
  have h0 : 0 ≤ r := by linarith
  refine mem_interior_of_lt (norm_lt_of_le i hx h0 hr') fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · set q := polar g r (sectorTime g x)
    have h1 : ‖q - (-(axisDepth g : ℂ) * Complex.I)‖ = r := by
      rw [← sq_eq_sq₀ (norm_nonneg _) h0, Complex.sq_norm, Complex.normSq_apply]
      simp [q, polar]
      linear_combination r ^ 2 * sin_sq_add_cos_sq (2 * π * sectorTime g x)
    have h2 : ‖((3 * ((j : ℝ) + 1) : ℝ) : ℂ) - (-(axisDepth g : ℂ) * Complex.I)‖ =
        holeDistance g j := by
      rw [holeDistance, Complex.norm_def, Complex.normSq_apply]
      congr 1
      simp
      ring
    have := norm_sub_le_norm_sub_add_norm_sub q ((3 * ((j : ℝ) + 1) : ℝ) : ℂ)
      (-(axisDepth g : ℂ) * Complex.I)
    linarith
  · exact one_lt_of_ne i hx hj

/-- The sides of the sector over a hole are inside the disc up to beyond the hole. -/
lemma mem_interior_side (hx' : 29 / 20 ≤ |x - 3 * ((i : ℝ) + 1)|) (h0 : 0 ≤ r)
    (hr : r ≤ holeDistance g i + 21 / 20) :
    polar g r (sectorTime g x) ∈ interior (discWithHoles g) := by
  refine mem_interior_of_lt (norm_lt_of_le i hx h0 hr) fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · exact one_lt_of_far (abs_le_axisDepth j hx) hx'
  · exact one_lt_of_ne i hx hj

omit hx in
/-- In the middle of a sector the radius of the centre of the hole is in the hole. -/
lemma notMem_middle (hx : |x - 3 * ((i : ℝ) + 1)| ≤ 9 / 20) :
    polar g (holeDistance g i) (sectorTime g x) ∉ discWithHoles g := by
  intro h
  refine h.2 (mem_iUnion.2 ⟨i, ?_⟩)
  rw [mem_ball, dist_eq_norm]
  obtain ⟨hc, hs⟩ := cos_sin_sectorTime g x
  have hD := axisDepth_pos g
  have hd0 : 0 < holeDistance g i := sqrt_pos.2 (by positivity)
  rw [show (3 * ((i : ℂ) + 1)) = ((3 * ((i : ℝ) + 1) : ℝ) : ℂ) by simp,
    ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_polar_sub_sq, hc, hs]
  set c := 3 * ((i : ℝ) + 1)
  set D := axisDepth g
  set v := √(x ^ 2 + D ^ 2)
  set d := holeDistance g i
  have hv0 : 0 < v := sqrt_pos.2 (by positivity)
  have hv2 : v ^ 2 = x ^ 2 + D ^ 2 := sq_sqrt (by positivity)
  have hd2 : d ^ 2 = c ^ 2 + D ^ 2 := sq_sqrt (by positivity)
  have hxc : (x - c) ^ 2 ≤ (9 / 20) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hX : v * (x / v) = x := mul_div_cancel₀ _ hv0.ne'
  have hY : v * (D / v) = D := mul_div_cancel₀ _ hv0.ne'
  have hu : (x / v) ^ 2 + (D / v) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hv2, div_self (by positivity)]
  -- the two unit vectors times `d`, against the two vectors themselves
  have e : ((d * (x / v) - c) ^ 2 + (d * (D / v) - D) ^ 2) * v =
      d * ((x - c) ^ 2 - (v - d) ^ 2) := by
    linear_combination d ^ 2 * v * hu + (d - v) * hd2 + d * hv2 + (-2 * d * c) * hX +
      (-2 * d * D) * hY
  have hvd : d < 4 * v := by
    have h1 : D ≤ v := (le_sqrt hD.le (by positivity)).2 (by nlinarith)
    have h2 : d ≤ 2 * D := sqrt_le_iff.2 ⟨by positivity, by
      have := hole_bounds i
      have : c ≤ D := by show _ ≤ axisDepth g; rw [axisDepth]; linarith
      nlinarith [this]⟩
    linarith
  nlinarith [sq_nonneg (v - d)]

end Canon.DiscPolar
