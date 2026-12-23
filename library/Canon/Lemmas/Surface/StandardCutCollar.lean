import Canon.Lemmas.Surface.StandardCut
import Canon.Lemmas.Surface.StandardHole

/-!
# A collar of the seams of the cut holed disc

The cut holed disc `Surface.StandardCut.disc g` is the closed unit disc with `g` round open
holes removed, cut by the line `re = level g`.  Its seams are the zero set of the profile inside
it: the boundary circles of the holes and the arc of the unit circle to the left of the line.

This file gives an open set of the plane that contains the seams and whose part in the cut holed
disc deforms onto the seams inside itself, with the seams fixed.  The open set is the union of
the open discs of radius `3 / 2` times the radius of the holes about their centres and of the
set `level g < |w|²`; these `g + 1` pieces are pairwise disjoint.  Near a hole the deformation
moves a point along the ray from the centre of the hole, and near the unit circle along the line
through the point `1`.

## Main statements

* `Surface.StandardCut.exists_collar`
-/

open Set Metric Topology

noncomputable section

namespace FundamentalGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial deformation is continuous in the point and the time together, at every point
other than the centre. -/
theorem continuousAt_radialDeform {c w : E} (hw : w ≠ c) (r t : ℝ) :
    ContinuousAt (fun p : E × ℝ => radialDeform c r p.1 p.2) (w, t) := by
  have hn : ‖w - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hw)
  have h1 : ContinuousAt (fun p : E × ℝ => r / ‖p.1 - c‖) (w, t) :=
    continuousAt_const.div (by fun_prop) hn
  unfold radialDeform
  fun_prop

/-- The radial deformation fixes the points of the sphere. -/
theorem radialDeform_of_norm_sub_eq {c w : E} {r : ℝ} (hr : r ≠ 0) (hw : ‖w - c‖ = r) (t : ℝ) :
    radialDeform c r w t = w := by
  rw [radialDeform, hw, div_self hr, mul_one, sub_add_cancel, one_smul, add_sub_cancel]

end FundamentalGroup

namespace Surface.StandardCut

open StandardModel FundamentalGroup

/-! ### The discs about the holes -/

/-- The factor of a hole through the distance to the centre of the hole. -/
theorem hole_eq_norm_sub_holeCentre {g : ℕ} (k : Fin g) (w : ℂ) :
    hole g k w.re w.im = ‖w - (holeCentre g k : ℂ)‖ ^ 2 - holeRadius g ^ 2 :=
  hole_eq_norm_sq k w

/-- The centres of the holes lie between `-1 + 1 / g` and `1 - 1 / g`. -/
theorem abs_holeCentre_le {g : ℕ} (k : Fin g) : |holeCentre g k| ≤ 1 - 1 / (g : ℝ) := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos k)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hk : (k : ℝ) + 1 ≤ g := by exact_mod_cast k.2
  have h1 : 1 / (g : ℝ) ≤ (2 * (k : ℝ) + 1) / g := by
    rw [div_le_div_iff_of_pos_right hg]
    linarith
  have h2 : (2 * (k : ℝ) + 1) / g + 1 / g ≤ 2 := by
    rw [← add_div, div_le_iff₀ hg]
    linarith
  unfold holeCentre
  rw [abs_le]
  constructor <;> linarith

/-- The abscissa `1 - 1 / (2 g)` lies to the left of the level of the cut. -/
theorem one_sub_lt_level {g : ℕ} (hg : 0 < g) : 1 - 1 / (2 * (g : ℝ)) < level g := by
  have hg' : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have h : 9 * param g ^ 2 < 1 / (2 * (g : ℝ)) := by
    unfold param
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith [lt_level g]

/-- A point at distance less than `3 / 2` radii from the centre of a hole has norm less than the
level of the cut. -/
theorem norm_lt_level_of_mem_ball {g : ℕ} {k : Fin g} {w : ℂ}
    (hw : w ∈ ball (holeCentre g k : ℂ) (3 / 2 * holeRadius g)) : ‖w‖ < level g := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos k)
  rw [mem_ball, dist_eq_norm] at hw
  have h1 : ‖w‖ ≤ ‖w - (holeCentre g k : ℂ)‖ + ‖(holeCentre g k : ℂ)‖ := by
    simpa using norm_add_le (w - (holeCentre g k : ℂ)) (holeCentre g k : ℂ)
  have h2 : ‖(holeCentre g k : ℂ)‖ ≤ 1 - 1 / (g : ℝ) := by
    rw [Complex.norm_real]
    exact abs_holeCentre_le k
  have h3 : 3 / 2 * holeRadius g = 1 / (2 * (g : ℝ)) := by
    unfold holeRadius
    field_simp
  have h4 : 1 / (g : ℝ) = 2 * (1 / (2 * (g : ℝ))) := by
    field_simp
  linarith [one_sub_lt_level (Fin.pos k)]

/-- A point at distance less than `3 / 2` radii from the centre of a hole is at distance more
than `3 / 2` radii from the centre of every other hole. -/
theorem lt_norm_sub_of_mem_ball {g : ℕ} {k j : Fin g} (hkj : k ≠ j) {w : ℂ}
    (hw : w ∈ ball (holeCentre g k : ℂ) (3 / 2 * holeRadius g)) :
    3 / 2 * holeRadius g < ‖w - (holeCentre g j : ℂ)‖ := by
  rw [mem_ball, dist_eq_norm] at hw
  have h1 : 3 * holeRadius g < |holeCentre g k - holeCentre g j| :=
    three_radius_lt_abs_centre_sub hkj
  have h2 : ‖(holeCentre g k : ℂ) - (holeCentre g j : ℂ)‖ =
      |holeCentre g k - holeCentre g j| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h3 := dist_triangle (holeCentre g k : ℂ) w (holeCentre g j : ℂ)
  rw [dist_comm (holeCentre g k : ℂ) w, dist_eq_norm, dist_eq_norm, dist_eq_norm, h2] at h3
  linarith

/-- A point at distance less than `3 / 2` radii from the centre of a hole satisfies
`|w|² < level g`. -/
theorem re_sq_add_im_sq_lt_level_of_mem_ball {g : ℕ} {k : Fin g} {w : ℂ}
    (hw : w ∈ ball (holeCentre g k : ℂ) (3 / 2 * holeRadius g)) :
    w.re ^ 2 + w.im ^ 2 < level g := by
  have h := norm_lt_level_of_mem_ball hw
  have h1 := level_lt_one g
  have h2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h2]
  nlinarith [norm_nonneg w, mul_nonneg (norm_nonneg w) (sub_nonneg.2 (h.le.trans h1.le))]

/-- Where `level g < |v|²` the factor of every hole is non-negative. -/
theorem hole_nonneg_of_level_lt {g : ℕ} (i : Fin g) {v : ℂ}
    (hv : level g < v.re ^ 2 + v.im ^ 2) : 0 ≤ hole g i v.re v.im := by
  by_contra h
  have h' : hole g i v.re v.im < 0 := not_le.1 h
  have hr := holeRadius_pos i
  rw [hole_eq_norm_sub_holeCentre, sub_neg] at h'
  have h1 : v ∈ ball (holeCentre g i : ℂ) (3 / 2 * holeRadius g) := by
    rw [mem_ball, dist_eq_norm]
    linarith [lt_of_pow_lt_pow_left₀ 2 hr.le h']
  exact absurd (re_sq_add_im_sq_lt_level_of_mem_ball h1) (not_lt.2 hv.le)

/-- A point of the cut holed disc is at distance at least one radius from the centre of every
hole. -/
theorem holeRadius_le_norm_sub {g : ℕ} (k : Fin g) {w : ℂ} (hw : w ∈ disc g) :
    holeRadius g ≤ ‖w - (holeCentre g k : ℂ)‖ := by
  have h := (profile_nonneg_iff.1 hw.1).2 k
  rw [hole_eq_norm_sub_holeCentre, sub_nonneg] at h
  exact (sq_le_sq₀ (holeRadius_pos k).le (norm_nonneg _)).1 h

/-- A point at distance at least one and less than `3 / 2` radii from the centre of a hole lies in
the cut holed disc. -/
theorem mem_disc_of_mem_ball {g : ℕ} {k : Fin g} {v : ℂ}
    (hv : v ∈ ball (holeCentre g k : ℂ) (3 / 2 * holeRadius g))
    (hr : holeRadius g ≤ ‖v - (holeCentre g k : ℂ)‖) : v ∈ disc g := by
  have h1 := norm_lt_level_of_mem_ball hv
  have h2 := re_sq_add_im_sq_lt_level_of_mem_ball hv
  have h3 := level_lt_one g
  refine ⟨profile_nonneg_iff.2 ⟨by linarith, fun i => ?_⟩, (Complex.re_le_norm v).trans h1.le⟩
  rw [hole_eq_norm_sub_holeCentre, sub_nonneg]
  rcases eq_or_ne k i with rfl | hki
  · exact (sq_le_sq₀ (holeRadius_pos k).le (norm_nonneg _)).2 hr
  · have h4 := lt_norm_sub_of_mem_ball hki hv
    have h5 := holeRadius_pos i
    exact (sq_le_sq₀ h5.le (norm_nonneg _)).2 (by linarith)

/-- The zero set of the factor of a hole is the circle of one radius about its centre. -/
theorem norm_sub_holeCentre_eq {g : ℕ} {k : Fin g} {w : ℂ} (h : hole g k w.re w.im = 0) :
    ‖w - (holeCentre g k : ℂ)‖ = holeRadius g := by
  rw [hole_eq_norm_sub_holeCentre, sub_eq_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (holeRadius_pos k).le).1 h

/-- The radial deformation about a hole keeps the part of the cut holed disc at distance less
than `3 / 2` radii from the centre of the hole inside itself. -/
theorem radialDeform_mem_ball_inter_disc {g : ℕ} {k : Fin g} {w : ℂ}
    (hw : w ∈ ball (holeCentre g k : ℂ) (3 / 2 * holeRadius g)) (hd : w ∈ disc g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    radialDeform (holeCentre g k : ℂ) (holeRadius g) w t ∈
      ball (holeCentre g k : ℂ) (3 / 2 * holeRadius g) ∩ disc g := by
  have hr := holeRadius_pos k
  have h1 := holeRadius_le_norm_sub k hd
  have hne : w ≠ (holeCentre g k : ℂ) := by
    rintro rfl
    rw [sub_self, norm_zero] at h1
    exact absurd h1 (not_le.2 hr)
  have h2 := norm_radialDeform_sub hr.le hne ht.1 ht.2
  rw [mem_ball, dist_eq_norm] at hw
  have h3 : radialDeform (holeCentre g k : ℂ) (holeRadius g) w t ∈
      ball (holeCentre g k : ℂ) (3 / 2 * holeRadius g) := by
    rw [mem_ball, dist_eq_norm, h2]
    nlinarith [mul_le_mul_of_nonneg_left h1 ht.1]
  refine ⟨h3, mem_disc_of_mem_ball h3 ?_⟩
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht.2)]

/-! ### The deformation near the unit circle -/

/-- The factor by which the vector from the point `1` to `w` is multiplied to reach the unit
circle: the line through `1` and `w` meets the unit circle again at
`1 + outerFactor w * (w - 1)`. -/
def outerFactor (w : ℂ) : ℝ := 2 * (1 - w.re) / ((w.re - 1) ^ 2 + w.im ^ 2)

/-- The deformation of the plane without the point `1` towards the unit circle along the lines
through `1`: at time `t` the point `w` has moved to
`1 + (1 - t + t * outerFactor w) * (w - 1)`. -/
def outerDeform (w : ℂ) (t : ℝ) : ℂ := 1 + ((1 - t + t * outerFactor w : ℝ) : ℂ) * (w - 1)

/-- The real part along the deformation towards the unit circle. -/
theorem outerDeform_re (w : ℂ) (t : ℝ) :
    (outerDeform w t).re = 1 + (1 - t + t * outerFactor w) * (w.re - 1) := by
  simp [outerDeform]

/-- The imaginary part along the deformation towards the unit circle. -/
theorem outerDeform_im (w : ℂ) (t : ℝ) :
    (outerDeform w t).im = (1 - t + t * outerFactor w) * w.im := by
  simp [outerDeform]

/-- At time zero the deformation towards the unit circle is the identity. -/
theorem outerDeform_zero (w : ℂ) : outerDeform w 0 = w := by
  simp [outerDeform]

/-- The square of the distance to the point `1` is positive to the left of the line `re = 1`. -/
theorem sub_one_sq_add_sq_pos {w : ℂ} (hw : w.re < 1) : 0 < (w.re - 1) ^ 2 + w.im ^ 2 := by
  nlinarith [sq_nonneg w.im, mul_pos (sub_pos.2 hw) (sub_pos.2 hw)]

/-- The defining property of the factor: the point `1 + outerFactor w * (w - 1)` is on the unit
circle. -/
theorem outerFactor_mul {w : ℂ} (hw : w.re < 1) :
    outerFactor w * ((w.re - 1) ^ 2 + w.im ^ 2) = 2 * (1 - w.re) := by
  have hD := (sub_one_sq_add_sq_pos hw).ne'
  unfold outerFactor
  field_simp

/-- In the closed unit disc the factor is at least `1`. -/
theorem one_le_outerFactor {w : ℂ} (hw : w.re < 1) (h1 : w.re ^ 2 + w.im ^ 2 ≤ 1) :
    1 ≤ outerFactor w := by
  unfold outerFactor
  rw [le_div_iff₀ (sub_one_sq_add_sq_pos hw)]
  nlinarith

/-- Along the deformation towards the unit circle of a point `w` of the closed unit disc with
`re w < 1` and `re w ≤ |w|²`, the real part does not increase, the norm does not decrease, and
the point stays in the closed unit disc. -/
theorem outerDeform_bounds {w : ℂ} (hw : w.re < 1) (h1 : w.re ^ 2 + w.im ^ 2 ≤ 1)
    (h2 : w.re ≤ w.re ^ 2 + w.im ^ 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (outerDeform w t).re ≤ w.re ∧
      w.re ^ 2 + w.im ^ 2 ≤ (outerDeform w t).re ^ 2 + (outerDeform w t).im ^ 2 ∧
      (outerDeform w t).re ^ 2 + (outerDeform w t).im ^ 2 ≤ 1 := by
  have hD := sub_one_sq_add_sq_pos hw
  have hl := one_le_outerFactor hw h1
  have hm := outerFactor_mul hw
  rw [outerDeform_re, outerDeform_im]
  set l := outerFactor w
  set m := 1 - t + t * l with hm_def
  have hm1 : 1 ≤ m := by nlinarith [mul_nonneg ht.1 (sub_nonneg.2 hl)]
  have hml : m ≤ l := by nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hl)]
  have h3 : m * ((w.re - 1) ^ 2 + w.im ^ 2) ≤ 2 * (1 - w.re) := by
    rw [← hm]
    exact mul_le_mul_of_nonneg_right hml hD.le
  have h4 : (w.re - 1) ^ 2 + w.im ^ 2 ≤ m * ((w.re - 1) ^ 2 + w.im ^ 2) :=
    le_mul_of_one_le_left hD.le hm1
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 hm1) (sub_nonneg.2 hw.le)]
  · have h5 : 0 ≤ (m - 1) * ((m + 1) * ((w.re - 1) ^ 2 + w.im ^ 2) - 2 * (1 - w.re)) :=
      mul_nonneg (sub_nonneg.2 hm1) (by nlinarith)
    nlinarith
  · have h5 : 0 ≤ m * (2 * (1 - w.re) - m * ((w.re - 1) ^ 2 + w.im ^ 2)) :=
      mul_nonneg (by linarith) (sub_nonneg.2 h3)
    nlinarith

/-- At time one the deformation towards the unit circle ends on the unit circle. -/
theorem outerDeform_one_sq {w : ℂ} (hw : w.re < 1) :
    (outerDeform w 1).re ^ 2 + (outerDeform w 1).im ^ 2 = 1 := by
  have hm := outerFactor_mul hw
  rw [outerDeform_re, outerDeform_im]
  linear_combination outerFactor w * hm

/-- The deformation towards the unit circle fixes the points of the unit circle. -/
theorem outerDeform_of_sq_eq_one {w : ℂ} (hw : w.re < 1) (h1 : w.re ^ 2 + w.im ^ 2 = 1)
    (t : ℝ) : outerDeform w t = w := by
  have hD : (w.re - 1) ^ 2 + w.im ^ 2 = 2 * (1 - w.re) := by linear_combination h1
  have hl : outerFactor w = 1 := by
    unfold outerFactor
    rw [hD, div_self (by linarith)]
  have ht : (1 - t + t * 1 : ℝ) = 1 := by ring
  rw [outerDeform, hl, ht, Complex.ofReal_one, one_mul, add_sub_cancel]

/-- The deformation towards the unit circle is continuous in the point and the time together,
at every point to the left of the line `re = 1`. -/
theorem continuousAt_outerDeform {w : ℂ} (hw : w.re < 1) (t : ℝ) :
    ContinuousAt (fun p : ℂ × ℝ => outerDeform p.1 p.2) (w, t) := by
  have hD := (sub_one_sq_add_sq_pos hw).ne'
  have h1 : ContinuousAt (fun p : ℂ × ℝ => outerFactor p.1) (w, t) := by
    unfold outerFactor
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hD
  unfold outerDeform
  fun_prop

/-! ### The collar -/

/-- The collar of the seams of the cut holed disc: the union of the open discs of radius `3 / 2`
radii about the centres of the holes and of the set `level g < |w|²`. -/
def collar (g : ℕ) : Set ℂ :=
  (⋃ k : Fin g, ball (holeCentre g k : ℂ) (3 / 2 * holeRadius g)) ∪
    {w | level g < w.re ^ 2 + w.im ^ 2}

open Classical in
/-- The deformation of the collar onto the seams: towards the unit circle along the lines
through `1` where `level g < |w|²`, and along the rays from the centre of a hole on the disc of
radius `3 / 2` radii about it. -/
def collarDeform (g : ℕ) (p : ℂ × ℝ) : ℂ :=
  if level g < p.1.re ^ 2 + p.1.im ^ 2 then outerDeform p.1 p.2
  else if h : ∃ k : Fin g, p.1 ∈ ball (holeCentre g k : ℂ) (3 / 2 * holeRadius g) then
    radialDeform (holeCentre g h.choose : ℂ) (holeRadius g) p.1 p.2
  else p.1

/-- The collar is open. -/
theorem isOpen_collar (g : ℕ) : IsOpen (collar g) :=
  (isOpen_iUnion fun _ => isOpen_ball).union (isOpen_lt continuous_const (by fun_prop))

/-- The deformation of the collar where `level g < |w|²`. -/
theorem collarDeform_of_level_lt {g : ℕ} {w : ℂ} (h : level g < w.re ^ 2 + w.im ^ 2) (t : ℝ) :
    collarDeform g (w, t) = outerDeform w t :=
  if_pos h

/-- The deformation of the collar near a hole. -/
theorem collarDeform_of_mem_ball {g : ℕ} {k : Fin g} {w : ℂ}
    (hw : w ∈ ball (holeCentre g k : ℂ) (3 / 2 * holeRadius g)) (t : ℝ) :
    collarDeform g (w, t) = radialDeform (holeCentre g k : ℂ) (holeRadius g) w t := by
  have h1 : ¬ level g < w.re ^ 2 + w.im ^ 2 :=
    not_lt.2 (re_sq_add_im_sq_lt_level_of_mem_ball hw).le
  have h2 : ∃ j : Fin g, w ∈ ball (holeCentre g j : ℂ) (3 / 2 * holeRadius g) := ⟨k, hw⟩
  have h3 : h2.choose = k := by
    by_contra hne
    have h4 := lt_norm_sub_of_mem_ball hne h2.choose_spec
    rw [mem_ball, dist_eq_norm] at hw
    linarith
  rw [collarDeform, if_neg h1, dif_pos h2, h3]

/-- **A collar of the seams of the cut holed disc.**  There is an open set `N` of the plane
containing the seams (the zero set of the profile in the cut holed disc) and a deformation of
`N ∩ disc g` inside itself, from the identity to a map into the seams, which fixes the seams. -/
theorem exists_collar (g : ℕ) :
    ∃ (N : Set ℂ) (Φ : ℂ × ℝ → ℂ), IsOpen N ∧
      (∀ w ∈ disc g, profile g w.re w.im = 0 → w ∈ N) ∧
      ContinuousOn Φ ((N ∩ disc g) ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ w ∈ N ∩ disc g, Φ (w, 0) = w) ∧
      (∀ w ∈ N ∩ disc g, ∀ t ∈ Icc (0 : ℝ) 1, Φ (w, t) ∈ N ∩ disc g) ∧
      (∀ w ∈ N ∩ disc g, profile g (Φ (w, 1)).re (Φ (w, 1)).im = 0) ∧
      ∀ w ∈ disc g, profile g w.re w.im = 0 → ∀ t ∈ Icc (0 : ℝ) 1, Φ (w, t) = w := by
  have hL := level_lt_one g
  -- a point of the cut holed disc with `level g < |w|²`
  have hout : ∀ w ∈ disc g, level g < w.re ^ 2 + w.im ^ 2 →
      w.re < 1 ∧ w.re ^ 2 + w.im ^ 2 ≤ 1 ∧ w.re ≤ w.re ^ 2 + w.im ^ 2 := fun w hd hO =>
    ⟨lt_of_le_of_lt hd.2 hL, by linarith [(profile_nonneg_iff.1 hd.1).1], hd.2.trans hO.le⟩
  -- a point of the cut holed disc near a hole is not its centre
  have hne : ∀ (k : Fin g) (w : ℂ), w ∈ disc g → w ≠ (holeCentre g k : ℂ) := by
    rintro k w hd rfl
    have h := holeRadius_le_norm_sub k hd
    rw [sub_self, norm_zero] at h
    exact absurd h (not_le.2 (holeRadius_pos k))
  refine ⟨collar g, collarDeform g, isOpen_collar g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hd h0
    rcases profile_eq_zero_iff.1 h0 with h | ⟨k, hk⟩
    · exact Or.inr (show level g < w.re ^ 2 + w.im ^ 2 by linarith)
    · refine Or.inl (mem_iUnion.2 ⟨k, ?_⟩)
      rw [mem_ball, dist_eq_norm, norm_sub_holeCentre_eq hk]
      linarith [holeRadius_pos k]
  · rintro ⟨w, t⟩ ⟨⟨hN, hd⟩, -⟩
    apply ContinuousAt.continuousWithinAt
    rcases hN with hB | hO
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hB
      refine (continuousAt_radialDeform (hne k w hd) (holeRadius g) t).congr ?_
      have hU : ball (holeCentre g k : ℂ) (3 / 2 * holeRadius g) ×ˢ (univ : Set ℝ) ∈ 𝓝 (w, t) :=
        (isOpen_ball.prod isOpen_univ).mem_nhds ⟨hk, mem_univ t⟩
      filter_upwards [hU] with p hp
      exact (collarDeform_of_mem_ball hp.1 p.2).symm
    · refine (continuousAt_outerDeform (hout w hd hO).1 t).congr ?_
      have hU : {p : ℂ × ℝ | level g < p.1.re ^ 2 + p.1.im ^ 2} ∈ 𝓝 (w, t) :=
        (isOpen_lt continuous_const (by fun_prop)).mem_nhds hO
      filter_upwards [hU] with p hp
      exact (collarDeform_of_level_lt hp p.2).symm
  · rintro w ⟨hB | hO, hd⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hB
      rw [collarDeform_of_mem_ball hk, radialDeform_zero]
    · rw [collarDeform_of_level_lt hO, outerDeform_zero]
  · rintro w ⟨hB | hO, hd⟩ t ht
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hB
      rw [collarDeform_of_mem_ball hk]
      obtain ⟨h1, h2⟩ := radialDeform_mem_ball_inter_disc hk hd ht
      exact ⟨Or.inl (mem_iUnion.2 ⟨k, h1⟩), h2⟩
    · rw [collarDeform_of_level_lt hO]
      obtain ⟨hw1, hw2, hw3⟩ := hout w hd hO
      obtain ⟨b1, b2, b3⟩ := outerDeform_bounds hw1 hw2 hw3 ht
      have hO' : level g < (outerDeform w t).re ^ 2 + (outerDeform w t).im ^ 2 :=
        lt_of_lt_of_le hO b2
      exact ⟨Or.inr hO', profile_nonneg_iff.2 ⟨by linarith, fun i =>
        hole_nonneg_of_level_lt i hO'⟩, b1.trans hd.2⟩
  · rintro w ⟨hB | hO, hd⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hB
      rw [collarDeform_of_mem_ball hk]
      refine profile_eq_zero_iff.2 (Or.inr ⟨k, ?_⟩)
      rw [hole_eq_norm_sub_holeCentre,
        norm_radialDeform_sub (holeRadius_pos k).le (hne k w hd) zero_le_one le_rfl]
      ring
    · rw [collarDeform_of_level_lt hO]
      exact profile_eq_zero_iff.2 (Or.inl (by linarith [outerDeform_one_sq (hout w hd hO).1]))
  · intro w hd h0 t _
    rcases profile_eq_zero_iff.1 h0 with h | ⟨k, hk⟩
    · have hO : level g < w.re ^ 2 + w.im ^ 2 := by linarith
      rw [collarDeform_of_level_lt hO]
      exact outerDeform_of_sq_eq_one (hout w hd hO).1 (by linarith) t
    · have hn := norm_sub_holeCentre_eq hk
      have hr := holeRadius_pos k
      have hB : w ∈ ball (holeCentre g k : ℂ) (3 / 2 * holeRadius g) := by
        rw [mem_ball, dist_eq_norm, hn]
        linarith
      rw [collarDeform_of_mem_ball hB]
      exact radialDeform_of_norm_sub_eq hr.ne' hn t

end Surface.StandardCut
