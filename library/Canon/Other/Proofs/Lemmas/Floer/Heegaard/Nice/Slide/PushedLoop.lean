import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.CappedLoop
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.LineDisplacement
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The capped loop pushed across the centre

A displacement along the axis, supported near the centre, pushes the capped loop across the
centre. The pushed loop is deformed to the circle of radius three along lines parallel to the
axis, within the part of the plane which a site of a slide sees.

## Main definitions

* `Canon.Floer.Heegaard.Slide.capDomain`: the part of the plane seen by a site;
* `Canon.Floer.Heegaard.Slide.pushPoint`: the displacement;
* `Canon.Floer.Heegaard.Slide.capFamily`: the deformation.

## Main results

* `Canon.Floer.Heegaard.Slide.IsPushParameter.capFamily_zero`: it starts at the pushed loop;
* `Canon.Floer.Heegaard.Slide.IsPushParameter.range_capFamily_one`: it ends at the circle.
-/

open Set Filter Function
open scoped ContDiff Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.Slide

/-- The points of the capped plane whose angle and three less their radius lie in the domain of a
site, without the centre. -/
def capDomain (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | w ≠ 0 ∧
    ((Complex.orthonormalBasisOneI.repr.symm w).arg / (2 * π), 3 - ‖w‖) ∈ bridgeDomain r}

variable {r d η : ℝ}

theorem norm_sq_plane (w : EuclideanSpace ℝ (Fin 2)) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

theorem mem_capDomain_of_lt_one {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) (h : ‖w‖ < 1) :
    w ∈ capDomain r :=
  ⟨hw, Or.inr (Or.inl (show 2 < 3 - ‖w‖ by linarith))⟩

theorem mem_capDomain_of_two_lt {w : EuclideanSpace ℝ (Fin 2)} (h : 2 < ‖w‖) :
    w ∈ capDomain r :=
  ⟨fun e => by rw [e, norm_zero] at h; linarith, Or.inl (show 3 - ‖w‖ < 1 by linarith)⟩

/-- A narrow cone about the half axis lies in the domain. -/
theorem mem_capDomain_of_cone (hr : 0 < r) {w : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < w 0)
    (h : |w 1| < 4 * r * w 0) : w ∈ capDomain r := by
  refine ⟨fun e => by simp [e] at h0, Or.inr (Or.inr ⟨0, ?_⟩)⟩
  set z : ℂ := Complex.orthonormalBasisOneI.repr.symm w
  have hw : w = Complex.orthonormalBasisOneI.repr z :=
    (Complex.orthonormalBasisOneI.repr.apply_symm_apply w).symm
  have hre : z.re = w 0 := by rw [hw]; simp
  have him : z.im = w 1 := by rw [hw]; simp
  show |z.arg / (2 * π) - ((0 : ℤ) : ℝ)| < r
  have hp := Real.pi_gt_three
  rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
  have hlt : |z.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre ▸ h0))
  have htan : |Real.tan z.arg| < 4 * r := by
    rw [Complex.tan_arg, hre, him, abs_div, abs_of_pos h0, div_lt_iff₀ h0]
    exact h
  have hle : |z.arg| ≤ |Real.tan z.arg| := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hlt
    rcases le_total 0 z.arg with hs | hs
    · rw [abs_of_nonneg hs]
      exact (Real.le_tan hs h2).trans (le_abs_self _)
    · rw [abs_of_nonpos hs, ← abs_neg (Real.tan _), ← Real.tan_neg]
      exact (Real.le_tan (neg_nonneg.2 hs) (by linarith)).trans (le_abs_self _)
  nlinarith

/-- The profile of the displacement. -/
def pushBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The displacement along the axis. -/
def pushShift (d η : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  d * (pushBump (w 0 / η) * pushBump (w 1 / η))

/-- The displaced point. -/
def pushPoint (d η : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  w + pushShift d η w • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- The sizes fit: the displacement is a diffeomorphism near the centre which carries the upper
part of the loop past it. -/
structure IsPushParameter (r d η : ℝ) : Prop where
  width_pos : 0 < r
  width_le : r ≤ 1 / 8
  cap : IsCapParameter r d
  scale_pos : 0 < η
  scale_le : η ≤ 1 / 8
  le_scale : d ≤ η
  slope : ∀ w, 0 < 1 + fderiv ℝ (pushShift d η) w (EuclideanSpace.single 0 1)

theorem contDiff_pushShift (d η : ℝ) : ContDiff ℝ ∞ (pushShift d η) :=
  contDiff_const.mul ((pushBump.contDiff.comp
    ((contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).div_const η)).mul (pushBump.contDiff.comp
      ((contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).div_const η)))

theorem exists_isPushParameter {r η : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 8) (hη : 0 < η)
    (hη' : η ≤ 1 / 8) : ∃ d, IsPushParameter r d η := by
  obtain ⟨B, hB⟩ := (contDiff_pushShift 1 η).continuous_fderiv (by simp)
    |>.bounded_above_of_compact_support (by
      refine HasCompactSupport.fderiv ℝ (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 * η)) fun w hw => ?_)
      rw [mem_closedBall_zero_iff]
      by_contra! h
      refine hw ?_
      have hsq : (3 * η) ^ 2 < w 0 ^ 2 + w 1 ^ 2 :=
        norm_sq_plane w ▸ pow_lt_pow_left₀ h (by positivity) two_ne_zero
      rcases le_or_gt (2 * η) |w 0| with h0 | h0
      · simp [pushShift, pushBump.zero_of_le_dist (show pushBump.rOut ≤ dist (w 0 / η) 0 by
          rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hη, le_div_iff₀ hη]; exact h0)]
      rcases le_or_gt (2 * η) |w 1| with h1 | h1
      · simp [pushShift, pushBump.zero_of_le_dist (show pushBump.rOut ≤ dist (w 1 / η) 0 by
          rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hη, le_div_iff₀ hη]; exact h1)]
      nlinarith [sq_abs (w 0), sq_abs (w 1), pow_lt_pow_left₀ h0 (abs_nonneg _) two_ne_zero,
        pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero])
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set d := min (r / 4 * cosGap r) (min η (1 / (2 * (B + 1))))
  have hc := cosGap_pos hr hr'
  have hd : 0 < d := lt_min (by positivity) (lt_min hη (by positivity))
  refine ⟨d, hr, hr', ⟨hd, min_le_left _ _⟩, hη, hη',
    (min_le_right _ _).trans (min_le_left _ _), fun w => ?_⟩
  have e : pushShift d η = fun w => d * pushShift 1 η w := funext fun w => by simp [pushShift]
  rw [e, fderiv_const_mul ((contDiff_pushShift 1 η).differentiable (by simp) w), FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  have h1 : |fderiv ℝ (pushShift 1 η) w (EuclideanSpace.single 0 1)| ≤ B :=
    ((fderiv ℝ (pushShift 1 η) w).le_opNorm _).trans (by simpa using hB w)
  have h2 : d * B < 1 := by
    calc d * B ≤ 1 / (2 * (B + 1)) * B :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hB0
      _ < 1 := by rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
  nlinarith [abs_le.1 h1]

theorem pushShift_mem (hd : 0 ≤ d) (w : EuclideanSpace ℝ (Fin 2)) :
    pushShift d η w ∈ Icc 0 d :=
  ⟨mul_nonneg hd (mul_nonneg pushBump.nonneg pushBump.nonneg),
    mul_le_of_le_one_right hd (mul_le_one₀ pushBump.le_one pushBump.nonneg pushBump.le_one)⟩

theorem pushShift_eq_zero (hη : 0 < η) {w : EuclideanSpace ℝ (Fin 2)}
    (h : 2 * η ≤ |w 0| ∨ 2 * η ≤ |w 1|) : pushShift d η w = 0 := by
  have e : ∀ u : ℝ, 2 * η ≤ |u| → pushBump (u / η) = 0 := fun u hu => pushBump.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hη, le_div_iff₀ hη]; exact hu)
  rcases h with h | h <;> simp [pushShift, e _ h]

theorem pushPoint_eq_self (hη : 0 < η) {w : EuclideanSpace ℝ (Fin 2)} (h : 3 * η ≤ ‖w‖) :
    pushPoint d η w = w := by
  rw [pushPoint, pushShift_eq_zero hη ?_, zero_smul, add_zero]
  by_contra! h'
  nlinarith [norm_sq_plane w, sq_abs (w 0), sq_abs (w 1), pow_le_pow_left₀ (by positivity) h 2,
    pow_lt_pow_left₀ h'.1 (abs_nonneg _) two_ne_zero,
    pow_lt_pow_left₀ h'.2 (abs_nonneg _) two_ne_zero]

theorem pushPoint_apply (d η : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    pushPoint d η w 0 = w 0 + pushShift d η w ∧ pushPoint d η w 1 = w 1 := by
  simp [pushPoint]

/-- The displacement is the end of an isotopy supported near the centre. -/
theorem IsPushParameter.exists_isotopy (h : IsPushParameter r d η) :
    ∃ T U : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ ∞ (uncurry T) ∧ ContDiff ℝ ∞ (uncurry U) ∧ (∀ τ q, U τ (T τ q) = q) ∧
      (∀ τ q, T τ (U τ q) = q) ∧ (∀ q, T 0 q = q) ∧ (∀ q, T 1 q = pushPoint d η q) ∧
      ∀ τ q, 3 * η ≤ ‖q‖ → T τ q = q := by
  obtain ⟨T, U, hT, hU, hUT, hTU, h0, h1, hc⟩ := exists_isotopy_along
    (contDiff_pushShift d η) (B := d)
    (fun q => by
      obtain ⟨ha, hb⟩ := pushShift_mem (η := η) h.cap.pos.le q
      rwa [abs_of_nonneg ha]) _ h.slope
  refine ⟨T, U, hT, hU, hUT, hTU, h0, h1, fun τ q hq => ?_⟩
  obtain ⟨c, hc⟩ := hc τ
  have e := pushPoint_eq_self (d := d) h.scale_pos hq
  rw [pushPoint, add_eq_left] at e
  rw [hc, e, smul_zero, add_zero]

theorem IsPushParameter.injective (h : IsPushParameter r d η) : Injective (pushPoint d η) := by
  obtain ⟨T, U, -, -, hUT, -, -, h1, -⟩ := h.exists_isotopy
  intro p q e
  rw [← h1, ← h1] at e
  rw [← hUT 1 p, ← hUT 1 q, e]

/-- The largest ordinate on the part of the loop which moves. -/
def topHeight (r : ℝ) : ℝ := 3 * Real.sin (loopAngle r (-(π / 6)))

theorem capLoop_one_neg_pi_div_six (hr : 0 < r) (hr' : r ≤ 1 / 8) :
    capLoop r d (-(π / 6)) 1 = topHeight r := by
  rw [capLoop_eq, capRadius_eq_three hr (by rw [Real.sin_neg, Real.sin_pi_div_six]; linarith)]
  simp [topHeight]

/-- A parameter with sine above minus one half is reduced into the moving interval. -/
theorem exists_mem_Ioo_of_sin {s : ℝ} (h : -(1 / 2) < Real.sin s) :
    ∃ n : ℤ, s - n * (2 * π) ∈ Ioo (-(π / 6)) (7 * π / 6) := by
  have hp := Real.pi_pos
  set n : ℤ := ⌊(s + π / 2) / (2 * π)⌋
  set x := s - n * (2 * π) with hx
  have h1 : -(π / 2) ≤ x := by
    have := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le ((s + π / 2) / (2 * π)))
    linarith
  have h2 : x < 3 * π / 2 := by
    have := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one ((s + π / 2) / (2 * π)))
    linarith
  have hs : Real.sin x = Real.sin s := Real.sin_sub_int_mul_two_pi s n
  refine ⟨n, lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hle => ?_⟩
  · have := Real.sin_le_sin_of_le_of_le_pi_div_two h1 (by linarith) hle
    rw [Real.sin_neg, Real.sin_pi_div_six] at this
    linarith
  · have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π - x) (y := -(π / 6)) (by linarith)
      (by linarith) (by linarith)
    rw [Real.sin_neg, Real.sin_pi_div_six, Real.sin_pi_sub] at this
    linarith

theorem capLoop_sub_int (r d : ℝ) (n : ℤ) (s : ℝ) :
    capLoop r d (s - n * (2 * π)) = capLoop r d s :=
  (capLoop_periodic r d).sub_int_mul_eq n

namespace IsPushParameter

variable (h : IsPushParameter r d η)
include h

theorem abs_capLoop_one_lt {s : ℝ} (hs : -(1 / 2) < Real.sin s) :
    |capLoop r d s 1| < topHeight r := by
  obtain ⟨n, hn⟩ := exists_mem_Ioo_of_sin hs
  have hm := strictAntiOn_capLoop h.width_pos h.width_le h.cap
  have hp := Real.pi_pos
  rw [← capLoop_sub_int r d n s, abs_lt]
  constructor
  · have := hm ⟨hn.1.le, hn.2.le⟩ (right_mem_Icc.2 (by linarith)) hn.2
    have e := (capLoop_pi_sub r d (-(π / 6))).2
    rw [show π - -(π / 6) = 7 * π / 6 by ring, capLoop_one_neg_pi_div_six h.width_pos h.width_le]
      at e
    simp only [e] at this
    exact this
  · have := hm (left_mem_Icc.2 (by linarith)) ⟨hn.1.le, hn.2.le⟩ hn.1
    simpa only [capLoop_one_neg_pi_div_six h.width_pos h.width_le] using this

omit h in
theorem topHeight_le : topHeight r ≤ 3 := by
  rw [topHeight]
  linarith [Real.sin_le_one (loopAngle r (-(π / 6)))]

theorem sq_capLoop_one_lt {s : ℝ} (hs : -(1 / 2) < Real.sin s) :
    0 < 9 - capLoop r d s 1 ^ 2 := by
  have := (h.abs_capLoop_one_lt hs).trans_le topHeight_le
  nlinarith [abs_lt.1 this]

/-- Below the bridges and next to them the loop is on the right half of the circle. -/
theorem capLoop_zero_eq {s : ℝ} (hs : -(1 / 2) < Real.sin s) (hlow : Real.sin s ≤ -(r / 4)) :
    0 < capLoop r d s 0 ∧ capLoop r d s 0 = √(9 - capLoop r d s 1 ^ 2) := by
  wlog hc : 0 ≤ Real.cos s generalizing s
  · have := this (s := π - s) (by rwa [Real.sin_pi_sub]) (by rwa [Real.sin_pi_sub])
      (by rw [Real.cos_pi_sub]; linarith [le_of_not_ge hc])
    obtain ⟨e0, e1⟩ := capLoop_pi_sub r d s
    rwa [e0, e1, neg_sq] at this
  have hc' : 4 / 5 ≤ Real.cos s := by nlinarith [Real.sin_sq_add_cos_sq s, h.width_pos]
  have hθ := loopAngle_lt_pi_div_two h.width_pos h.width_le hc'
  have hθ0 := (loopAngle_mem h.width_le s).1
  have hcos : 0 < Real.cos (loopAngle r s) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, h.width_pos], hθ⟩
  simp only [capLoop_eq, capRadius_eq_three h.width_pos hlow, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨by positivity, ?_⟩
  rw [show 9 - (3 * Real.sin (loopAngle r s)) ^ 2 = (3 * Real.cos (loopAngle r s)) ^ 2 by
    nlinarith [Real.sin_sq_add_cos_sq (loopAngle r s)], Real.sqrt_sq (by positivity)]

/-- Within the bridges the loop is in the cone. -/
theorem capLoop_cone {s : ℝ} (hs : |Real.sin s| < r / 4) :
    0 < capLoop r d s 0 ∧ |capLoop r d s 1| < 4 * r * capLoop r d s 0 := by
  wlog hc : 0 ≤ Real.cos s generalizing s
  · have := this (s := π - s) (by rwa [Real.sin_pi_sub])
      (by rw [Real.cos_pi_sub]; linarith [le_of_not_ge hc])
    obtain ⟨e0, e1⟩ := capLoop_pi_sub r d s
    rwa [e0, e1, abs_neg] at this
  have hρ := (capRadius_mem h.width_pos h.width_le h.cap s).1
  have hθ := loopAngle_lt_of_abs_sin_lt h.width_pos h.width_le hs hc
  have hθ0 := (loopAngle_mem h.width_le s).1
  have hp : π < 3.15 := Real.pi_lt_d2
  have hθpos : 0 ≤ loopAngle r s := le_trans (by have := h.width_pos; positivity) hθ0
  have hθ2 : loopAngle r s ≤ 2 / 5 := by nlinarith [h.width_le, Real.pi_pos]
  have hcos : 9 / 10 ≤ Real.cos (loopAngle r s) := by
    have := Real.one_sub_sq_div_two_le_cos (x := loopAngle r s)
    nlinarith [mul_le_mul hθ2 hθ2 hθpos (by norm_num : (0 : ℝ) ≤ 2 / 5)]
  have hsin : |Real.sin (loopAngle r s)| < 4 * r * Real.cos (loopAngle r s) := by
    have h1 : |Real.sin (loopAngle r s)| ≤ loopAngle r s :=
      Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hθpos)
    nlinarith [h.width_pos]
  simp only [capLoop_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨mul_pos hρ (by linarith), ?_⟩
  rw [abs_mul, abs_of_pos hρ, show 4 * r * (capRadius r d s * Real.cos (loopAngle r s)) =
    capRadius r d s * (4 * r * Real.cos (loopAngle r s)) by ring]
  exact mul_lt_mul_of_pos_left hsin hρ

theorem norm_capLoop_le {s : ℝ} (hs : r / 4 ≤ Real.sin s) : ‖capLoop r d s‖ ≤ r / 4 := by
  rw [norm_capLoop h.width_pos h.width_le h.cap, capRadius, loopStep_eq_one h.width_pos hs]
  simpa using parabola_le h.width_pos h.width_le h.cap s

/-- The displaced abscissa stays inside the circle, strictly to the right of its left half. -/
theorem pushed_mem {s : ℝ} (hs : -(1 / 2) < Real.sin s) :
    pushPoint d η (capLoop r d s) 0 ∈
      Ioc (-√(9 - capLoop r d s 1 ^ 2)) (√(9 - capLoop r d s 1 ^ 2)) := by
  obtain ⟨hs0, hs1⟩ := pushShift_mem (η := η) h.cap.pos.le (capLoop r d s)
  have hsq := h.sq_capLoop_one_lt hs
  have hroot := Real.sq_sqrt hsq.le
  have hpos := Real.sqrt_pos.2 hsq
  have hn : capLoop r d s 0 ^ 2 + capLoop r d s 1 ^ 2 ≤ 9 := by
    rw [← norm_sq_plane, norm_capLoop h.width_pos h.width_le h.cap]
    obtain ⟨ha, hb⟩ := capRadius_mem h.width_pos h.width_le h.cap s
    nlinarith
  rw [(pushPoint_apply d η _).1]
  constructor
  · rcases lt_or_ge (Real.sin s) (r / 4) with hlt | hge
    · rcases le_or_gt (Real.sin s) (-(r / 4)) with hL | hL
      · linarith [(h.capLoop_zero_eq hs hL).1]
      · linarith [(h.capLoop_cone (abs_lt.2 ⟨hL, hlt⟩)).1]
    · have h1 := h.norm_capLoop_le hge
      have h2 := norm_sq_plane (capLoop r d s)
      have h3 : 2 < √(9 - capLoop r d s 1 ^ 2) := by
        refine (Real.lt_sqrt (by norm_num)).2 ?_
        nlinarith [h.width_le, h.width_pos, pow_le_pow_left₀ (norm_nonneg _) h1 2,
          sq_nonneg (capLoop r d s 0)]
      nlinarith [abs_le.1 ((PiLp.norm_apply_le (capLoop r d s) 0).trans h1), h.width_le]
  · by_cases hz : 2 * η ≤ |capLoop r d s 0| ∨ 2 * η ≤ |capLoop r d s 1|
    · rw [pushShift_eq_zero h.scale_pos hz, add_zero]
      exact Real.le_sqrt_of_sq_le (by linarith)
    · push Not at hz
      have := h.scale_le
      have := h.le_scale
      refine le_trans (b := (1 : ℝ)) (by linarith [abs_lt.1 hz.1]) (Real.le_sqrt_of_sq_le ?_)
      nlinarith [abs_lt.1 hz.2]

/-- On the axis the displaced loop is right of the centre. -/
theorem pushed_pos_of_eq_zero {s : ℝ} (hs : -(1 / 2) < Real.sin s)
    (hv : capLoop r d s 1 = 0) : 0 < pushPoint d η (capLoop r d s) 0 := by
  obtain ⟨n, hn⟩ := exists_mem_Ioo_of_sin hs
  have hp := Real.pi_pos
  have hinj := (strictAntiOn_capLoop h.width_pos h.width_le h.cap).injOn ⟨hn.1.le, hn.2.le⟩
    (show π / 2 ∈ Icc (-(π / 6)) (7 * π / 6) from ⟨by linarith, by linarith⟩) (by
      simp [capLoop_sub_int, hv, capLoop_pi_div_two h.width_pos h.width_le])
  have e : capLoop r d s = !₂[-(d / 2), 0] := by
    rw [← capLoop_sub_int r d n s, hinj, capLoop_pi_div_two h.width_pos h.width_le]
  have hd := h.cap.pos
  have hle := h.le_scale
  have hone : pushShift d η !₂[-(d / 2), 0] = d := by
    have e0 : pushBump ((-(d / 2)) / η) = 1 := pushBump.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_neg,
        abs_of_pos (half_pos hd), abs_of_pos h.scale_pos, div_le_iff₀ h.scale_pos]
      show d / 2 ≤ 1 * η
      linarith)
    have e1 : pushBump (0 / η) = 1 := pushBump.one_of_mem_closedBall
      (by rw [zero_div]; exact Metric.mem_closedBall_self (by norm_num [pushBump]))
    simp only [pushShift, Matrix.cons_val_zero, Matrix.cons_val_one, e0, e1]
    ring
  rw [(pushPoint_apply d η _).1, e, hone]
  simp only [Matrix.cons_val_zero]
  linarith

end IsPushParameter

/-- The deformation of the pushed loop to the circle along lines parallel to the axis. -/
def capFamily (r d η τ s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if -(1 / 2) < Real.sin s then
    !₂[(1 - τ) * pushPoint d η (capLoop r d s) 0 + τ * √(9 - capLoop r d s 1 ^ 2),
      capLoop r d s 1]
  else capLoop r d s

theorem capFamily_periodic (r d η τ : ℝ) : Periodic (capFamily r d η τ) (2 * π) := fun s => by
  simp only [capFamily, Real.sin_add_two_pi, capLoop_periodic r d s]

theorem capFamily_of_sin_le {τ s : ℝ} (hs : Real.sin s ≤ -(1 / 2)) :
    capFamily r d η τ s = capLoop r d s :=
  if_neg hs.not_gt

theorem capFamily_of_lt {τ s : ℝ} (hs : -(1 / 2) < Real.sin s) :
    capFamily r d η τ s 0 =
      (1 - τ) * pushPoint d η (capLoop r d s) 0 + τ * √(9 - capLoop r d s 1 ^ 2) ∧
    capFamily r d η τ s 1 = capLoop r d s 1 := by
  rw [capFamily, if_pos hs]
  simp

namespace IsPushParameter

variable (h : IsPushParameter r d η)
include h

theorem capFamily_zero (s : ℝ) : capFamily r d η 0 s = pushPoint d η (capLoop r d s) := by
  rcases le_or_gt (Real.sin s) (-(1 / 2)) with hs | hs
  · rw [capFamily_of_sin_le hs, pushPoint_eq_self h.scale_pos]
    rw [norm_capLoop h.width_pos h.width_le h.cap,
      capRadius_eq_three h.width_pos (by linarith [h.width_le])]
    linarith [h.scale_le]
  · obtain ⟨h0, h1⟩ := capFamily_of_lt (r := r) (d := d) (η := η) (τ := 0) hs
    ext l; fin_cases l
    · simpa using h0
    · simpa [(pushPoint_apply d η _).2] using h1

theorem capFamily_eq_capLoop {s : ℝ} (hs : Real.sin s < -(r / 4)) (τ : ℝ) :
    capFamily r d η τ s = capLoop r d s := by
  rcases le_or_gt (Real.sin s) (-(1 / 2)) with hJ | hJ
  · exact capFamily_of_sin_le hJ
  obtain ⟨h0, h1⟩ := capFamily_of_lt (r := r) (d := d) (η := η) (τ := τ) hJ
  have hnorm : ‖capLoop r d s‖ = 3 := by
    rw [norm_capLoop h.width_pos h.width_le h.cap, capRadius_eq_three h.width_pos hs.le]
  rw [pushPoint_eq_self h.scale_pos (by linarith [h.scale_le]),
    ← (h.capLoop_zero_eq hJ hs.le).2] at h0
  ext l; fin_cases l
  · simp only [h0, Fin.zero_eta, Fin.isValue]; ring
  · exact h1

theorem contDiff_capFamily {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => capFamily r d η (σ p.1) p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have hL : ContDiff ℝ ∞ fun q : ℝ × ℝ => capLoop r d q.2 :=
    (contDiff_capLoop h.width_pos h.width_le d).comp contDiff_snd
  rcases lt_or_ge (-(1 / 2)) (Real.sin p.2) with hs | hs
  · have hopen : {q : ℝ × ℝ | -(1 / 2) < Real.sin q.2} ∈ 𝓝 p :=
      (isOpen_lt continuous_const (Real.continuous_sin.comp continuous_snd)).mem_nhds hs
    have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ => capLoop r d q.2 0 :=
      (contDiff_piLp_apply (p := 2)).comp hL
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => capLoop r d q.2 1 :=
      (contDiff_piLp_apply (p := 2)).comp hL
    refine ContDiffAt.congr_of_eventuallyEq ?_
      (eventually_of_mem hopen fun q hq => if_pos hq)
    refine (contDiffAt_piLp 2).2 fun l => ?_
    fin_cases l
    · simp only [(pushPoint_apply d η _).1]
      exact ((contDiffAt_const.sub (hσ.comp contDiff_fst).contDiffAt).mul (h0.contDiffAt.add
        ((contDiff_pushShift d η).comp hL).contDiffAt)).add
        ((hσ.comp contDiff_fst).contDiffAt.mul
          ((contDiffAt_const.sub (h1.contDiffAt.pow 2)).sqrt (h.sq_capLoop_one_lt hs).ne'))
    · exact h1.contDiffAt
  · have hopen : {q : ℝ × ℝ | Real.sin q.2 < -(r / 4)} ∈ 𝓝 p :=
      (isOpen_lt (Real.continuous_sin.comp continuous_snd) continuous_const).mem_nhds
        (show Real.sin p.2 < -(r / 4) by linarith [h.width_le])
    exact hL.contDiffAt.congr_of_eventuallyEq
      (eventually_of_mem hopen fun q hq => h.capFamily_eq_capLoop hq _)

variable {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
include hτ

theorem capFamily_mem {s : ℝ} (hs : -(1 / 2) < Real.sin s) :
    capFamily r d η τ s 0 ∈ Ioc (-√(9 - capLoop r d s 1 ^ 2)) (√(9 - capLoop r d s 1 ^ 2)) ∧
      pushPoint d η (capLoop r d s) 0 ≤ capFamily r d η τ s 0 := by
  obtain ⟨ha, hb⟩ := h.pushed_mem hs
  have hle : pushPoint d η (capLoop r d s) 0 ≤ capFamily r d η τ s 0 := by
    rw [(capFamily_of_lt hs).1]
    nlinarith [hτ.1]
  refine ⟨⟨ha.trans_le hle, ?_⟩, hle⟩
  rw [(capFamily_of_lt hs).1]
  nlinarith [hτ.2]

theorem capFamily_mem_capDomain (s : ℝ) : capFamily r d η τ s ∈ capDomain r := by
  rcases le_or_gt (Real.sin s) (-(r / 4)) with hlow | hlow
  · have hn : ‖capLoop r d s‖ = 3 := by
      rw [norm_capLoop h.width_pos h.width_le h.cap, capRadius_eq_three h.width_pos hlow]
    have : ‖capFamily r d η τ s‖ = 3 := by
      rcases hlow.lt_or_eq with hlt | heq
      · rw [h.capFamily_eq_capLoop hlt, hn]
      · have hJ : -(1 / 2) < Real.sin s := by linarith [h.width_le]
        obtain ⟨h0, h1⟩ := capFamily_of_lt (r := r) (d := d) (η := η) (τ := τ) hJ
        rw [pushPoint_eq_self h.scale_pos (by linarith [h.scale_le]),
          ← (h.capLoop_zero_eq hJ hlow).2] at h0
        rw [show capFamily r d η τ s = capLoop r d s from ?_, hn]
        ext l; fin_cases l
        · simp only [h0, Fin.zero_eta, Fin.isValue]; ring
        · exact h1
    exact mem_capDomain_of_two_lt (by linarith)
  have hJ : -(1 / 2) < Real.sin s := by linarith [h.width_le]
  obtain ⟨⟨-, -⟩, hge⟩ := h.capFamily_mem hτ hJ
  have h1 := (capFamily_of_lt (r := r) (d := d) (η := η) (τ := τ) hJ).2
  have hu : capLoop r d s 0 ≤ capFamily r d η τ s 0 :=
    le_trans (by rw [(pushPoint_apply d η _).1]
                 linarith [(pushShift_mem (η := η) h.cap.pos.le (capLoop r d s)).1]) hge
  rcases lt_or_ge (Real.sin s) (r / 4) with hb | hb
  · obtain ⟨hp, hc⟩ := h.capLoop_cone (abs_lt.2 ⟨hlow, hb⟩)
    refine mem_capDomain_of_cone h.width_pos (hp.trans_le hu) ?_
    rw [h1]
    nlinarith [h.width_pos]
  have hn := h.norm_capLoop_le hb
  have hv : |capLoop r d s 1| ≤ r / 4 := (PiLp.norm_apply_le (capLoop r d s) 1).trans hn
  have hu' : -(r / 4) ≤ capFamily r d η τ s 0 :=
    le_trans (abs_le.1 ((PiLp.norm_apply_le (capLoop r d s) 0).trans hn)).1 hu
  rcases lt_or_ge ‖capFamily r d η τ s‖ 1 with h2 | h2
  · refine mem_capDomain_of_lt_one (fun e => ?_) h2
    have hv0 : capLoop r d s 1 = 0 := by rw [← h1, e]; simp
    have := (h.pushed_pos_of_eq_zero hJ hv0).trans_le hge
    simp [e] at this
  · have hsq := norm_sq_plane (capFamily r d η τ s)
    rw [h1] at hsq
    have h3 : 9 / 10 ≤ capFamily r d η τ s 0 := by
      by_contra! hlt
      nlinarith [h.width_le, h.width_pos, sq_abs (capLoop r d s 1),
        pow_le_pow_left₀ (abs_nonneg _) hv 2, pow_le_pow_left₀ zero_le_one h2 2,
        mul_self_le_mul_self h.width_pos.le h.width_le]
    refine mem_capDomain_of_cone h.width_pos (by linarith) ?_
    rw [h1]
    nlinarith [h.width_pos]

/-- Each member of the deformation is simple. -/
theorem capFamily_injective_mod {s t : ℝ} (e : capFamily r d η τ s = capFamily r d η τ t) :
    ∃ n : ℤ, t = s + n * (2 * π) := by
  have mixed : ∀ {a b : ℝ}, -(1 / 2) < Real.sin a → Real.sin b ≤ -(1 / 2) →
      capFamily r d η τ a ≠ capFamily r d η τ b := by
    intro a b ha hb hab
    rw [capFamily_of_sin_le hb] at hab
    obtain ⟨⟨hl, hu⟩, -⟩ := h.capFamily_mem hτ ha
    have hv : capLoop r d b 1 = capLoop r d a 1 := by
      rw [← (capFamily_of_lt (r := r) (d := d) (η := η) (τ := τ) ha).2, hab]
    rw [hab] at hl hu
    have hlow : Real.sin b ≤ -(r / 4) := by linarith [h.width_le]
    have hn := norm_sq_plane (capLoop r d b)
    rw [norm_capLoop h.width_pos h.width_le h.cap, capRadius_eq_three h.width_pos hlow, hv] at hn
    have hroot := Real.sq_sqrt (h.sq_capLoop_one_lt ha).le
    have hpos : 0 < capLoop r d b 0 := by
      by_contra! hneg
      nlinarith
    -- the angle of the circle part is not within the top piece
    have hlt := h.abs_capLoop_one_lt ha
    rw [← hv] at hlt
    simp only [capLoop_eq, capRadius_eq_three h.width_pos hlow, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hpos hlt
    have hc : |Real.cos b| ≤ Real.cos (π / 6) := by
      rw [Real.cos_pi_div_six]
      refine Real.abs_le_sqrt (x := Real.cos b) (y := 3 / 4) ?_ |>.trans_eq ?_
      · nlinarith [Real.sin_sq_add_cos_sq b]
      · rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show √(4 : ℝ) = 2 by
          rw [Real.sqrt_eq_iff_mul_self_eq_of_pos] <;> norm_num]
    have hA := (amplitude_le h.width_pos h.width_le).1
    have hp := Real.pi_pos
    obtain ⟨hθ0, -⟩ := loopAngle_mem h.width_le (-(π / 6))
    set a₀ := loopAngle r (-(π / 6)) with ha₀
    have e₀ : a₀ = π - 2 * π * amplitude r * Real.cos (π / 6) := by
      rw [ha₀, loopAngle_eq, Real.cos_neg]
    have hrange : loopAngle r b ∈ Icc a₀ (2 * π - a₀) := by
      rw [e₀, loopAngle_eq]
      have hA0 : 0 ≤ 2 * π * amplitude r := by positivity
      obtain ⟨hc1, hc2⟩ := abs_le.1 hc
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hc1 hA0,
        mul_le_mul_of_nonneg_left hc2 hA0]
    have ha0 : 0 ≤ a₀ := le_trans (by have := h.width_pos; positivity) hθ0
    have hcos : 0 < Real.cos (loopAngle r b) := by
      by_contra! hneg
      nlinarith
    rw [abs_mul, abs_of_pos (three_pos : (0 : ℝ) < 3), topHeight] at hlt
    rcases le_or_gt (loopAngle r b) π with hπ | hπ
    · have hb2 : loopAngle r b < π / 2 := lt_of_not_ge fun h' =>
        hcos.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le h' (by linarith))
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hb2.le hrange.1
      linarith [le_abs_self (Real.sin (loopAngle r b))]
    · have hb2 : 2 * π - loopAngle r b < π / 2 := lt_of_not_ge fun h' => by
        rw [← Real.cos_two_pi_sub] at hcos
        exact hcos.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le h' (by linarith))
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := a₀) (y := 2 * π - loopAngle r b)
        (by linarith) hb2.le (by linarith [hrange.2])
      rw [Real.sin_two_pi_sub] at this
      linarith [neg_le_abs (Real.sin (loopAngle r b))]
  rcases lt_or_ge (-(1 / 2)) (Real.sin s) with hs | hs <;>
    rcases lt_or_ge (-(1 / 2)) (Real.sin t) with ht | ht
  · obtain ⟨n, hn⟩ := exists_mem_Ioo_of_sin hs
    obtain ⟨m, hm⟩ := exists_mem_Ioo_of_sin ht
    refine ⟨m - n, ?_⟩
    have := (strictAntiOn_capLoop h.width_pos h.width_le h.cap).injOn ⟨hn.1.le, hn.2.le⟩
      ⟨hm.1.le, hm.2.le⟩ (by
        simp only [capLoop_sub_int, ← (capFamily_of_lt (r := r) (d := d) (η := η) (τ := τ) hs).2,
          ← (capFamily_of_lt (r := r) (d := d) (η := η) (τ := τ) ht).2, e])
    push_cast
    linarith
  · exact absurd e (mixed hs ht)
  · exact absurd e.symm (mixed ht hs)
  · rw [capFamily_of_sin_le hs, capFamily_of_sin_le ht] at e
    obtain ⟨-, n, hn⟩ := turnPolar_eq (capRadius_mem h.width_pos h.width_le h.cap s).1
      (capRadius_mem h.width_pos h.width_le h.cap t).1 e
    have hS : ∀ {x}, Real.sin x ≤ -(1 / 2) → loopY r x = 0 := fun {x} hx => by
      rw [loopY_eq, loopStep_eq_zero h.width_pos (by linarith [h.width_le]), mul_zero]
    obtain ⟨-, l, hl⟩ := loop_injective_mod h.width_pos h.width_le hn
      ((hS ht).trans (hS hs).symm)
    exact ⟨l, hl⟩

omit hτ in
/-- Each member of the deformation is regular. -/
theorem deriv_capFamily_ne_zero (s : ℝ) : deriv (capFamily r d η τ) s ≠ 0 := by
  have hdiff : DifferentiableAt ℝ (capFamily r d η τ) s :=
    (((h.contDiff_capFamily (σ := fun _ => τ) contDiff_const).comp
      (contDiff_prodMk_right (0 : ℝ))).differentiable (by simp)) s
  intro h0
  have hl : ∀ l : Fin 2, HasDerivAt (fun x => capFamily r d η τ x l) 0 s := fun l =>
    ((PiLp.hasFDerivAt_apply 2 (capFamily r d η τ s) l).comp_hasDerivAt s
      hdiff.hasDerivAt).congr_deriv (by simp [h0])
  rcases lt_or_ge (-(1 / 2)) (Real.sin s) with hs | hs
  · obtain ⟨n, hn⟩ := exists_mem_Ioo_of_sin hs
    have hev : (fun x => capFamily r d η τ x 1) =ᶠ[𝓝 s] fun x => capLoop r d x 1 :=
      eventually_of_mem ((isOpen_lt continuous_const Real.continuous_sin).mem_nhds hs)
        fun x hx => (capFamily_of_lt hx).2
    have h1 := ((hl 1).congr_of_eventuallyEq hev.symm).deriv
    have hneg := deriv_capLoop_one_neg h.width_pos h.width_le h.cap hn.1.le hn.2.le
    have hper : (fun x => capLoop r d x 1) = fun x => capLoop r d (x - n * (2 * π)) 1 :=
      funext fun x => by rw [capLoop_sub_int]
    rw [hper, deriv_comp_sub_const (f := fun x => capLoop r d x 1)] at h1
    exact hneg.ne h1
  · have hlow : Real.sin s < -(r / 4) := by linarith [h.width_le]
    have hev : ∀ᶠ x in 𝓝 s, capFamily r d η τ x =
        !₂[3 * Real.cos (loopAngle r x), 3 * Real.sin (loopAngle r x)] :=
      eventually_of_mem ((isOpen_lt Real.continuous_sin continuous_const).mem_nhds hlow)
        fun x hx => by
          rw [h.capFamily_eq_capLoop hx, capLoop_eq, capRadius_eq_three h.width_pos hx.le]
    have hθ := hasDerivAt_loopAngle r s
    have e0 := ((hθ.cos.const_mul 3).congr_of_eventuallyEq (hev.mono fun x hx => by
      show capFamily r d η τ x 0 = _
      rw [hx]; simp)).unique (hl 0)
    have e1 := ((hθ.sin.const_mul 3).congr_of_eventuallyEq (hev.mono fun x hx => by
      show capFamily r d η τ x 1 = _
      rw [hx]; simp)).unique (hl 1)
    have hne : 2 * π * amplitude r * Real.sin s ≠ 0 := by
      have := amplitude_pos h.width_le
      have hs0 : Real.sin s ≠ 0 := by intro h'; linarith
      positivity
    have := Real.sin_sq_add_cos_sq (loopAngle r s)
    refine hne ?_
    linear_combination (-(Real.sin (loopAngle r s)) / 3) * e0 +
      (Real.cos (loopAngle r s) / 3) * e1 - (2 * π * amplitude r * Real.sin s) * this

omit hτ in
/-- The deformation ends at the circle of radius three. -/
theorem range_capFamily_one : range (capFamily r d η 1) = Metric.sphere 0 3 := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨s, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    rcases lt_or_ge (-(1 / 2)) (Real.sin s) with hs | hs
    · obtain ⟨h0, h1⟩ := capFamily_of_lt (r := r) (d := d) (η := η) (τ := 1) hs
      rw [sub_self, zero_mul, zero_add, one_mul] at h0
      refine (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
      rw [norm_sq_plane, h0, h1, Real.sq_sqrt (h.sq_capLoop_one_lt hs).le]
      ring
    · rw [capFamily_of_sin_le hs, norm_capLoop h.width_pos h.width_le h.cap,
        capRadius_eq_three h.width_pos (by linarith [h.width_le])]
  rw [mem_sphere_zero_iff_norm] at hw
  have hp := Real.pi_pos
  have hsq := norm_sq_plane w
  rw [hw] at hsq
  set T := topHeight r with hT
  have htop := capLoop_one_neg_pi_div_six (d := d) h.width_pos h.width_le
  by_cases hcase : 0 < w 0 ∧ |w 1| < T
  · obtain ⟨hw0, hw1⟩ := hcase
    have hend : capLoop r d (7 * π / 6) 1 = -T := by
      rw [show 7 * π / 6 = π - -(π / 6) by ring, (capLoop_pi_sub r d _).2, htop]
    obtain ⟨s, hs, e⟩ := intermediate_value_Ioo' (show -(π / 6) ≤ 7 * π / 6 by linarith)
      ((contDiff_piLp_apply (p := 2)).comp (contDiff_capLoop h.width_pos h.width_le d) :
        ContDiff ℝ ∞ fun s => capLoop r d s 1).continuous.continuousOn
      (show w 1 ∈ Ioo (capLoop r d (7 * π / 6) 1) (capLoop r d (-(π / 6)) 1) by
        rw [hend, htop]; exact abs_lt.1 hw1)
    have hJ : -(1 / 2) < Real.sin s := by
      rcases le_or_gt s (π / 2) with h' | h'
      · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h' hs.1
        rwa [Real.sin_neg, Real.sin_pi_div_six] at this
      · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := -(π / 6)) (y := π - s)
          (by linarith) (by linarith) (by linarith [hs.2])
        rwa [Real.sin_neg, Real.sin_pi_div_six, Real.sin_pi_sub] at this
    refine ⟨s, ?_⟩
    obtain ⟨h0, h1⟩ := capFamily_of_lt (r := r) (d := d) (η := η) (τ := 1) hJ
    simp only [comp_apply] at e
    rw [sub_self, zero_mul, zero_add, one_mul, e] at h0
    ext l; fin_cases l
    · show capFamily r d η 1 s 0 = w 0
      rw [h0, show 9 - w 1 ^ 2 = w 0 ^ 2 by linarith, Real.sqrt_sq hw0.le]
    · exact h1.trans e
  · set z : ℂ := Complex.orthonormalBasisOneI.repr.symm w
    set φ := z.arg / (2 * π)
    have e3 : turnPolar (φ, 3) = w := by
      conv_rhs => rw [← turnPolar_arg w, hw]
    set θ := 2 * π * Int.fract φ with hθdef
    have e4 : w = !₂[3 * Real.cos θ, 3 * Real.sin θ] := by
      rw [← e3, turnPolar_eq_cos_sin, hθdef, Int.fract, mul_sub,
        show 2 * π * (⌊φ⌋ : ℝ) = ⌊φ⌋ * (2 * π) by ring, Real.cos_sub_int_mul_two_pi,
        Real.sin_sub_int_mul_two_pi]
    obtain ⟨hθ1, hθ2⟩ : 0 ≤ θ ∧ θ < 2 * π :=
      ⟨by have := Int.fract_nonneg φ; positivity,
        mul_lt_of_lt_one_right Real.two_pi_pos (Int.fract_lt_one φ)⟩
    set a₀ := loopAngle r (-(π / 6)) with ha₀
    have hlt : a₀ < π / 2 := by
      refine loopAngle_lt_pi_div_two h.width_pos h.width_le ?_
      rw [Real.cos_neg, Real.cos_pi_div_six, div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith [Real.sqrt_nonneg (3 : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    have hrange : θ ∈ Icc a₀ (2 * π - a₀) := by
      constructor <;> by_contra! hc <;> refine hcase ?_
      · have hc0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        have hs0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ1 (by linarith)
        have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hlt.le hc
        simp only [e4, Matrix.cons_val_zero, Matrix.cons_val_one, hT, topHeight, ← ha₀]
        rw [abs_mul, abs_of_pos (three_pos : (0 : ℝ) < 3), abs_of_nonneg hs0]
        exact ⟨by positivity, by linarith⟩
      · have hc0 : 0 < Real.cos θ := by
          rw [← Real.cos_two_pi_sub]
          exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        have hs0 : 0 ≤ Real.sin (2 * π - θ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := 2 * π - θ) (by linarith) hlt.le
          (by linarith)
        rw [Real.sin_two_pi_sub] at hs0 this
        simp only [e4, Matrix.cons_val_zero, Matrix.cons_val_one, hT, topHeight, ← ha₀]
        rw [abs_mul, abs_of_pos (three_pos : (0 : ℝ) < 3), abs_of_nonpos (by linarith)]
        exact ⟨by positivity, by linarith⟩
    have hend : loopAngle r (7 * π / 6) = 2 * π - a₀ := by
      rw [show 7 * π / 6 = π - -(π / 6) by ring, loopAngle_pi_sub]
    have hend' : loopAngle r (11 * π / 6) = a₀ := by
      rw [ha₀, loopAngle_eq, loopAngle_eq, show 11 * π / 6 = -(π / 6) + 2 * π by ring,
        Real.cos_add_two_pi]
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc' (show 7 * π / 6 ≤ 11 * π / 6 by linarith)
      (contDiff_loopAngle r).continuous.continuousOn
      (show θ ∈ Icc (loopAngle r (11 * π / 6)) (loopAngle r (7 * π / 6)) by
        rw [hend, hend']; exact hrange)
    have hsin : Real.sin s ≤ -(1 / 2) := by
      have hc : |s - 3 * π / 2| ≤ π / 3 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (s - 3 * π / 2)) (by linarith) hc
      rw [Real.cos_abs, Real.cos_pi_div_three] at h1
      rw [show s = s - 3 * π / 2 + π / 2 + π by ring, Real.sin_add_pi, Real.sin_add_pi_div_two]
      linarith
    refine ⟨s, ?_⟩
    rw [capFamily_of_sin_le hsin, capLoop_eq,
      capRadius_eq_three h.width_pos (by linarith [h.width_le]), e, ← e4]

end IsPushParameter

end Canon.Floer.Heegaard.Slide

end
