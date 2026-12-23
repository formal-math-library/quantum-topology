/-
A linear shear of `ℝ³` on a ball is the end of a compactly supported isotopy.
-/
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.Skein.Fibred.CompactIsotopy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Localised shears

For a linear form `ℓ` on `ℝ³` and a vector `u` with `ℓ u = 0`, the shear `x ↦ x + ℓ x • u` is
cut off outside a large ball in such a way that the cut-off maps form a compactly supported
isotopy.  The cut-off is anisotropic: the factor which depends on `ℓ x` is constant along the
lines of direction `u`, and the radial factor varies slowly, so that on every such line the
family moves the points by a function with derivative at most `1 / 2`.

* `Skein.Fibred.shearCoeff`: the coefficient of `u` in the localised shear.
* `Skein.Fibred.isCompactIsotopy_shear`: the localised shears form a compactly supported
  isotopy.
* `Skein.Fibred.exists_isCompactIsotopy_shear`: a shear on a ball is the end of a compactly
  supported isotopy.
-/

open scoped ContDiff Topology RealInnerProductSpace

open Set

noncomputable section

namespace Skein.Fibred

open BallStandard

/-- The profile of the shear along the values of the linear form: the identity on `[-T, T]`,
cut off outside `[-2 T, 2 T]`. -/
def shearProfile (T a : ℝ) : ℝ :=
  a * (Real.smoothTransition (2 - a / T) * Real.smoothTransition (2 + a / T))

/-- The profile of the shear is smooth. -/
theorem contDiff_shearProfile (T : ℝ) : ContDiff ℝ ∞ (shearProfile T) := by
  unfold shearProfile
  exact contDiff_id.mul
    ((Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const T))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_id.div_const T))))

/-- The profile of the shear is the identity on `[-T, T]`. -/
theorem shearProfile_of_abs_le {T a : ℝ} (hT : 0 < T) (ha : |a| ≤ T) :
    shearProfile T a = a := by
  have h1 : a / T ≤ 1 := (div_le_one hT).2 ((le_abs_self a).trans ha)
  have h2 : -1 ≤ a / T := by
    rw [le_div_iff₀ hT]
    linarith [neg_abs_le a]
  rw [shearProfile, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one, mul_one]

/-- The profile of the shear is bounded by `2 T`. -/
theorem abs_shearProfile_le {T : ℝ} (hT : 0 < T) (a : ℝ) : |shearProfile T a| ≤ 2 * T := by
  unfold shearProfile
  by_cases h : |a| ≤ 2 * T
  · rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc |a| * (Real.smoothTransition (2 - a / T) * Real.smoothTransition (2 + a / T))
        ≤ |a| * (1 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
              (Real.smoothTransition.nonneg _) zero_le_one) (abs_nonneg a)
      _ ≤ 2 * T := by rw [mul_one, mul_one]; exact h
  · rw [not_le, lt_abs] at h
    rcases h with h | h
    · have h1 : 2 - a / T ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hT]
        exact h.le
      rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul, mul_zero, abs_zero]
      positivity
    · have h1 : 2 + a / T ≤ 0 := by
        have : a / T ≤ -2 := by
          rw [div_le_iff₀ hT]
          linarith
        linarith
      rw [Real.smoothTransition.zero_of_nonpos h1, mul_zero, mul_zero, abs_zero]
      positivity

/-- The coefficient of the localised shear at the time `s`: the value of the linear form, cut
off by the profile and by a radial factor which is `1` on the ball of radius `L` and `0` outside
the ball of radius `2 L`, multiplied by the smooth transition of the time. -/
def shearCoeff (ℓ : E3 →L[ℝ] ℝ) (T L s : ℝ) (x : E3) : ℝ :=
  Real.smoothTransition s * shearProfile T (ℓ x) *
    Real.smoothTransition (2 - ‖x‖ ^ 2 / L ^ 2)

/-- The coefficient of the localised shear is smooth in the time and the point. -/
theorem contDiff_shearCoeff (ℓ : E3 →L[ℝ] ℝ) (T L : ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × E3 => shearCoeff ℓ T L z.1 z.2 := by
  unfold shearCoeff
  exact ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    ((contDiff_shearProfile T).comp (ℓ.contDiff.comp contDiff_snd))).mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (((contDiff_norm_sq ℝ).comp contDiff_snd).div_const _)))

/-- The coefficient of the localised shear vanishes outside the ball of radius `2 L`. -/
theorem shearCoeff_of_lt_norm (ℓ : E3 →L[ℝ] ℝ) (T : ℝ) {L : ℝ} (hL : 0 < L) (s : ℝ) {x : E3}
    (hx : 2 * L < ‖x‖) : shearCoeff ℓ T L s x = 0 := by
  have h : 2 - ‖x‖ ^ 2 / L ^ 2 ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ (by positivity)]
    nlinarith
  rw [shearCoeff, Real.smoothTransition.zero_of_nonpos h, mul_zero]

/-- At the time `1` the coefficient of the localised shear is the value of the linear form, at
the points of the ball of radius `L` where this value is at most `T`. -/
theorem shearCoeff_one {ℓ : E3 →L[ℝ] ℝ} {T L : ℝ} (hT : 0 < T) (hL : 0 < L) {x : E3}
    (h1 : |ℓ x| ≤ T) (h2 : ‖x‖ ≤ L) : shearCoeff ℓ T L 1 x = ℓ x := by
  have h : 1 ≤ 2 - ‖x‖ ^ 2 / L ^ 2 := by
    have : ‖x‖ ^ 2 / L ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg x) h2 2
    linarith
  rw [shearCoeff, Real.smoothTransition.one, one_mul, shearProfile_of_abs_le hT h1,
    Real.smoothTransition.one_of_one_le h, mul_one]

/-- Along a line of direction `u`, with `ℓ u = 0`, the coefficient of the localised shear has a
derivative of absolute value at most `1 / 2`, when `L` is large. -/
theorem exists_hasDerivAt_shearCoeff_line {ℓ : E3 →L[ℝ] ℝ} {u : E3} (hu : ℓ u = 0) {T L : ℝ}
    (hT : 0 < T) (hL : 0 < L) (hLT : 240 * T * ‖u‖ ≤ L) (s : ℝ) (x : E3) (t : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun τ : ℝ => shearCoeff ℓ T L s (x + τ • u)) d t ∧ |d| ≤ 1 / 2 := by
  have hline : HasDerivAt (fun τ : ℝ => x + τ • u) u t := by
    simpa using ((hasDerivAt_id t).smul_const u).const_add x
  have hq : HasDerivAt (fun τ : ℝ => ‖x + τ • u‖ ^ 2) (2 * ⟪x + t • u, u⟫) t := hline.norm_sq
  have hρ : HasDerivAt (fun τ : ℝ => Real.smoothTransition (2 - ‖x + τ • u‖ ^ 2 / L ^ 2))
      (deriv Real.smoothTransition (2 - ‖x + t • u‖ ^ 2 / L ^ 2) *
        (-(2 * ⟪x + t • u, u⟫ / L ^ 2))) t := by
    have h1 : HasDerivAt (fun τ : ℝ => 2 - ‖x + τ • u‖ ^ 2 / L ^ 2)
        (-(2 * ⟪x + t • u, u⟫ / L ^ 2)) t := by
      simpa using (hq.div_const (L ^ 2)).const_sub 2
    exact (Real.hasDerivAt_smoothTransition _).comp t h1
  have hfun : (fun τ : ℝ => shearCoeff ℓ T L s (x + τ • u)) = fun τ : ℝ =>
      Real.smoothTransition s * shearProfile T (ℓ x) *
        Real.smoothTransition (2 - ‖x + τ • u‖ ^ 2 / L ^ 2) := by
    funext τ
    rw [shearCoeff, map_add, map_smul, hu, smul_zero, add_zero]
  refine ⟨_, hfun ▸ hρ.const_mul _, ?_⟩
  have hσ : |Real.smoothTransition s| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg s)]
    exact Real.smoothTransition.le_one s
  have hP := abs_shearProfile_le hT (ℓ x)
  by_cases hbig : 2 * L ^ 2 < ‖x + t • u‖ ^ 2
  · have hneg : 2 - ‖x + t • u‖ ^ 2 / L ^ 2 ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ (by positivity)]
      exact hbig.le
    rw [Real.deriv_smoothTransition_of_nonpos hneg, zero_mul, mul_zero, abs_zero]
    norm_num
  · rw [not_lt] at hbig
    have hnorm : ‖x + t • u‖ ≤ 2 * L := by
      have : ‖x + t • u‖ ^ 2 ≤ (2 * L) ^ 2 := by nlinarith
      exact abs_le_of_sq_le_sq' this (by positivity) |>.2
    have hinner : |⟪x + t • u, u⟫| ≤ 2 * L * ‖u‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u))
    have hd : |deriv Real.smoothTransition (2 - ‖x + t • u‖ ^ 2 / L ^ 2) *
        (-(2 * ⟪x + t • u, u⟫ / L ^ 2))| ≤ 15 * (4 * ‖u‖ / L) := by
      rw [abs_mul, abs_neg, abs_div, abs_mul, abs_two,
        abs_of_pos (by positivity : (0 : ℝ) < L ^ 2),
        abs_of_nonneg (Real.deriv_smoothTransition_nonneg _)]
      refine mul_le_mul (Real.deriv_smoothTransition_le _) ?_ (by positivity) (by norm_num)
      rw [div_le_div_iff₀ (by positivity) hL]
      nlinarith [norm_nonneg u]
    rw [abs_mul, abs_mul]
    calc |Real.smoothTransition s| * |shearProfile T (ℓ x)| *
          |deriv Real.smoothTransition (2 - ‖x + t • u‖ ^ 2 / L ^ 2) *
            (-(2 * ⟪x + t • u, u⟫ / L ^ 2))|
        ≤ 1 * (2 * T) * (15 * (4 * ‖u‖ / L)) := by gcongr
      _ = 120 * T * ‖u‖ / L := by ring
      _ ≤ 1 / 2 := by
        rw [div_le_iff₀ hL]
        linarith

/-- Along a line of direction `u`, with `ℓ u = 0`, the coefficient of the localised shear varies
at most by half the distance, when `L` is large. -/
theorem abs_shearCoeff_line_sub_le {ℓ : E3 →L[ℝ] ℝ} {u : E3} (hu : ℓ u = 0) {T L : ℝ}
    (hT : 0 < T) (hL : 0 < L) (hLT : 240 * T * ‖u‖ ≤ L) (s : ℝ) (x : E3) (t : ℝ) :
    |shearCoeff ℓ T L s (x + t • u) - shearCoeff ℓ T L s x| ≤ 1 / 2 * |t| := by
  choose d hd hd' using fun τ => exists_hasDerivAt_shearCoeff_line hu hT hL hLT s x τ
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ : ℝ => shearCoeff ℓ T L s (x + τ • u)) (f' := d) (s := univ)
    (fun τ _ => (hd τ).hasDerivWithinAt) (fun τ _ => by simpa using hd' τ) convex_univ
    (mem_univ (0 : ℝ)) (mem_univ t)
  simpa using h

/-- The localised shears form a compactly supported isotopy, when `L` is large. -/
theorem isCompactIsotopy_shear {ℓ : E3 →L[ℝ] ℝ} {u : E3} (hu : ℓ u = 0) {T L : ℝ}
    (hT : 0 < T) (hL : 0 < L) (hLT : 240 * T * ‖u‖ ≤ L) :
    IsCompactIsotopy (fun s x => x + shearCoeff ℓ T L s x • u)
      (Metric.closedBall 0 (2 * L)) := by
  refine isCompactIsotopy_of_injective ?_ ?_ ?_ ?_ (isCompact_closedBall 0 (2 * L)) ?_
  · exact contDiff_snd.add ((contDiff_shearCoeff ℓ T L).smul contDiff_const)
  · intro x
    simp [shearCoeff, Real.smoothTransition.zero]
  · intro s x y hxy
    have hxy' : x + shearCoeff ℓ T L s x • u = y + shearCoeff ℓ T L s y • u := hxy
    have hy : y = x + (shearCoeff ℓ T L s x - shearCoeff ℓ T L s y) • u := by
      rw [sub_smul, ← add_sub_assoc, hxy', add_sub_cancel_right]
    have h := abs_shearCoeff_line_sub_le hu hT hL hLT s x
      (shearCoeff ℓ T L s x - shearCoeff ℓ T L s y)
    rw [← hy, abs_sub_comm] at h
    have h0 : shearCoeff ℓ T L s x - shearCoeff ℓ T L s y = 0 :=
      abs_eq_zero.1 (by linarith [abs_nonneg (shearCoeff ℓ T L s x - shearCoeff ℓ T L s y)])
    rw [hy, h0, zero_smul, add_zero]
  · intro s x
    have hc : DifferentiableAt ℝ (shearCoeff ℓ T L s) x :=
      ((contDiff_shearCoeff ℓ T L).comp (contDiff_const.prodMk contDiff_id) :
        ContDiff ℝ ∞ fun x : E3 => shearCoeff ℓ T L s x).differentiable (by simp) x
    have hD : HasFDerivAt (fun x => x + shearCoeff ℓ T L s x • u)
        (ContinuousLinearMap.id ℝ E3 + (fderiv ℝ (shearCoeff ℓ T L s) x).smulRight u) x :=
      (hasFDerivAt_id x).add (hc.hasFDerivAt.smul_const u)
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_shearCoeff_line hu hT hL hLT s x 0
    have hdu : fderiv ℝ (shearCoeff ℓ T L s) x u = d := by
      have hline : HasDerivAt (fun τ : ℝ => x + τ • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
      have hc' : HasFDerivAt (shearCoeff ℓ T L s) (fderiv ℝ (shearCoeff ℓ T L s) x)
          (x + (0 : ℝ) • u) := by
        rw [zero_smul, add_zero]
        exact hc.hasFDerivAt
      have h2 := hc'.comp_hasDerivAt (0 : ℝ) hline
      exact h2.unique hd
    rw [hD.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : v + fderiv ℝ (shearCoeff ℓ T L s) x v • u = 0 := hv
    have hv2 : v = -(fderiv ℝ (shearCoeff ℓ T L s) x v) • u := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hv'
    have ha : fderiv ℝ (shearCoeff ℓ T L s) x v * (1 + d) = 0 := by
      have h1 := congrArg (fderiv ℝ (shearCoeff ℓ T L s) x) hv2
      rw [map_smul, hdu, smul_eq_mul] at h1
      linarith
    have hd1 : 1 + d ≠ 0 := by
      have := abs_le.1 hd'
      linarith
    rw [hv2, (mul_eq_zero.1 ha).resolve_right hd1, neg_zero, zero_smul]
  · intro s x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    rw [shearCoeff_of_lt_norm ℓ T hL s hx, zero_smul, add_zero]

/-- (E-P1) **Localised shear.**  For a linear form `ℓ` and a vector `u` with `ℓ u = 0`, some
compactly supported isotopy ends at a map which is the shear `x ↦ x + ℓ x • u` on the ball of
radius `R`. -/
theorem exists_isCompactIsotopy_shear (ℓ : E3 →L[ℝ] ℝ) (u : E3) (hu : ℓ u = 0) (R : ℝ) :
    ∃ (D : ℝ → E3 → E3) (K : Set E3), IsCompactIsotopy D K ∧
      ∀ x : E3, ‖x‖ ≤ R → D 1 x = x + ℓ x • u := by
  have hT : 0 < ‖ℓ‖ * |R| + 1 := by positivity
  have hL : 0 < |R| + 1 + 240 * (‖ℓ‖ * |R| + 1) * ‖u‖ := by positivity
  refine ⟨_, _, isCompactIsotopy_shear hu hT hL (by linarith [abs_nonneg R]), fun x hx => ?_⟩
  have hxR : ‖x‖ ≤ |R| := hx.trans (le_abs_self R)
  have h1 : |ℓ x| ≤ ‖ℓ‖ * |R| + 1 := by
    have := (ℓ.le_opNorm x).trans (mul_le_mul_of_nonneg_left hxR (norm_nonneg ℓ))
    rw [Real.norm_eq_abs] at this
    linarith
  have h2 : ‖x‖ ≤ |R| + 1 + 240 * (‖ℓ‖ * |R| + 1) * ‖u‖ := by
    have : 0 ≤ 240 * (‖ℓ‖ * |R| + 1) * ‖u‖ := by positivity
    linarith
  change x + shearCoeff ℓ _ _ 1 x • u = _
  rw [shearCoeff_one hT hL h1 h2]

end Skein.Fibred
