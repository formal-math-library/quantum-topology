/-
The standard surface of genus one as a torus of revolution.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.HandlebodyDisc

/-!
# The standard surface of genus one as a torus of revolution

For one hole the standard surface is symmetric about the third axis: turning the oval over the
hole about it gives coordinates `(a, s)`, with the oval at `a = 0` and the rim at `s = π`.

## Main results

* `FarTopology.Rank.Base.injective_fderiv_torusPoint`: the coordinates are an immersion.
* `FarTopology.Rank.Base.eq_of_torusPoint_eq`: they are one-to-one up to periods.
* `FarTopology.Rank.Base.torusPoint_zero_lt_level`: two bands lie below the cut.
* `FarTopology.Rank.Base.torusMap`: the coordinates as a map of a torus.
-/

open Real Set
open scoped ContDiff
open Surface (standard holeCentre holeRadius)
open Surface.StandardSolid (meridianPoint)

noncomputable section

namespace FarTopology.Rank.Base

/-- The distance from the axis of the point at angle `s` of the oval of the standard torus. -/
def axisDist (s : ℝ) : ℝ := 2 / 3 + cos s / 3

/-- The height of the point at angle `s` of the oval of the standard torus. -/
def axisHeight (s : ℝ) : ℝ := sin s / 3 * √((1 + axisDist s) * (axisDist s + 1 / 3))

/-- The point of the standard torus at angle `a` about the axis and angle `s` of the oval. -/
def torusPoint (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(axisDist p.2 * sin p.1), axisDist p.2 * cos p.1, axisHeight p.2]

/-- The distance from the axis lies between a third and one. -/
theorem axisDist_mem (s : ℝ) : axisDist s ∈ Icc (1 / 3 : ℝ) 1 := by
  constructor <;> unfold axisDist <;> linarith [neg_one_le_cos s, cos_le_one s]

/-- The factor under the root of the height is positive. -/
theorem axisFactor_pos (s : ℝ) : 0 < (1 + axisDist s) * (axisDist s + 1 / 3) := by
  have h := (axisDist_mem s).1
  positivity

/-- The coordinates depend smoothly on the angles. -/
theorem contDiff_torusPoint : ContDiff ℝ ∞ torusPoint := by
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => axisDist p.2 := by unfold axisDist; fun_prop
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (hd.mul (by fun_prop)).neg
  · exact hd.mul (by fun_prop)
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => axisHeight p.2
    unfold axisHeight
    refine ContDiff.mul (by fun_prop) (ContDiff.sqrt ?_ fun p => (axisFactor_pos p.2).ne')
    exact (contDiff_const.add hd).mul (hd.add contDiff_const)

/-- The point lies at its distance from the axis. -/
theorem sq_add_sq_torusPoint (p : ℝ × ℝ) :
    torusPoint p 0 ^ 2 + torusPoint p 1 ^ 2 = axisDist p.2 ^ 2 := by
  show (-(axisDist p.2 * sin p.1)) ^ 2 + (axisDist p.2 * cos p.1) ^ 2 = _
  linear_combination axisDist p.2 ^ 2 * sin_sq_add_cos_sq p.1

/-- The points lie on the standard surface of genus one. -/
theorem torusPoint_mem (p : ℝ × ℝ) : torusPoint p ∈ standard 1 := by
  rw [Surface.mem_standard_iff, Fin.prod_univ_one]
  have h : holeCentre 1 (0 : Fin 1) = 0 ∧ holeRadius 1 = 1 / 3 := by
    constructor <;> norm_num [holeCentre, holeRadius]
  rw [h.1, h.2, sub_zero, show (1 : ℝ) - torusPoint p 0 ^ 2 - torusPoint p 1 ^ 2 =
    1 - axisDist p.2 ^ 2 by linarith [sq_add_sq_torusPoint p], sq_add_sq_torusPoint]
  show (sin p.2 / 3 * √((1 + axisDist p.2) * (axisDist p.2 + 1 / 3))) ^ 2 = _
  rw [mul_pow, sq_sqrt (axisFactor_pos _).le, axisDist]
  linear_combination (((1 + (2 / 3 + cos p.2 / 3)) * (2 / 3 + cos p.2 / 3 + 1 / 3)) / 9) *
    sin_sq_add_cos_sq p.2

/-- The coordinates are periodic in both angles. -/
theorem torusPoint_add_two_pi (a s : ℝ) :
    torusPoint (a + 2 * π, s) = torusPoint (a, s) ∧
      torusPoint (a, s + 2 * π) = torusPoint (a, s) := by
  simp [torusPoint, axisDist, axisHeight]

/-- **The coordinates are one-to-one up to periods.** -/
theorem eq_of_torusPoint_eq {a s a' s' : ℝ} (h : torusPoint (a, s) = torusPoint (a', s')) :
    (∃ m : ℤ, a - a' = m * (2 * π)) ∧ ∃ m : ℤ, s - s' = m * (2 * π) := by
  have h0 : -(axisDist s * sin a) = -(axisDist s' * sin a') := congrArg (fun q => q 0) h
  have h1 : axisDist s * cos a = axisDist s' * cos a' := congrArg (fun q => q 1) h
  have h2 : axisHeight s = axisHeight s' := congrArg (fun q => q 2) h
  have hd : axisDist s = axisDist s' := by
    refine (sq_eq_sq₀ (le_trans (by norm_num) (axisDist_mem s).1)
      (le_trans (by norm_num) (axisDist_mem s').1)).1 ?_
    rw [← sq_add_sq_torusPoint (a, s), h, sq_add_sq_torusPoint]
  have hp : (0 : ℝ) < axisDist s' := by linarith [(axisDist_mem s').1]
  rw [hd] at h0 h1
  refine ⟨?_, ?_⟩
  · obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
      (mul_left_cancel₀ hp.ne' h1) (mul_left_cancel₀ hp.ne' (neg_inj.1 h0)))
    exact ⟨m, by rw [hm]; ring⟩
  · have hc : cos s = cos s' := by unfold axisDist at hd; linarith
    have hs : sin s = sin s' := by
      have := mul_right_cancel₀ (sqrt_pos.2 (axisFactor_pos s')).ne'
        (show sin s / 3 * √((1 + axisDist s') * (axisDist s' + 1 / 3)) =
          sin s' / 3 * √((1 + axisDist s') * (axisDist s' + 1 / 3)) by
          rw [axisHeight, axisHeight, hd] at h2; exact h2)
      linarith
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    exact ⟨m, by rw [hm]; ring⟩

/-- **The coordinates are an immersion.** -/
theorem injective_fderiv_torusPoint (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ torusPoint p) := by
  obtain ⟨a, s⟩ := p
  set L := fderiv ℝ torusPoint (a, s)
  have hL : HasFDerivAt torusPoint L (a, s) :=
    (contDiff_torusPoint.differentiable (by simp) _).hasFDerivAt
  rw [injective_iff_map_eq_zero]
  intro v hv
  have key : ∀ i,
      HasDerivAt (fun r : ℝ => torusPoint (a + r * v.1, s + r * v.2) i) 0 0 := fun i => by
    have ha : HasDerivAt (fun r : ℝ => a + r * v.1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add a
    have hs : HasDerivAt (fun r : ℝ => s + r * v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add s
    have hl : HasDerivAt (fun r : ℝ => (a + r * v.1, s + r * v.2)) v 0 := ha.prodMk hs
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0
      ((show HasFDerivAt torusPoint L ((fun r : ℝ => (a + r * v.1, s + r * v.2)) 0) by
        simpa using hL).comp_hasDerivAt 0 hl)
    rw [hv] at this
    exact this.congr_deriv (map_zero _)
  have ha : HasDerivAt (fun r : ℝ => a + r * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add a
  have hs : HasDerivAt (fun r : ℝ => s + r * v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add s
  have hd : HasDerivAt (fun r : ℝ => axisDist (s + r * v.2)) (-sin s * v.2 / 3) 0 := by
    have := ((hs.cos).div_const 3).const_add (2 / 3 : ℝ)
    simpa [axisDist] using this
  have e0 := ((hd.mul ha.sin).neg).unique (key 0)
  have e1 := (hd.mul ha.cos).unique (key 1)
  simp only [zero_mul, add_zero] at e0 e1
  have hp : (0 : ℝ) < axisDist s := by linarith [(axisDist_mem s).1]
  have hv1 : axisDist s * v.1 = 0 := by
    linear_combination (-cos a) * e0 - sin a * e1 - axisDist s * v.1 * sin_sq_add_cos_sq a
  have hv1' : v.1 = 0 := (mul_eq_zero.1 hv1).resolve_left hp.ne'
  have hv2 : sin s * v.2 = 0 := by
    rw [hv1'] at e0 e1
    linear_combination 3 * sin a * e0 - 3 * cos a * e1 - sin s * v.2 * sin_sq_add_cos_sq a
  refine Prod.ext hv1' ?_
  rcases mul_eq_zero.1 hv2 with h | h
  · -- at the two points of height zero the oval is vertical
    set R : ℝ → ℝ := fun u => √((1 + axisDist u) * (axisDist u + 1 / 3))
    have hR : DifferentiableAt ℝ R s := by
      refine DifferentiableAt.sqrt ?_ (axisFactor_pos s).ne'
      unfold axisDist
      fun_prop
    have hh : HasDerivAt axisHeight (cos s / 3 * R s + sin s / 3 * deriv R s) s :=
      ((hasDerivAt_sin s).div_const 3).mul hR.hasDerivAt
    have e2' : HasDerivAt (fun r : ℝ => torusPoint (a + r * v.1, s + r * v.2) 2)
        ((cos s / 3 * R s + sin s / 3 * deriv R s) * v.2) 0 :=
      HasDerivAt.comp (h₂ := axisHeight) (0 : ℝ) (by simpa using hh) hs
    have e2 := e2'.unique (key 2)
    rw [h] at e2
    have hc : cos s ≠ 0 := fun h' => by simpa [h, h'] using sin_sq_add_cos_sq s
    have hRp : 0 < R s := sqrt_pos.2 (axisFactor_pos s)
    simpa [hc, hRp.ne'] using e2
  · exact h

/-- The oval over the hole is the meridian of the coordinate `a = 0`. -/
theorem torusPoint_zero_eq (s : ℝ) : torusPoint (0, s) = meridianPoint (0 : Fin 1) s 0 := by
  have hd : axisDist s = Surface.StandardSolid.discY (0 : Fin 1) 0 (cos s) := by
    simp [axisDist, Surface.StandardSolid.discY, Surface.StandardSolid.chordMid,
      Surface.StandardSolid.chordHalf, Surface.StandardSolid.chordTop,
      Surface.StandardSolid.chordBottom, holeCentre, holeRadius]
    ring
  ext i
  fin_cases i
  · simp [torusPoint, meridianPoint, Surface.StandardSolid.discPoint_zero, holeCentre]
  · simp [torusPoint, meridianPoint, Surface.StandardSolid.discPoint_one, hd]
  · show axisHeight s = Surface.StandardSolid.chordHalf (0 : Fin 1) 0 * (Circle.exp s : ℂ).im *
      √(Surface.StandardSolid.discFactor (0 : Fin 1) 0 (Circle.exp s : ℂ).re)
    rw [Surface.circle_exp_re, Surface.circle_exp_im]
    have hT : Surface.StandardSolid.chordTop (0 : Fin 1) 0 = 1 := by
      simp [Surface.StandardSolid.chordTop, holeCentre]
    have hB : Surface.StandardSolid.chordBottom 1 0 = 1 / 3 := by
      simp [Surface.StandardSolid.chordBottom, holeRadius]
    have hE : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
    rw [axisHeight, hd, Surface.StandardSolid.chordHalf, Surface.StandardSolid.discFactor, hT, hB,
      hE, Finset.prod_empty, mul_one]
    ring

/-- The rim of the hole is the coordinate line `s = π`, with its parameter turned by `π / 2`. -/
theorem torusPoint_pi (t : ℝ) :
    torusPoint (t - π / 2, π) = !₂[cos t / 3, sin t / 3, 0] := by
  ext i
  fin_cases i <;> simp [torusPoint, axisDist, axisHeight, sin_sub, cos_sub] <;> ring

/-- On the bands about the oval and about the rim the first coordinate is at most a half. -/
theorem torusPoint_zero_le {a s : ℝ} (h : |a| ≤ 1 / 2 ∨ |s - π| ≤ 1) :
    torusPoint (a, s) 0 ≤ 1 / 2 := by
  show -(axisDist s * sin a) ≤ _
  obtain ⟨h1, h2⟩ := axisDist_mem s
  refine (neg_le_abs _).trans ?_
  rw [abs_mul, abs_of_nonneg (le_trans (by norm_num) h1)]
  rcases h with h | h
  · have := (Real.abs_sin_le_abs (x := a)).trans h
    nlinarith [abs_nonneg (sin a)]
  · have hc : cos (s - π) ≥ 1 / 2 := by
      have := Real.one_sub_sq_div_two_le_cos (x := s - π)
      nlinarith [sq_abs (s - π), abs_nonneg (s - π)]
    rw [cos_sub_pi] at hc
    have := abs_sin_le_one a
    unfold axisDist at h1 h2 ⊢
    nlinarith [abs_nonneg (sin a)]

/-- A half is below the cut. -/
theorem half_lt_level : (1 / 2 : ℝ) < Surface.StandardCut.level 1 := by
  norm_num [Surface.StandardCut.level, Surface.StandardCut.param]

/-- **Two bands below the cut**: about the oval and about the rim. -/
theorem torusPoint_zero_lt_level {a s : ℝ} (h : |a| ≤ 1 / 2 ∨ |s - π| ≤ 1) :
    torusPoint (a, s) 0 < Surface.StandardCut.level 1 :=
  (torusPoint_zero_le h).trans_lt half_lt_level

/-- The torus of revolution, parametrised by two points of the circle. -/
def torusMap : C(Circle × Circle, standard 1) where
  toFun p := ⟨torusPoint (Complex.arg p.1, Complex.arg p.2), torusPoint_mem _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    have h : ∀ z : Circle, cos (Complex.arg z) = (z : ℂ).re ∧ sin (Complex.arg z) = (z : ℂ).im :=
      fun z => by rw [← Surface.circle_exp_re, ← Surface.circle_exp_im, Circle.exp_arg]; simp
    fin_cases i <;> simp only [axisDist, axisHeight, h, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] <;> fun_prop

/-- At the exponentials of two angles the torus map is the point at these angles. -/
theorem torusMap_exp (a s : ℝ) :
    (torusMap (Circle.exp a, Circle.exp s) : EuclideanSpace ℝ (Fin 3)) = torusPoint (a, s) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp a))
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s))
  show torusPoint (Complex.arg (Circle.exp a : ℂ), Complex.arg (Circle.exp s : ℂ)) = _
  rw [hk, hl]
  simp [torusPoint, axisDist, axisHeight]

end FarTopology.Rank.Base

end
