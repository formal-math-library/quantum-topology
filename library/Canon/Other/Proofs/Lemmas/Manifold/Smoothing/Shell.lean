import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The cylindrical shell about an axis in space

The shell of the points at distance strictly between one and two from the first axis is the
product of the line, the interval of the radii and the circle. A monotone change of the first
coordinate that fixes a middle interval squeezes it onto a bounded piece.

## Main definitions

* `Canon.Smoothing.cylinderRadius`, `Canon.Smoothing.shellCylinder`: the radius and the shell;
* `Canon.Smoothing.shellPoint`, `Canon.Smoothing.shellAngle`: its coordinates;
* `Canon.Smoothing.squeezeTime`: the change of the first coordinate.
-/

noncomputable section

open Set Metric Topology
open scoped ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The distance from the first axis. -/
def cylinderRadius (x : E3) : ℝ := √(x 1 ^ 2 + x 2 ^ 2)

/-- The open shell of radii one and two about the first axis. -/
def shellCylinder : Set E3 := {x | 1 < cylinderRadius x ∧ cylinderRadius x < 2}

/-- The point with given first coordinate, radius and angle. -/
def shellPoint (t r : ℝ) (z : Circle) : E3 := !₂[t, r * (z : ℂ).re, r * (z : ℂ).im]

/-- The angle about the first axis, meaningful off the axis. -/
def shellAngle (x : E3) : Circle := Circle.exp (Complex.arg ⟨x 1, x 2⟩)

theorem shellPoint_apply_zero (t r : ℝ) (z : Circle) : shellPoint t r z 0 = t := by
  simp [shellPoint]

theorem shellPoint_apply_one (t r : ℝ) (z : Circle) :
    shellPoint t r z 1 = r * (z : ℂ).re := by simp [shellPoint]

theorem shellPoint_apply_two (t r : ℝ) (z : Circle) :
    shellPoint t r z 2 = r * (z : ℂ).im := by simp [shellPoint]

theorem cylinderRadius_eq_norm (x : E3) : cylinderRadius x = ‖(⟨x 1, x 2⟩ : ℂ)‖ := by
  rw [cylinderRadius, Complex.norm_def, Complex.normSq_mk]
  ring_nf

theorem cylinderRadius_shellPoint {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (z : Circle) :
    cylinderRadius (shellPoint t r z) = r := by
  have h1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    rw [← Circle.normSq_coe z, Complex.normSq_apply]
    ring
  rw [cylinderRadius, shellPoint_apply_one, shellPoint_apply_two, mul_pow, mul_pow, ← mul_add, h1,
    mul_one, Real.sqrt_sq hr]

theorem coe_shellAngle {x : E3} (hx : 0 < cylinderRadius x) :
    (shellAngle x : ℂ) = (cylinderRadius x)⁻¹ • (⟨x 1, x 2⟩ : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I ⟨x 1, x 2⟩
  rw [← cylinderRadius_eq_norm] at h
  rw [shellAngle, Circle.coe_exp, Complex.real_smul]
  conv_rhs => rw [← h, ← mul_assoc, Complex.ofReal_inv,
    inv_mul_cancel₀ (by exact_mod_cast hx.ne'), one_mul]

theorem shellPoint_coords {x : E3} (hx : 0 < cylinderRadius x) :
    shellPoint (x 0) (cylinderRadius x) (shellAngle x) = x := by
  ext i
  fin_cases i <;> simp [shellPoint, coe_shellAngle hx, hx.ne']

theorem shellAngle_shellPoint {r : ℝ} (hr : 0 < r) (t : ℝ) (z : Circle) :
    shellAngle (shellPoint t r z) = z := by
  refine Circle.ext ?_
  rw [coe_shellAngle (by rwa [cylinderRadius_shellPoint hr.le]), cylinderRadius_shellPoint hr.le]
  apply Complex.ext <;> simp [shellPoint_apply_one, shellPoint_apply_two, hr.ne']

theorem pos_of_mem_shellCylinder {x : E3} (hx : x ∈ shellCylinder) : 0 < cylinderRadius x :=
  zero_lt_one.trans hx.1

theorem shellPoint_mem {t r : ℝ} (z : Circle) (h1 : 1 < r) (h2 : r < 2) :
    shellPoint t r z ∈ shellCylinder := by
  show 1 < cylinderRadius _ ∧ cylinderRadius _ < 2
  rw [cylinderRadius_shellPoint (by linarith)]
  exact ⟨h1, h2⟩

theorem continuous_cylinderRadius : Continuous cylinderRadius := by unfold cylinderRadius; fun_prop

theorem isOpen_shellCylinder : IsOpen shellCylinder :=
  (isOpen_lt continuous_const continuous_cylinderRadius).inter
    (isOpen_lt continuous_cylinderRadius continuous_const)

theorem contDiffAt_cylinderRadius {x : E3} (hx : 0 < cylinderRadius x) :
    ContDiffAt ℝ ∞ cylinderRadius x :=
  ContDiffAt.sqrt (by fun_prop) (fun h => hx.ne' (by rw [cylinderRadius, h, Real.sqrt_zero]))

theorem continuous_shellPoint :
    Continuous fun p : ℝ × ℝ × Circle => shellPoint p.1 p.2.1 p.2.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem continuousOn_shellAngle : ContinuousOn shellAngle {x | 0 < cylinderRadius x} := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  refine (IsInducing.subtypeVal : IsInducing ((↑) : Circle → ℂ)).continuousAt_iff.2 ?_
  refine ContinuousAt.congr (f := fun y => (cylinderRadius y)⁻¹ • (⟨y 1, y 2⟩ : ℂ)) ?_ ?_
  · exact (continuous_cylinderRadius.continuousAt.inv₀ (ne_of_gt hx)).smul
      (Complex.equivRealProdCLM.symm.continuous.comp
        ((by fun_prop : Continuous fun x : E3 => (x 1, x 2)))).continuousAt
  · filter_upwards [continuous_cylinderRadius.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact (coe_shellAngle hy).symm

/-- A segment of radii over a piece of the shell stays in the shell, with the radius affine. -/
theorem mem_shellCylinder_of_convexComb {r r' : ℝ} (h : 1 < r ∧ r < 2) (h' : 1 < r' ∧ r' < 2)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    1 < (1 - u) * r + u * r' ∧ (1 - u) * r + u * r' < 2 :=
  convex_Ioo (1 : ℝ) 2 h h' (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel _ _)

/-- The change of time that fixes `[-τ, τ]` and squeezes the line onto `(-2, 2)`. -/
def squeezeTime (τ t : ℝ) : ℝ :=
  max (-τ) (min τ t) +
    (2 - τ) * (max (t - τ) 0 / (1 + max (t - τ) 0) - max (-t - τ) 0 / (1 + max (-t - τ) 0))

/-- The inverse of the squeeze of time on `(-2, 2)`. -/
def expandTime (τ t : ℝ) : ℝ :=
  max (-τ) (min τ t) + max (t - τ) 0 / (2 - τ - max (t - τ) 0) -
    max (-t - τ) 0 / (2 - τ - max (-t - τ) 0)

section Time

variable {τ : ℝ} (h0 : 0 ≤ τ) (h2 : τ < 2)
include h0 h2

omit h0 h2 in
theorem squeezeTime_of_le {t : ℝ} (ht : |t| ≤ τ) : squeezeTime τ t = t := by
  obtain ⟨h1, h1'⟩ := abs_le.1 ht
  simp [squeezeTime, min_eq_right h1', max_eq_right h1, max_eq_right (by linarith : t - τ ≤ 0),
    max_eq_right (by linarith : -t - τ ≤ 0)]

omit h2 in
theorem squeezeTime_of_ge {t : ℝ} (ht : τ ≤ t) :
    squeezeTime τ t = τ + (2 - τ) * ((t - τ) / (1 + (t - τ))) := by
  simp [squeezeTime, min_eq_left ht, max_eq_right (by linarith : -τ ≤ τ),
    max_eq_left (by linarith : 0 ≤ t - τ), max_eq_right (by linarith : -t - τ ≤ 0)]

omit h2 in
theorem squeezeTime_neg (t : ℝ) : squeezeTime τ (-t) = -squeezeTime τ t := by
  rcases le_total |t| τ with h | h
  · rw [squeezeTime_of_le h, squeezeTime_of_le (by rwa [abs_neg])]
  · simp only [squeezeTime, neg_neg]
    rcases le_abs.1 h with h' | h'
    · simp [min_eq_left h', min_eq_right (by linarith : -t ≤ τ),
        max_eq_left (by linarith : -t ≤ -τ), max_eq_right (by linarith : -τ ≤ τ)]
      ring
    · simp [min_eq_left h', min_eq_right (by linarith : t ≤ τ),
        max_eq_left (by linarith : t ≤ -τ), max_eq_right (by linarith : -τ ≤ τ)]
      ring

theorem squeezeTime_mem {t : ℝ} (ht : τ ≤ t) : squeezeTime τ t ∈ Ico τ 2 := by
  rw [squeezeTime_of_ge h0 ht]
  have hu : 0 ≤ t - τ := by linarith
  have h1 : (t - τ) / (1 + (t - τ)) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h3 : 0 ≤ (t - τ) / (1 + (t - τ)) := div_nonneg hu (by linarith)
  exact ⟨by nlinarith, by nlinarith⟩

theorem abs_squeezeTime_lt (t : ℝ) : |squeezeTime τ t| < 2 := by
  rcases le_total |t| τ with h | h
  · rw [squeezeTime_of_le h]
    linarith
  rcases le_abs.1 h with h' | h'
  · obtain ⟨ha, hb⟩ := squeezeTime_mem h0 h2 h'
    rw [abs_of_nonneg (h0.trans ha)]
    exact hb
  · obtain ⟨ha, hb⟩ := squeezeTime_mem h0 h2 h'
    rw [← abs_neg, ← squeezeTime_neg h0, abs_of_nonneg (h0.trans ha)]
    exact hb

theorem le_abs_squeezeTime {t : ℝ} (ht : τ ≤ |t|) : τ ≤ |squeezeTime τ t| := by
  rcases le_abs.1 ht with h' | h'
  · exact (squeezeTime_mem h0 h2 h').1.trans (le_abs_self _)
  · rw [← abs_neg, ← squeezeTime_neg h0]
    exact (squeezeTime_mem h0 h2 h').1.trans (le_abs_self _)

omit h0 h2 in
theorem continuous_squeezeTime : Continuous (squeezeTime τ) := by
  unfold squeezeTime
  refine Continuous.add (by fun_prop) (continuous_const.mul ((Continuous.div (by fun_prop)
    (by fun_prop) fun t => ?_).sub (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_)))
  · linarith [le_max_right (t - τ) 0]
  · linarith [le_max_right (-t - τ) 0]

omit h0 in
theorem continuousOn_expandTime : ContinuousOn (expandTime τ) (Ioo (-2) 2) := by
  unfold expandTime
  refine ((Continuous.continuousOn (by fun_prop)).add ((Continuous.continuousOn (by fun_prop)).div
    (Continuous.continuousOn (by fun_prop)) fun t ht => ?_)).sub
    ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      fun t ht => ?_) <;> refine ne_of_gt (sub_pos.2 (max_lt ?_ (by linarith)))
  · linarith [ht.2]
  · linarith [ht.1]

theorem expandTime_squeezeTime (t : ℝ) : expandTime τ (squeezeTime τ t) = t := by
  have key : ∀ t, τ ≤ t → expandTime τ (squeezeTime τ t) = t := fun t ht => by
    obtain ⟨ha, hb⟩ := squeezeTime_mem h0 h2 ht
    have hs := squeezeTime_of_ge h0 ht
    have h1 : 0 < 1 + (t - τ) := by linarith
    rw [expandTime, min_eq_left ha, max_eq_right (by linarith : -τ ≤ τ),
      max_eq_left (by linarith : 0 ≤ squeezeTime τ t - τ),
      max_eq_right (by linarith : -squeezeTime τ t - τ ≤ 0), zero_div, sub_zero, hs]
    have h3 : (2 : ℝ) - τ ≠ 0 := by linarith
    field_simp
    ring_nf
    field_simp
    ring
  rcases le_total |t| τ with h | h
  · obtain ⟨h1, h1'⟩ := abs_le.1 h
    rw [squeezeTime_of_le h]
    simp [expandTime, min_eq_right h1', max_eq_right h1, max_eq_right (by linarith : t - τ ≤ 0),
      max_eq_right (by linarith : -t - τ ≤ 0)]
  rcases le_abs.1 h with h' | h'
  · exact key t h'
  · have h3 := key (-t) h'
    obtain ⟨ha, hb⟩ := squeezeTime_mem h0 h2 h'
    rw [squeezeTime_neg h0] at h3 ha hb
    simp only [expandTime, neg_neg] at h3 ⊢
    rw [min_eq_left ha, max_eq_right (by linarith : -τ ≤ τ),
      max_eq_right (by linarith : squeezeTime τ t - τ ≤ 0)] at h3
    rw [min_eq_right (by linarith : squeezeTime τ t ≤ τ),
      max_eq_left (by linarith : squeezeTime τ t ≤ -τ),
      max_eq_right (by linarith : squeezeTime τ t - τ ≤ 0)]
    simp only [zero_div, sub_zero, add_zero] at h3 ⊢
    linarith

theorem squeezeTime_expandTime {s : ℝ} (hs : |s| < 2) : squeezeTime τ (expandTime τ s) = s := by
  have key : ∀ s, τ ≤ s → s < 2 → squeezeTime τ (expandTime τ s) = s := fun s ha hb => by
    have hd : 0 < 2 - τ - (s - τ) := by linarith
    have he : expandTime τ s = τ + (s - τ) / (2 - τ - (s - τ)) := by
      simp [expandTime, min_eq_left ha, max_eq_right (by linarith : -τ ≤ τ),
        max_eq_left (by linarith : 0 ≤ s - τ), max_eq_right (by linarith : -s - τ ≤ 0)]
    have hge : τ ≤ expandTime τ s := by
      rw [he]
      linarith [div_nonneg (by linarith : (0 : ℝ) ≤ s - τ) hd.le]
    have h1 : (2 - τ - (s - τ)) + (s - τ) ≠ 0 := by linarith
    rw [squeezeTime_of_ge h0 hge, he, add_sub_cancel_left]
    field_simp
    ring
  rcases le_total |s| τ with h | h
  · obtain ⟨h1, h1'⟩ := abs_le.1 h
    rw [show expandTime τ s = s by simp [expandTime, min_eq_right h1', max_eq_right h1,
      max_eq_right (by linarith : s - τ ≤ 0), max_eq_right (by linarith : -s - τ ≤ 0)],
      squeezeTime_of_le h]
  rcases le_abs.1 h with h' | h'
  · exact key s h' (abs_lt.1 hs).2
  · have he : expandTime τ s = -expandTime τ (-s) := by
      simp [expandTime, min_eq_left h', min_eq_right (by linarith : s ≤ τ),
        max_eq_left (by linarith : s ≤ -τ), max_eq_right (by linarith : -τ ≤ τ),
        max_eq_right (by linarith : s - τ ≤ 0)]
      ring
    rw [he, squeezeTime_neg h0, key (-s) h' (by linarith [(abs_lt.1 hs).1]), neg_neg]

end Time

end Canon.Smoothing
