/-
The pieces of the strands of the corner model, seen from above.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ArcWindow
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerDips
import Canon.Lemmas.Skein.ChebyshevFrobenius.PlanDet

/-!
# The pieces of the strands of the corner model, seen from above

After the smoothing of the new crossing of the corner model
(`Canon.Lemmas.Skein.ChebyshevFrobenius.CornerModel`) every strand of the picture is put together
from three kinds of pieces: the finger `Skein.KCF.cornerFinger`, the sag `Skein.KCF.cornerSag`,
and the bands of the smoothings, which are strips `Skein.KauffmanSphere.smoothingStrip` of the
plane, either in the coordinates of the cube or carried into the ball of the new crossing by
`Skein.KCF.cornerCross`.  This file gives, for each kind of piece, what a strand needs to know
of its plan: the plan is injective, its Jacobian determinant `Skein.KCF.planDet` is positive,
and the piece is an immersion.

## Main definitions and statements

* `Skein.KCF.cornerFinger_plan_inj`, `Skein.KCF.cornerSag_plan_inj`: the plans of the two dips
  are injective.
* `Skein.KCF.planDet_cornerFinger`, `Skein.KCF.planDet_cornerSag`: their plan determinants.
* `Skein.KCF.cornerArc`: the band of a smoothing of the new crossing, in the coordinates of the
  cube.
* `Skein.KCF.cornerArc_two_mem`, `Skein.KCF.cornerArc_of_le`, `Skein.KCF.cornerArc_of_ge`: its
  heights, and its two ends.
* `Skein.KCF.cornerArc_plan_inj`, `Skein.KCF.planDet_cornerArc`,
  `Skein.KCF.injective_fderiv_cornerArc`, `Skein.KCF.deriv_cornerArc_core_zero`,
  `Skein.KCF.deriv_cornerArc_core_one`: its plan.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-! ### The plans of the two dips -/

/-- The plan of the finger is injective. -/
theorem cornerFinger_plan_inj {q q' : ℝ × ℝ} (h0 : cornerFinger q 0 = cornerFinger q' 0)
    (h1 : cornerFinger q 1 = cornerFinger q' 1) : q = q' := by
  rw [cornerFinger_apply_zero, cornerFinger_apply_zero] at h0
  have e : q.1 = q'.1 := by linarith
  rw [cornerFinger_apply_one, cornerFinger_apply_one, e] at h1
  have hk := (cornerFingerScale_mem (cornerDip q'.1)).1
  have h2 : (1 / 80 + 79 / 80 * step (-(2 / 5)) (-(1 / 5)) (cornerDip q'.1)) *
      (q.2 / 4 - q'.2 / 4) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h | h
  · linarith
  · exact Prod.ext e (by linarith)

/-- The plan of the sag is injective. -/
theorem cornerSag_plan_inj {q q' : ℝ × ℝ} (h0 : cornerSag q 0 = cornerSag q' 0)
    (h1 : cornerSag q 1 = cornerSag q' 1) : q = q' := by
  rw [cornerSag_apply_one, cornerSag_apply_one] at h1
  have e : q.1 = q'.1 := by linarith
  rw [cornerSag_apply_zero, cornerSag_apply_zero, e] at h0
  have hk := (cornerSagScale_mem (cornerDip q'.1)).1
  have h2 : (1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) (cornerDip q'.1)) *
      (q.2 / 4 - q'.2 / 4) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h | h
  · linarith
  · exact Prod.ext e (by linarith)

/-- The plan determinant of the finger is the fortieth part of the half-width of its layer. -/
theorem planDet_cornerFinger (q : ℝ × ℝ) : planDet cornerFinger q =
    (1 / 80 + 79 / 80 * step (-(2 / 5)) (-(1 / 5)) (cornerDip q.1)) / 80 := by
  obtain ⟨t, s⟩ := q
  have hd : DifferentiableAt ℝ cornerFinger (t, s) :=
    contDiff_cornerFinger.differentiable (by simp) _
  rw [planDet, ← deriv_core_eq hd, (hasDerivAt_cornerFinger_zero t s).deriv,
    fderiv_cornerFinger_snd, fderiv_cornerFinger_snd]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
  ring

theorem planDet_cornerFinger_pos (q : ℝ × ℝ) : 0 < planDet cornerFinger q := by
  rw [planDet_cornerFinger]
  have := (cornerFingerScale_mem (cornerDip q.1)).1
  positivity

/-- The plan determinant of the sag is the fortieth part of the half-width of its layer. -/
theorem planDet_cornerSag (q : ℝ × ℝ) : planDet cornerSag q =
    (1 / 80 + 79 / 80 * step (-1) (-(1 / 2)) (cornerDip q.1)) / 80 := by
  obtain ⟨t, s⟩ := q
  have hd : DifferentiableAt ℝ cornerSag (t, s) :=
    contDiff_cornerSag.differentiable (by simp) _
  rw [planDet, ← deriv_core_eq hd (k := 1), (hasDerivAt_cornerSag_one t s).deriv,
    fderiv_cornerSag_snd, fderiv_cornerSag_snd]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_sub]
  ring

theorem planDet_cornerSag_pos (q : ℝ × ℝ) : 0 < planDet cornerSag q := by
  rw [planDet_cornerSag]
  have := (cornerSagScale_mem (cornerDip q.1)).1
  positivity

/-! ### The heights of the chart of the new crossing over the plane -/

/-- The chart of the new crossing carries the plane `z = 0` to the heights between the bottom of
the finger and the bottom of the sag. -/
theorem cornerHeight_mem {p : EuclideanSpace ℝ (Fin 3)} (h : p 2 = 0) :
    -(1 / 20) ≤ cornerHeight p ∧ cornerHeight p ≤ -(1 / 48) := by
  have hD := half_le_cornerDenom p
  have hg := cornerGap_nonneg p
  have h0 := hill_nonneg (p 0)
  have h1 := hill_nonneg (p 1)
  have hX0 : 0 ≤ (hill (p 0) - p 2 + cornerGap p) / (hill (p 0) + hill (p 1) + 2 * cornerGap p) :=
    div_nonneg (by rw [h]; linarith) (by linarith)
  have hX1 : (hill (p 0) - p 2 + cornerGap p) / (hill (p 0) + hill (p 1) + 2 * cornerGap p) ≤ 1 :=
    (div_le_one (by linarith)).2 (by rw [h]; linarith)
  rw [cornerHeight, mul_div_assoc]
  constructor <;> nlinarith

/-- Over the part of the plane `z = 0` which lies along the first axis, outside the square, the
chart of the new crossing has the height of the bottom of the sag. -/
theorem cornerHeight_of_one_le_abs_zero {p : EuclideanSpace ℝ (Fin 3)} (h : p 2 = 0)
    (h0 : 1 ≤ |p 0|) (h1 : |p 1| ≤ 1 / 2) : cornerHeight p = -(1 / 48) := by
  rw [cornerHeight, cornerGap_of_abs_one_le h1, hill_eq_zero_iff.2 h0, h]
  simp

/-- Over the part of the plane `z = 0` which lies along the second axis, outside the square, the
chart of the new crossing has the height of the bottom of the finger. -/
theorem cornerHeight_of_one_le_abs_one {p : EuclideanSpace ℝ (Fin 3)} (h : p 2 = 0)
    (h1 : 1 ≤ |p 1|) (h0 : |p 0| ≤ 1 / 2) : cornerHeight p = -(1 / 20) := by
  have hpos : 0 < hill (p 0) := hill_pos_iff.2 (by linarith)
  rw [cornerHeight, cornerGap_of_abs_zero_le h0, hill_eq_zero_iff.2 h1, h]
  simp only [sub_zero, add_zero, mul_zero]
  rw [mul_div_assoc, div_self hpos.ne']
  norm_num

/-! ### The bands of the smoothings of the new crossing -/

/-- The band of a smoothing of the new crossing of the corner model, in the coordinates of the
cube: the strip of the smoothing which enters the box along the direction `axis d` and leaves it
along the direction `axis d'`, carried by the chart of the new crossing. -/
def cornerArc (d d' : Fin 4) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cornerCross (smoothingStrip (axis d) (axis d') q)

theorem cornerArc_apply_zero (d d' : Fin 4) (q : ℝ × ℝ) :
    cornerArc d d' q 0 = -(14 / 5) - smoothingStrip (axis d) (axis d') q 1 / 80 :=
  cornerCross_apply_zero _

theorem cornerArc_apply_one (d d' : Fin 4) (q : ℝ × ℝ) :
    cornerArc d d' q 1 = -(14 / 5) + smoothingStrip (axis d) (axis d') q 0 / 80 :=
  cornerCross_apply_one _

theorem cornerArc_apply_two (d d' : Fin 4) (q : ℝ × ℝ) :
    cornerArc d d' q 2 = cornerHeight (smoothingStrip (axis d) (axis d') q) :=
  cornerCross_apply_two _

theorem contDiff_cornerArc (d d' : Fin 4) : ContDiff ℝ ∞ (cornerArc d d') := by
  have hS := contDiff_smoothingStrip (axis d) (axis d')
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.sub ((contDiff_euclidean.1 hS 1).div_const 80)
  · exact contDiff_const.add ((contDiff_euclidean.1 hS 0).div_const 80)
  · exact contDiff_cornerHeight.comp hS

/-- The heights of the band of a smoothing of the new crossing. -/
theorem cornerArc_two_mem (d d' : Fin 4) (q : ℝ × ℝ) :
    -(1 / 20) ≤ cornerArc d d' q 2 ∧ cornerArc d d' q 2 ≤ -(1 / 48) := by
  rw [cornerArc_apply_two]
  exact cornerHeight_mem (smoothingStrip_apply_two _ _ _)

/-- The entry end of the band of a smoothing of the new crossing. -/
theorem cornerArc_of_le {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {T t : ℝ}
    (hT : T + |t| / 4 ≤ -(5 / 4)) :
    cornerArc d d' (T, t) = cornerCross (flatEnd (axis d) (1 / 4 - T) (-t)) := by
  rw [cornerArc, smoothingStrip_of_le_wide h hT]

/-- The exit end of the band of a smoothing of the new crossing. -/
theorem cornerArc_of_ge {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {T t : ℝ}
    (hT : 5 / 4 ≤ T - |t| / 4) :
    cornerArc d d' (T, t) = cornerCross (flatEnd (axis d') (T + 1 / 4) t) := by
  rw [cornerArc, smoothingStrip_of_ge_wide h hT]

/-- The plan of the band of a smoothing of the new crossing is injective on the closed strip
`|t| ≤ 1`. -/
theorem cornerArc_plan_inj {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {q q' : ℝ × ℝ}
    (hq : |q.2| ≤ 1) (hq' : |q'.2| ≤ 1) (h0 : cornerArc d d' q 0 = cornerArc d d' q' 0)
    (h1 : cornerArc d d' q 1 = cornerArc d d' q' 1) : q = q' := by
  rw [cornerArc_apply_zero, cornerArc_apply_zero] at h0
  rw [cornerArc_apply_one, cornerArc_apply_one] at h1
  have he : smoothingStrip (axis d) (axis d') (q.1, q.2) =
      smoothingStrip (axis d) (axis d') (q'.1, q'.2) := by
    ext i
    fin_cases i
    · show smoothingStrip (axis d) (axis d') q 0 = smoothingStrip (axis d) (axis d') q' 0
      linarith
    · show smoothingStrip (axis d) (axis d') q 1 = smoothingStrip (axis d) (axis d') q' 1
      linarith
    · rfl
  obtain ⟨e1, e2⟩ := smoothingStrip_inj h hq hq' he
  exact Prod.ext e1 e2

/-- A coordinate of a strip which is an affine function of a coordinate of another strip has
the corresponding derivative. -/
private theorem fderiv_coord_of_affine {S Q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {q : ℝ × ℝ}
    (hS : DifferentiableAt ℝ S q) (hQ : DifferentiableAt ℝ Q q) (k j : Fin 3) (a c : ℝ)
    (h : ∀ p, Q p k = a + c * S p j) (v : ℝ × ℝ) :
    fderiv ℝ Q q v k = c * fderiv ℝ S q v j := by
  rw [fderiv_apply_coord hQ, fderiv_apply_coord hS]
  have hj : HasFDerivAt (fun p => S p j) (fderiv ℝ (fun p => S p j) q) q :=
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp q
      hS).hasFDerivAt
  rw [funext h, ((hj.const_mul c).const_add a).fderiv]
  rfl

theorem fderiv_cornerArc_zero (d d' : Fin 4) (q v : ℝ × ℝ) :
    fderiv ℝ (cornerArc d d') q v 0 =
      -(1 / 80) * fderiv ℝ (smoothingStrip (axis d) (axis d')) q v 1 :=
  fderiv_coord_of_affine ((contDiff_smoothingStrip _ _).differentiable (by simp) q)
    ((contDiff_cornerArc d d').differentiable (by simp) q) 0 1 (-(14 / 5)) (-(1 / 80))
    (fun p => by rw [cornerArc_apply_zero]; ring) v

theorem fderiv_cornerArc_one (d d' : Fin 4) (q v : ℝ × ℝ) :
    fderiv ℝ (cornerArc d d') q v 1 =
      1 / 80 * fderiv ℝ (smoothingStrip (axis d) (axis d')) q v 0 :=
  fderiv_coord_of_affine ((contDiff_smoothingStrip _ _).differentiable (by simp) q)
    ((contDiff_cornerArc d d').differentiable (by simp) q) 1 0 (-(14 / 5)) (1 / 80)
    (fun p => by rw [cornerArc_apply_one]; ring) v

/-- The velocity of a lengthwise line of the band of a smoothing of the new crossing. -/
theorem deriv_cornerArc_core_zero (d d' : Fin 4) (T s : ℝ) :
    deriv (fun τ => cornerArc d d' (τ, s) 0) T =
      -(1 / 80) * deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, s) 1) T := by
  rw [deriv_core_eq ((contDiff_cornerArc d d').differentiable (by simp) _), fderiv_cornerArc_zero,
    deriv_core_eq ((contDiff_smoothingStrip _ _).differentiable (by simp) _)]

theorem deriv_cornerArc_core_one (d d' : Fin 4) (T s : ℝ) :
    deriv (fun τ => cornerArc d d' (τ, s) 1) T =
      1 / 80 * deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, s) 0) T := by
  rw [deriv_core_eq ((contDiff_cornerArc d d').differentiable (by simp) _), fderiv_cornerArc_one,
    deriv_core_eq ((contDiff_smoothingStrip _ _).differentiable (by simp) _)]

/-- The plan determinant of the band of a smoothing of the new crossing: that of the strip of
the smoothing, divided by the square of the scale of the chart. -/
theorem planDet_cornerArc (d d' : Fin 4) (q : ℝ × ℝ) :
    planDet (cornerArc d d') q = planDet (smoothingStrip (axis d) (axis d')) q / 6400 := by
  rw [planDet, planDet, fderiv_cornerArc_zero, fderiv_cornerArc_zero, fderiv_cornerArc_one,
    fderiv_cornerArc_one]
  ring

/-- The band of a smoothing of the new crossing is an immersion on the closed strip
`|t| ≤ 1`. -/
theorem injective_fderiv_cornerArc {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {T t : ℝ}
    (ht : |t| ≤ 1) : Function.Injective (fderiv ℝ (cornerArc d d') (T, t)) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have e0 := fderiv_cornerArc_zero d d' (T, t) w
  have e1 := fderiv_cornerArc_one d d' (T, t) w
  rw [hw] at e0 e1
  have e0' : (0 : ℝ) = -(1 / 80) * fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, t) w 1 := e0
  have e1' : (0 : ℝ) = 1 / 80 * fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, t) w 0 := e1
  exact smoothingStrip_fderiv_plan_inj h (T := T) ht (by linarith) (by linarith)

end Skein.KCF
