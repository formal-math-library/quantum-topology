/-
A circle that tilts from a vertical plane to a horizontal plane: a family of tangles.
-/
import Canon.Lemmas.TangleSkeleton.Connected
import Canon.Lemmas.TangleSkeleton.Figure

/-!
# A tilting circle

The curves `t ↦ (1 - cos t / 2, -l sin t / 2, 1 + (1 - l) sin t / 2)` are ellipses in the box of
width `4` and height `2`: for `l = 0` an ellipse in the vertical plane `y = 0`, for `l = 1` a
round circle in the horizontal plane `z = 1`.  They form a smooth family of tangles with one
circle that joins the two.

## Main definitions

* `Tangle.tiltCurve`: the curves.
* `Tangle.tiltedCircle`: the tangle of the curve with `l = Real.smoothTransition u`.

## Main statements

* `Tangle.contDiff_tiltedCircle`: the family is smooth.
* `Tangle.orientedImage_tiltedCircle`: the oriented image of a tangle of the family.
* `Tangle.tiltCurve_zero`: for `l = 0` the curve is the ellipse
  `t ↦ (1 - cos t / 2, 0, 1 + sin t / 2)`.
* `Tangle.orientedImage_tiltedCircle_one`: the last tangle of the family has the oriented image
  of the round circle `Tangle.unlinkFirst`.
-/

open Set Function
open scoped ContDiff Manifold

noncomputable section

namespace Tangle

/-- The unit tangent of a curve run from another starting point. -/
theorem unitTangent_comp_add_const (f : ℝ → EuclideanSpace ℝ (Fin 3)) (a s : ℝ) :
    unitTangent (fun t => f (t + a)) s = unitTangent f (s + a) := by
  rw [unitTangent, unitTangent, deriv_comp_add_const]

/-- A curve run from another starting point has the same points and unit tangents. -/
theorem range_unitTangent_comp_add_const (f : ℝ → EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    range (unitTangent fun t => f (t + a)) = range (unitTangent f) := by
  rw [funext (unitTangent_comp_add_const f a)]
  exact (Equiv.addRight a).surjective.range_comp (unitTangent f)

/-- The ellipse `t ↦ (1 - cos t / 2, -l sin t / 2, 1 + (1 - l) sin t / 2)`. -/
def tiltCurve (l t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 - Real.cos t / 2, -(l * Real.sin t) / 2, 1 + (1 - l) * Real.sin t / 2]

/-- For `l = 0` the curve is an ellipse in the plane `y = 0`. -/
theorem tiltCurve_zero :
    tiltCurve 0 = fun t => !₂[1 - Real.cos t / 2, 0, 1 + Real.sin t / 2] := by
  funext t
  simp [tiltCurve]

/-- The curves depend smoothly on the parameter and on the point. -/
theorem contDiff_tiltCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l t : E → ℝ}
    (hl : ContDiff ℝ ∞ l) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun p => tiltCurve (l p) (t p) :=
  contDiff_vec3 (contDiff_const.sub ((Real.contDiff_cos.comp ht).div_const 2))
    ((hl.mul (Real.contDiff_sin.comp ht)).neg.div_const 2)
    (contDiff_const.add (((contDiff_const.sub hl).mul (Real.contDiff_sin.comp ht)).div_const 2))

/-- The velocity of the curves. -/
theorem hasDerivAt_tiltCurve (l t : ℝ) :
    HasDerivAt (tiltCurve l)
      !₂[Real.sin t / 2, -(l * Real.cos t) / 2, (1 - l) * Real.cos t / 2] t :=
  EuclideanSurface.hasDerivAt_vec3
    ((((Real.hasDerivAt_cos t).div_const 2).const_sub 1).congr_deriv (by ring))
    (((Real.hasDerivAt_sin t).const_mul l).neg.div_const 2)
    ((((Real.hasDerivAt_sin t).const_mul (1 - l)).div_const 2).const_add 1)

/-- The curves `tiltCurve l` have the period `2 * π`. -/
theorem periodic_tiltCurve (l : ℝ) : Periodic (tiltCurve l) (2 * Real.pi) := fun t => by
  simp [tiltCurve]

/-- The velocity of the curves vanishes nowhere. -/
theorem deriv_tiltCurve_ne_zero (l t : ℝ) : deriv (tiltCurve l) t ≠ 0 := by
  rw [(hasDerivAt_tiltCurve l t).deriv]
  intro h0
  have e0 : Real.sin t / 2 = 0 := congrArg (· 0) h0
  have e1 : -(l * Real.cos t) / 2 = 0 := congrArg (· 1) h0
  have e2 : (1 - l) * Real.cos t / 2 = 0 := congrArg (· 2) h0
  have hs : Real.sin t = 0 := by linarith
  have hc : Real.cos t = 0 := by
    have : Real.cos t = l * Real.cos t + (1 - l) * Real.cos t := by ring
    linarith
  have := Real.sin_sq_add_cos_sq t
  rw [hs, hc] at this
  norm_num at this

/-- The curves are injective modulo their period. -/
theorem tiltCurve_injective (l : ℝ) {s t : ℝ} (h : tiltCurve l s = tiltCurve l t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have e0 : 1 - Real.cos s / 2 = 1 - Real.cos t / 2 := congrArg (· 0) h
  have e1 : -(l * Real.sin s) / 2 = -(l * Real.sin t) / 2 := congrArg (· 1) h
  have e2 : 1 + (1 - l) * Real.sin s / 2 = 1 + (1 - l) * Real.sin t / 2 := congrArg (· 2) h
  refine Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) ?_
  have h1 : Real.sin s = l * Real.sin s + (1 - l) * Real.sin s := by ring
  have h2 : Real.sin t = l * Real.sin t + (1 - l) * Real.sin t := by ring
  linarith

/-- For `l` in `[0, 1]` the curves lie in the open box of width `4` and height `2`. -/
theorem tiltCurve_mem {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    tiltCurve l t ∈ tangleBoxInterior 4 2 := by
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  have hs : |Real.sin t| ≤ 1 := abs_le.2 ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩
  have hy : |l * Real.sin t| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.2 ⟨by linarith [hl.1], hl.2⟩) (abs_nonneg _) hs
  have hz : |(1 - l) * Real.sin t| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.2 ⟨by linarith [hl.2], by linarith [hl.1]⟩) (abs_nonneg _) hs
  have hy' := abs_le.1 hy
  have hz' := abs_le.1 hz
  show 1 - Real.cos t / 2 ∈ Ioo (0 : ℝ) 4 ∧ -(l * Real.sin t) / 2 ∈ Ioo (-1 : ℝ) 1 ∧
    1 + (1 - l) * Real.sin t / 2 ∈ Ioo (0 : ℝ) 2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The knot of the curve with `l = Real.smoothTransition u`. -/
def tiltLink (u : ℝ) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => tiltCurve (Real.smoothTransition u))
    (fun _ => contDiff_tiltCurve contDiff_const contDiff_id) (fun _ => periodic_tiltCurve _)
    (fun _ t => deriv_tiltCurve_ne_zero _ t)
    (fun _ _ _ _ h => ⟨Subsingleton.elim _ _, tiltCurve_injective _ h⟩)

/-- The knot `tiltLink u` is the curve `tiltCurve (Real.smoothTransition u)`. -/
theorem tiltLink_apply (u : ℝ) (i : Fin 1) (t : ℝ) :
    tiltLink u i t = tiltCurve (Real.smoothTransition u) t :=
  rfl

/-- The knot `tiltLink u` lies in the open box of width `4` and height `2`. -/
theorem tiltLink_mem (u : ℝ) (i : Fin 1) (t : ℝ) : tiltLink u i t ∈ tangleBoxInterior 4 2 := by
  rw [tiltLink_apply]
  exact tiltCurve_mem ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩ t

/-- The tangle of one circle, the curve with `l = Real.smoothTransition u`, in the box of width
`4` and height `2`: for `u = 0` an ellipse in the plane `y = 0`, for `u = 1` a round circle in
the plane `z = 1`. -/
def tiltedCircle (u : ℝ) : Tangle (TangleSkeleton.ofCircles 1) :=
  ofLink 4 2 (by norm_num) (by norm_num) (tiltLink u) (tiltLink_mem u)

/-- A union of one set. -/
theorem iUnion_fin_one {α : Type*} (A : Fin 1 → Set α) : ⋃ i, A i = A 0 := by
  ext q
  simp only [mem_iUnion, Fin.exists_fin_one]

/-- The circle of the tangle `tiltedCircle u` at the point `Circle.exp t` is the point `tiltCurve
(Real.smoothTransition u) t`. -/
theorem tiltedCircle_circ_exp (u : ℝ) (i : Fin 1) (t : ℝ) :
    (tiltedCircle u).circ i (Circle.exp t) = tiltCurve (Real.smoothTransition u) t :=
  (tiltLink u).apply_arg_exp i t

/-- The family of the tilted circles is smooth. -/
theorem contDiff_tiltedCircle (i : Fin 1) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (tiltedCircle p.1).circ i (Circle.exp p.2) := by
  rw [funext fun p : ℝ × ℝ => tiltedCircle_circ_exp p.1 i p.2]
  exact contDiff_tiltCurve (Real.smoothTransition.contDiff.comp contDiff_fst) contDiff_snd

/-- The oriented image of a tilted circle: the points of its curve with their unit tangents. -/
theorem orientedImage_tiltedCircle (u : ℝ) :
    (tiltedCircle u).orientedImage = range (unitTangent (tiltCurve (Real.smoothTransition u))) := by
  exact (orientedImage_ofLink _ _ _ _ _ _).trans (iUnion_fin_one _)

/-- The last tilted circle has the oriented image of the round circle `Tangle.unlinkFirst`: it
is this circle, run from the opposite point. -/
theorem orientedImage_tiltedCircle_one :
    (tiltedCircle 1).orientedImage = unlinkFirst.orientedImage := by
  rw [orientedImage_tiltedCircle, unlinkFirst, orientedImage_ofLink, iUnion_fin_one,
    Real.smoothTransition.one]
  have e : tiltCurve 1 = fun t =>
      (Knot.unlink 1).homothety (1 / 2) (by norm_num) !₂[1, 0, 1] 0 (t + Real.pi) := by
    funext t
    ext k
    fin_cases k <;> simp [tiltCurve, Knot.unlink, Knot.unlinkCurve] <;> ring
  rw [e, range_unitTangent_comp_add_const]

end Tangle
