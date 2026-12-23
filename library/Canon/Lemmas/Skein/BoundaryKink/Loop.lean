/-
The loop of the `A`-smoothing of the kink at the boundary of the half-plane is a trivial loop.
-/
import Canon.Lemmas.Skein.BoundaryKink.Defs
import Canon.Lemmas.Skein.ReturnArcValue

/-!
# The loop of the smoothed kink is a trivial loop

In the plane with the coordinates `(log x₀, x₁)` the loop of the `A`-smoothing of the kink
(`Skein.BoundaryKink.loopCurve`) is a polar graph around the origin: its point of parameter `s`
lies in the direction of the angle `2 π s`, at the distance `exp (-π / 32 * smoothAbs (zag b))`
with `b = 32 - 64 s`.  A polar graph with a smooth positive radius function of period `1` is an
embedded closed curve in the open half-plane (`Skein.BoundaryKink.polarCurve`), and the polar
graphs whose radius functions are the means of the radius of the loop and of the constant `3/2`
join the loop to the image of the circle of radius `3/2` under the chart `(u, v) ↦ (exp u, v)`.
The vertical ribbons over them, with the heights scaled down to `0`, form an isotopy from the
loop to the standard annulus turned upright, which is isotopic to the flat loop.  So the loop
has the value `-(q² + q⁻²)` of a trivial loop in the stated skein module of the half-plane.

## Main statements

* `Skein.BoundaryKink.isBandFamily_polarCurve`: vertical ribbons over polar graphs.
* `Skein.BoundaryKink.isBandFamily_loopBand`: the loop of the `A`-smoothing is a closed band.
* `Skein.BoundaryKink.mk_loopTangle`: its value in the stated skein module.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.BoundaryKink

open HalfPlaneBand

/-! ### Polar graphs in the open half-plane -/

/-- The closed curve of the open half-plane which, in the plane with the coordinates
`(log x₀, x₁)`, is the polar graph of the radius function `ρ`: the point of parameter `s` lies in
the direction of the angle `2 π s` at the distance `ρ s` from the origin. -/
def polarCurve (ρ : ℝ → ℝ) (s : ℝ) : EuclideanHalfSpace 2 :=
  pt (exp (ρ s * cos (2 * π * s))) (ρ s * sin (2 * π * s))

section Polar

variable {ρ : ℝ → ℝ}

/-- The first coordinate of a point of a polar graph. -/
theorem polarCurve_val_zero (ρ : ℝ → ℝ) (s : ℝ) :
    (polarCurve ρ s).val 0 = exp (ρ s * cos (2 * π * s)) := by
  rw [polarCurve, pt_val_zero, max_eq_left (exp_pos _).le]

/-- The second coordinate of a point of a polar graph. -/
theorem polarCurve_val_one (ρ : ℝ → ℝ) (s : ℝ) :
    (polarCurve ρ s).val 1 = ρ s * sin (2 * π * s) := by
  rw [polarCurve, pt_val_one]

/-- The polar graph of a smooth radius function is a smooth curve of the half-plane. -/
theorem contMDiff_polarCurve (hρ : ContDiff ℝ ∞ ρ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (polarCurve ρ) := by
  have hx : ContDiff ℝ ∞ (fun s : ℝ => exp (ρ s * cos (2 * π * s))) := by fun_prop
  have hy : ContDiff ℝ ∞ (fun s : ℝ => ρ s * sin (2 * π * s)) := by fun_prop
  rw [← contMDiffOn_univ]
  exact contMDiffOn_pt hx.contDiffOn hy.contDiffOn fun s _ => (exp_pos _).le

/-- The polar graph of a radius function of period `1` has the period `1`. -/
theorem periodic_polarCurve (hper : Function.Periodic ρ 1) :
    Function.Periodic (polarCurve ρ) 1 := by
  intro s
  have e : 2 * π * (s + 1) = 2 * π * s + 2 * π := by ring
  rw [polarCurve, polarCurve, hper s, e, cos_add_two_pi, sin_add_two_pi]

/-- The derivative of the polar graph of a smooth positive radius function vanishes nowhere. -/
theorem mfderiv_polarCurve_ne_zero (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ s, 0 < ρ s) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (polarCurve ρ) s ≠ 0 := by
  rw [← mfderivWithin_univ]
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (polarCurve ρ) univ s :=
    (((contMDiff_polarCurve hρ).mdifferentiable (by simp)) s).mdifferentiableWithinAt
  have hu : UniqueDiffWithinAt ℝ (univ : Set ℝ) s := uniqueDiffWithinAt_univ
  have hθ : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  have hρd : HasDerivAt ρ (deriv ρ s) s := ((hρ.differentiable (by simp)) s).hasDerivAt
  have hY := hρd.mul hθ.sin
  have hC := hρd.mul hθ.cos
  have key : 2 * π * ρ s =
      (deriv ρ s * sin (2 * π * s) + ρ s * (cos (2 * π * s) * (2 * π))) * cos (2 * π * s) -
        (deriv ρ s * cos (2 * π * s) + ρ s * (-sin (2 * π * s) * (2 * π))) * sin (2 * π * s) := by
    have h1 := sin_sq_add_cos_sq (2 * π * s)
    linear_combination (-(2 * π * ρ s)) * h1
  have hne : 2 * π * ρ s ≠ 0 := mul_ne_zero (by positivity) (hpos s).ne'
  by_cases h0 : deriv ρ s * sin (2 * π * s) + ρ s * (cos (2 * π * s) * (2 * π)) = 0
  · have hC0 : deriv ρ s * cos (2 * π * s) + ρ s * (-sin (2 * π * s) * (2 * π)) ≠ 0 := by
      intro hC0
      rw [h0, hC0, zero_mul, zero_mul, sub_zero] at key
      exact hne key
    have e : (fun y : EuclideanHalfSpace 2 => y.val 0) ∘ polarCurve ρ =
        fun u => exp (ρ u * cos (2 * π * u)) :=
      funext fun u => polarCurve_val_zero ρ u
    have hder : HasDerivWithinAt ((fun y : EuclideanHalfSpace 2 => y.val 0) ∘ polarCurve ρ)
        (exp (ρ s * cos (2 * π * s)) *
          (deriv ρ s * cos (2 * π * s) + ρ s * (-sin (2 * π * s) * (2 * π)))) univ s :=
      (hC.exp.hasDerivWithinAt (s := univ)).congr (fun u _ => congrFun e u) (congrFun e s)
    exact Manifold.mfderivWithin_ne_zero_of_comp (Manifold.mdifferentiableAt_halfSpace_coord 0 _)
      hd hu hder (mul_ne_zero (exp_pos _).ne' hC0)
  · have e : (fun y : EuclideanHalfSpace 2 => y.val 1) ∘ polarCurve ρ =
        fun u => ρ u * sin (2 * π * u) :=
      funext fun u => polarCurve_val_one ρ u
    have hder : HasDerivWithinAt ((fun y : EuclideanHalfSpace 2 => y.val 1) ∘ polarCurve ρ)
        (deriv ρ s * sin (2 * π * s) + ρ s * (cos (2 * π * s) * (2 * π))) univ s :=
      (hY.hasDerivWithinAt (s := univ)).congr (fun u _ => congrFun e u) (congrFun e s)
    exact Manifold.mfderivWithin_ne_zero_of_comp (Manifold.mdifferentiableAt_halfSpace_coord 1 _)
      hd hu hder h0

/-- The polar graph of a positive radius function is run through once in each period. -/
theorem exists_int_of_polarCurve_eq (hpos : ∀ s, 0 < ρ s) {s s' : ℝ}
    (e : polarCurve ρ s = polarCurve ρ s') : ∃ k : ℤ, s' = s + k := by
  have e0 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 0) e
  have e1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
  simp only [polarCurve_val_zero, polarCurve_val_one] at e0 e1
  have e0' : ρ s * cos (2 * π * s) = ρ s' * cos (2 * π * s') := exp_injective e0
  have hsq : ρ s ^ 2 = ρ s' ^ 2 := by
    have h1 := sin_sq_add_cos_sq (2 * π * s)
    have h2 := sin_sq_add_cos_sq (2 * π * s')
    calc ρ s ^ 2 = (ρ s * cos (2 * π * s)) ^ 2 + (ρ s * sin (2 * π * s)) ^ 2 := by
          linear_combination (-(ρ s ^ 2)) * h1
      _ = (ρ s' * cos (2 * π * s')) ^ 2 + (ρ s' * sin (2 * π * s')) ^ 2 := by rw [e0', e1]
      _ = ρ s' ^ 2 := by linear_combination (ρ s' ^ 2) * h2
  have hρ : ρ s = ρ s' := (sq_eq_sq₀ (hpos s).le (hpos s').le).1 hsq
  rw [hρ] at e0' e1
  have hc : cos (2 * π * s) = cos (2 * π * s') := mul_left_cancel₀ (hpos s').ne' e0'
  have hs : sin (2 * π * s) = sin (2 * π * s') := mul_left_cancel₀ (hpos s').ne' e1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  refine ⟨-k, ?_⟩
  have hpi : (2 : ℝ) * π ≠ 0 := by positivity
  have h2 : 2 * π * (s - s') = 2 * π * k := by linarith
  have h3 := mul_left_cancel₀ hpi h2
  push_cast
  linarith

/-- A polar graph runs in the interior of the half-plane. -/
theorem isInteriorPoint_polarCurve (ρ : ℝ → ℝ) (s : ℝ) :
    (𝓡∂ 2).IsInteriorPoint (polarCurve ρ s) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have h0 := (Manifold.mem_boundary_euclideanHalfSpace_iff (polarCurve ρ s)).1 hb
  rw [polarCurve_val_zero] at h0
  exact (exp_pos _).ne' h0

/-- The vertical ribbon of half-width `r > 0` over the polar graph of a smooth positive radius
function of period `1`, at heights given by a smooth function of period `1`, is a family of one
closed band. -/
theorem isBandFamily_polarCurve (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ s, 0 < ρ s)
    (hper : Function.Periodic ρ 1) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hhp : Function.Periodic h 1) {r : ℝ} (hr : 0 < r) :
    IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand (polarCurve ρ) h r) :=
  isBandFamily_verticalBand_fin_one hr (contMDiff_polarCurve hρ) hh (periodic_polarCurve hper)
    hhp (mfderiv_polarCurve_ne_zero hρ hpos)
    (fun _ _ e => Or.inl (exists_int_of_polarCurve_eq hpos e)) (isInteriorPoint_polarCurve ρ)

end Polar

/-- The curve with the weight `1` of `Skein.morphCurve` is the polar graph of the constant radius
`3/2`. -/
theorem morphCurve_one : morphCurve 1 = polarCurve fun _ => 3 / 2 := by
  funext s
  simp only [morphCurve, morphX, morphW, polarCurve, sub_self, zero_mul, one_mul, zero_add]
  rw [mul_comm (sin _)]

/-! ### The loop of the `A`-smoothing -/

/-- The radius of the loop of the `A`-smoothing in the direction of the angle `2 π s`. -/
def loopRadius (s : ℝ) : ℝ :=
  exp (-(π / 32 * smoothAbs (zag (32 - 64 * s))))

/-- The loop of the `A`-smoothing is the polar graph of its radius. -/
theorem loopCurve_eq : loopCurve = polarCurve loopRadius := by
  funext s
  have e : π / 32 * (32 - 64 * s) = π - 2 * π * s := by ring
  rw [loopCurve, cyl, cylX, cylY, polarCurve, loopRadius, e, cos_pi_sub, sin_pi_sub, mul_neg,
    neg_neg]

/-- The radius of the loop is smooth. -/
theorem contDiff_loopRadius : ContDiff ℝ ∞ loopRadius := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => smoothAbs (zag (32 - 64 * s))) :=
    contDiff_smoothAbs.comp (contDiff_zag.comp (by fun_prop))
  unfold loopRadius
  fun_prop

/-- The radius of the loop is positive. -/
theorem loopRadius_pos (s : ℝ) : 0 < loopRadius s :=
  exp_pos _

/-- The function `s ↦ smoothAbs (zag (32 - 64 s))` has the period `1`. -/
theorem smoothAbs_zag_add_one (s : ℝ) :
    smoothAbs (zag (32 - 64 * (s + 1))) = smoothAbs (zag (32 - 64 * s)) := by
  have e : 32 - 64 * s = (32 - 64 * (s + 1)) + 64 := by ring
  rw [e, zag_add, smoothAbs_neg]

/-- The radius of the loop has the period `1`. -/
theorem periodic_loopRadius : Function.Periodic loopRadius 1 := fun s => by
  rw [loopRadius, loopRadius, smoothAbs_zag_add_one]

/-- The height of the loop is smooth. -/
theorem contDiff_loopHeight : ContDiff ℝ ∞ loopHeight :=
  (contDiff_smoothAbs.comp (contDiff_zag.comp (by fun_prop))).neg

/-- The height of the loop has the period `1`. -/
theorem periodic_loopHeight : Function.Periodic loopHeight 1 := fun s => by
  rw [loopHeight, loopHeight, smoothAbs_zag_add_one]

/-- (L1) The loop of the `A`-smoothing is a closed band. -/
theorem isBandFamily_loopBand :
    IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => verticalBand loopCurve loopHeight (1 / 4)) := by
  rw [loopCurve_eq]
  exact isBandFamily_polarCurve contDiff_loopRadius loopRadius_pos periodic_loopRadius
    contDiff_loopHeight periodic_loopHeight (by norm_num)

/-! ### The isotopy to the round loop -/

/-- The ribbons over the polar graphs whose radius is the mean of the radius of the loop and of
`3/2` with the weight `smoothTransition u`, with heights going to `0` and half-widths going from
`1/4` to `1/2`, depend smoothly on `u` and on the point of the band. -/
theorem contMDiff_loopFamily :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ × ℝ =>
      verticalBand
        (polarCurve fun s => (1 - smoothTransition p.1) * loopRadius s +
          smoothTransition p.1 * (3 / 2))
        (fun s => (1 - smoothTransition p.1) * loopHeight s)
        ((1 - smoothTransition p.1) * (1 / 4) + smoothTransition p.1 * (1 / 2)) p.2) := by
  have hσ : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => smoothTransition p.1) :=
    smoothTransition.contDiff.comp contDiff_fst
  have hR : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => loopRadius p.2.1) :=
    contDiff_loopRadius.comp (contDiff_fst.comp contDiff_snd)
  have hH : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => loopHeight p.2.1) :=
    contDiff_loopHeight.comp (contDiff_fst.comp contDiff_snd)
  have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      exp (((1 - smoothTransition p.1) * loopRadius p.2.1 + smoothTransition p.1 * (3 / 2)) *
        cos (2 * π * p.2.1))) := by
    fun_prop
  have hy : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      ((1 - smoothTransition p.1) * loopRadius p.2.1 + smoothTransition p.1 * (3 / 2)) *
        sin (2 * π * p.2.1)) := by
    fun_prop
  have hz : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (1 - smoothTransition p.1) * loopHeight p.2.1 +
      ((1 - smoothTransition p.1) * (1 / 4) + smoothTransition p.1 * (1 / 2)) * p.2.2) := by
    fun_prop
  rw [← contMDiffOn_univ]
  exact contMDiffOn_band hx.contDiffOn hy.contDiffOn hz.contDiffOn fun p _ => (exp_pos _).le

variable {L : Type*}

/-- The loop of the `A`-smoothing is isotopic to the image under the coordinate ball of the
standard annulus turned upright. -/
theorem isotopic_loopTangle_tiltedBand :
    (linkTangle ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L isBandFamily_loopBand).IsotopicB
      (linkTangle ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L
        (isBandFamily_halfPlaneBall_tiltedBand (π / 2))) := by
  have hmem : ∀ u : ℝ, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hr : ∀ u : ℝ, 0 < (1 - smoothTransition u) * (1 / 4) + smoothTransition u * (1 / 2) :=
    fun u => mean_pos (hmem u) (by norm_num) (by norm_num)
  have hρ : ∀ u : ℝ, ContDiff ℝ ∞ (fun s : ℝ =>
      (1 - smoothTransition u) * loopRadius s + smoothTransition u * (3 / 2)) := fun u =>
    (contDiff_const.mul contDiff_loopRadius).add contDiff_const
  have hpos : ∀ u s : ℝ,
      0 < (1 - smoothTransition u) * loopRadius s + smoothTransition u * (3 / 2) := fun u s =>
    mean_pos (hmem u) (loopRadius_pos s) (by norm_num)
  have hper : ∀ u : ℝ, Function.Periodic (fun s : ℝ =>
      (1 - smoothTransition u) * loopRadius s + smoothTransition u * (3 / 2)) 1 := fun u s => by
    simp only [periodic_loopRadius s]
  have hh : ∀ u : ℝ, ContDiff ℝ ∞ (fun s : ℝ => (1 - smoothTransition u) * loopHeight s) :=
    fun u => contDiff_const.mul contDiff_loopHeight
  have hhp : ∀ u : ℝ, Function.Periodic (fun s : ℝ => (1 - smoothTransition u) * loopHeight s)
      1 := fun u s => by
    simp only [periodic_loopHeight s]
  refine ⟨1, 0, fun u _ => verticalBand
      (polarCurve fun s => (1 - smoothTransition u) * loopRadius s + smoothTransition u * (3 / 2))
      (fun s => (1 - smoothTransition u) * loopHeight s)
      ((1 - smoothTransition u) * (1 / 4) + smoothTransition u * (1 / 2)),
    fun _ j => j.elim0, fun j => j.elim0, ⟨fun _ => contMDiff_loopFamily, fun j => j.elim0⟩,
    fun u _ => isTangleParam_of_isBandFamily
      (isBandFamily_polarCurve (hρ u) (hpos u) (hper u) (hh u) (hhp u) (hr u)) _, ?_, ?_⟩
  · refine Prod.ext ?_ (funext fun l => ?_)
    · change bandSet _ = bandSystemSet _ _
      rw [bandSystemSet_fin_zero_right]
      simp only [smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [loopCurve_eq]
    · change (∅ : Set (EuclideanHalfSpace 2 × ℝ)) = bandEnds _ _ l
      rw [bandEnds_fin_zero]
  · refine Prod.ext ?_ (funext fun l => ?_)
    · change bandSet (fun (_ : Fin 1) (p : ℝ × ℝ) => halfPlaneBall (tiltedBand (π / 2) p)) =
        bandSystemSet _ _
      rw [bandSystemSet_fin_zero_right]
      simp only [smoothTransition.one, sub_self, zero_mul, one_mul, zero_add]
      rw [← morphCurve_one, verticalBand_morphCurve_one]
    · change (∅ : Set (EuclideanHalfSpace 2 × ℝ)) = bandEnds _ _ l
      rw [bandEnds_fin_zero]

/-- (L2) It is a trivial loop: same value as `Skein.StatedSkein.mk_exchangeLoop`. -/
theorem mk_loopTangle (R : Type*) [CommRing R] (r : Rˣ) :
    StatedSkein.mk halfPlaneOrientation R r
        (linkTangle ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ isBandFamily_loopBand) =
      -((((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
        (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) •
          StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ)) := by
  rw [StatedSkein.mk_eq_of_isotopic isotopic_loopTangle_tiltedBand,
    StatedSkein.mk_eq_of_isotopic (isotopic_linkTangle_tiltedBand _ 0)]
  exact StatedSkein.mk_loop isTrivialLoopUnion_flatLoop

end Skein.BoundaryKink
