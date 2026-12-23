/-
The frame loop of the figure-eight knot diagram of the thickened Euclidean plane.
-/
import Canon.Lemmas.Skein.ThickenedPlaneFrames
import Canon.Lemmas.Skein.VerticalTangle

/-!
# The frame loop of the lifted figure-eight curve

The figure-eight curve `t ↦ (sin 2πt, sin 4πt)` of the Euclidean plane, lifted to the heights
`cos 2πt`, is a knot of the thickened plane whose projection has one double point.  With its
vertical framing it is a band, and its frame loop can be contracted to a constant loop: the
velocity of the curve never points straight up, so it can be turned to the downward vector while
the curve shrinks to a point.  Hence every spin structure of the thickened plane takes the value
`1` on this frame loop: its lift closes up.

## Main definitions and results

* `Skein.ThickenedPlane.eightCurve`: the figure-eight curve of the Euclidean plane.
* `Skein.ThickenedPlane.isBandFamily_eightBand`: its vertical band is a family of one band.
* `Skein.ThickenedPlane.eightFrameLoop`, `Skein.ThickenedPlane.isBandFrameLoop_eightFrameLoop`:
  a frame loop of this band.
* `Skein.ThickenedPlane.spinStructure_eightFrameLoop`: every spin structure takes the value `1`
  on it.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Skein

namespace ThickenedPlane

open Manifold FundamentalGroup

/-- The differential at a point of the core of a vertical band of the thickened plane, for a
curve with velocity `V` and a height with derivative `W` at the parameter `t`: the vector
`(w₁, w₂)` goes to `(w₁ V, W w₁ + r w₂)`. -/
theorem mfderiv_verticalBand_of_hasDerivAt {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {h : ℝ → ℝ}
    {V : EuclideanSpace ℝ (Fin 2)} {W : ℝ} (r : ℝ) {t : ℝ} (hγ : HasDerivAt γ V t)
    (hh : HasDerivAt h W t) (w : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (verticalBand γ h r) (t, 0) w =
      (w.1 • V, W * w.1 + r * w.2) := by
  have hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ t := hγ.differentiableAt.mdifferentiableAt
  have h1 := mfderiv_verticalBand (I := 𝓡 2) (γ := γ) (h := h) r (p := (t, 0)) hγ'
    hh.differentiableAt
  rw [h1]
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t w.1 = w.1 • V := by
    rw [mfderiv_eq_fderiv, hγ.hasFDerivAt.fderiv]
    rfl
  refine Prod.ext h2 ?_
  change deriv h t * w.1 + r * w.2 = W * w.1 + r * w.2
  rw [hh.deriv]

/-! ### The figure-eight curve -/

/-- The figure-eight curve `t ↦ (sin 2πt, sin 4πt)` of the Euclidean plane. -/
def eightCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sin (2 * Real.pi * t), Real.sin (4 * Real.pi * t)]

/-- The figure-eight curve is smooth. -/
theorem contDiff_eightCurve : ContDiff ℝ ∞ eightCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- The figure-eight curve of the Euclidean plane has the coordinates of the curve
`Skein.FigureEight.curve`. -/
theorem eightCurve_eq_iff {t t' : ℝ} :
    eightCurve t = eightCurve t' ↔ FigureEight.curve t = FigureEight.curve t' := by
  constructor
  · intro h
    have h0 : eightCurve t 0 = eightCurve t' 0 := by rw [h]
    have h1 : eightCurve t 1 = eightCurve t' 1 := by rw [h]
    exact Prod.ext h0 h1
  · intro h
    have h0 : Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * t') := congrArg Prod.fst h
    have h1 : Real.sin (4 * Real.pi * t) = Real.sin (4 * Real.pi * t') := congrArg Prod.snd h
    unfold eightCurve
    rw [h0, h1]

/-- The figure-eight curve has period `1`. -/
theorem periodic_eightCurve : Function.Periodic eightCurve 1 := fun t =>
  eightCurve_eq_iff.2 (FigureEight.periodic_curve t)

/-- The velocity of the figure-eight curve. -/
theorem hasDerivAt_eightCurve (t : ℝ) :
    HasDerivAt eightCurve !₂[Real.cos (2 * Real.pi * t) * (2 * Real.pi),
      Real.cos (4 * Real.pi * t) * (4 * Real.pi)] t := by
  have hd : DifferentiableAt ℝ eightCurve t := contDiff_eightCurve.differentiable (by simp) t
  have key : ∀ i : Fin 2, HasDerivAt (fun s : ℝ => eightCurve s i) (deriv eightCurve t i) t :=
    fun i => ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t hd.hasDerivAt)
  have h0 : HasDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * s))
      (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
    have := (hasDerivAt_id t).const_mul (2 * Real.pi)
    rw [mul_one] at this
    exact (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t this
  have h1 : HasDerivAt (fun s : ℝ => Real.sin (4 * Real.pi * s))
      (Real.cos (4 * Real.pi * t) * (4 * Real.pi)) t := by
    have := (hasDerivAt_id t).const_mul (4 * Real.pi)
    rw [mul_one] at this
    exact (Real.hasDerivAt_sin (4 * Real.pi * t)).comp t this
  have e0 : deriv eightCurve t 0 = Real.cos (2 * Real.pi * t) * (2 * Real.pi) :=
    (key 0).unique h0
  have e1 : deriv eightCurve t 1 = Real.cos (4 * Real.pi * t) * (4 * Real.pi) :=
    (key 1).unique h1
  have e : deriv eightCurve t = !₂[Real.cos (2 * Real.pi * t) * (2 * Real.pi),
      Real.cos (4 * Real.pi * t) * (4 * Real.pi)] := by
    ext k
    fin_cases k
    · exact e0
    · exact e1
  rw [← e]
  exact hd.hasDerivAt

/-- The figure-eight curve is an immersion. -/
theorem mfderiv_eightCurve_ne_zero (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) eightCurve t ≠ 0 := by
  rw [mfderiv_eq_fderiv]
  intro h0
  have h1 : deriv eightCurve t = 0 := by
    rw [← fderiv_apply_one_eq_deriv, h0]
    rfl
  rw [(hasDerivAt_eightCurve t).deriv] at h1
  have hpi := Real.pi_pos
  have e1 : Real.cos (2 * Real.pi * t) = 0 := by
    have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp) h1) 0
    simpa [hpi.ne'] using this
  have e2 : Real.cos (4 * Real.pi * t) = 0 := by
    have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp) h1) 1
    simpa [hpi.ne'] using this
  have e3 : 4 * Real.pi * t = 2 * (2 * Real.pi * t) := by ring
  rw [e3, Real.cos_two_mul, e1] at e2
  norm_num at e2

/-- **The lifted figure-eight is a band of the thickened Euclidean plane.**  The vertical band
of half-width `1 / 2` over the figure-eight curve, with the heights `cos 2πt`, is a family of one
band: an embedded annulus whose projection has a double point. -/
theorem isBandFamily_eightBand :
    IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => verticalBand eightCurve FigureEight.height (1 / 2)) :=
  isBandFamily_verticalBand_fin_one (by norm_num) contDiff_eightCurve.contMDiff
    FigureEight.contDiff_height periodic_eightCurve FigureEight.periodic_height
    mfderiv_eightCurve_ne_zero
    (fun _ _ e => FigureEight.curve_eq_imp (eightCurve_eq_iff.1 e))
    (fun _ => BoundarylessManifold.isInteriorPoint)

/-! ### The frame loop of the lifted figure-eight -/

/-- The derivative of the height function of the lifted figure-eight. -/
theorem hasDerivAt_height (t : ℝ) :
    HasDerivAt FigureEight.height (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t := by
  have := (hasDerivAt_id t).const_mul (2 * Real.pi)
  rw [mul_one] at this
  exact (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t this

/-- The horizontal part of the first vector of the frames that contract the frame loop of the
figure-eight: for `u = 0` it is the velocity of the figure-eight curve at the parameter of the
point `z` of the circle, and for `u = 1` it is the downward vector `(0, -1)`. -/
def eightVelocity (u : ℝ) (z : Circle) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 - u) * ((z : ℂ).re * (2 * Real.pi)),
    (1 - u) * ((2 * (z : ℂ).re ^ 2 - 1) * (4 * Real.pi)) - u]

/-- The velocity of the figure-eight curve never points straight up, so the vectors between it
and the downward vector do not vanish. -/
theorem eightVelocity_sq_pos {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (z : Circle) :
    0 < eightVelocity u z 0 ^ 2 + eightVelocity u z 1 ^ 2 := by
  have hpi := Real.pi_pos
  by_contra hne
  have h0 : eightVelocity u z 0 = 0 := by
    nlinarith [sq_nonneg (eightVelocity u z 0), sq_nonneg (eightVelocity u z 1)]
  have h1 : eightVelocity u z 1 = 0 := by
    nlinarith [sq_nonneg (eightVelocity u z 0), sq_nonneg (eightVelocity u z 1)]
  change (1 - u) * ((z : ℂ).re * (2 * Real.pi)) = 0 at h0
  change (1 - u) * ((2 * (z : ℂ).re ^ 2 - 1) * (4 * Real.pi)) - u = 0 at h1
  rcases eq_or_lt_of_le hu1 with rfl | hlt
  · norm_num at h1
  · have hre : (z : ℂ).re = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · linarith
      · exact (mul_eq_zero.1 h).resolve_right (by positivity)
    rw [hre] at h1
    nlinarith [mul_pos (sub_pos.2 hlt) hpi]

/-- The base points of the frames that contract the frame loop of the figure-eight: the point
of the lifted figure-eight curve for `u = 0`, shrunk to the origin for `u = 1`. -/
def eightPoint (u : ℝ) (z : Circle) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  ((1 - u) • !₂[(z : ℂ).im, 2 * (z : ℂ).im * (z : ℂ).re], (1 - u) * (z : ℂ).re)

/-- The three vectors of the frames that contract the frame loop of the figure-eight: for
`u = 0` the velocity of the lifted curve, the vertical vector of length `1 / 2`, and the
horizontal vector orthogonal to the curve on its right. -/
def eightVectors (u : ℝ) (z : Circle) : Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ :=
  ![(eightVelocity u z, (1 - u) * (-(z : ℂ).im * (2 * Real.pi))), (0, 1 / 2),
    (!₂[eightVelocity u z 1, -eightVelocity u z 0], 0)]

/-- The three vectors have positive determinant. -/
theorem det_eightVectors_pos {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (z : Circle) :
    0 < euclideanLineBasis.det (eightVectors u z) := by
  rw [euclideanLineBasis_det]
  have h := eightVelocity_sq_pos hu0 hu1 z
  simp only [eightVectors, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, PiLp.zero_apply, PiLp.toLp_apply]
  nlinarith

/-- The frames that contract the frame loop of the figure-eight, as a continuous map of the
unit interval times the circle. -/
def eightFrames : C(unitInterval × Circle, OrientedFrameBundle orientation) :=
  frame.comp ⟨fun x => ⟨(eightPoint x.1 x.2, eightVectors x.1 x.2),
    det_eightVectors_pos x.1.2.1 x.1.2.2 x.2⟩, by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ (continuous_pi fun j => ?_)) _
      · unfold eightPoint
        fun_prop
      · fin_cases j
        · simp only [eightVectors, eightVelocity]
          fun_prop
        · exact continuous_const
        · simp only [eightVectors, eightVelocity]
          fun_prop⟩

/-- The frame loop of the lifted figure-eight. -/
def eightFrameLoop : C(Circle, OrientedFrameBundle orientation) :=
  eightFrames.comp ⟨fun z => (0, z), by fun_prop⟩

/-- The frame loop of the lifted figure-eight can be contracted to a constant loop. -/
theorem nullhomotopic_eightFrameLoop : eightFrameLoop.Nullhomotopic := by
  refine ⟨eightFrames (1, 1), ?_⟩
  have h : eightFrames.comp ⟨fun z => (1, z), by fun_prop⟩ =
      ContinuousMap.const Circle (eightFrames (1, 1)) := by
    ext1 z
    have hpt : eightPoint ((1 : unitInterval) : ℝ) z = eightPoint ((1 : unitInterval) : ℝ) 1 := by
      simp [eightPoint]
    have hvec : eightVectors ((1 : unitInterval) : ℝ) z =
        eightVectors ((1 : unitInterval) : ℝ) 1 := by
      simp [eightVectors, eightVelocity]
    exact congrArg frame (Subtype.ext (Prod.ext hpt hvec))
  rw [← h]
  exact ⟨⟨eightFrames, fun _ => rfl, fun _ => rfl⟩⟩

/-- The loop `eightFrameLoop` is a frame loop of the vertical band over the lifted
figure-eight. -/
theorem isBandFrameLoop_eightFrameLoop :
    IsBandFrameLoop (Manifold.Orientation.euclidean 2) finrank_eq
      (verticalBand eightCurve FigureEight.height (1 / 2)) eightFrameLoop := by
  intro t
  have e3 : 4 * Real.pi * t = 2 * (2 * Real.pi * t) := by ring
  have hre : ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ).re = Real.cos (2 * Real.pi * t) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ).im = Real.sin (2 * Real.pi * t) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  generalize Circle.exp (2 * Real.pi * t) = z at hre him ⊢
  have hq : eightPoint ((0 : unitInterval) : ℝ) z =
      verticalBand eightCurve FigureEight.height (1 / 2) (t, 0) := by
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i
      · simp [eightPoint, verticalBand, eightCurve, him]
      · simp [eightPoint, verticalBand, eightCurve, him, hre, e3, Real.sin_two_mul]
    · simp [eightPoint, verticalBand, FigureEight.height, hre]
  constructor
  · refine tangentBundle_mk_congr hq ?_
    rw [mfderiv_verticalBand_of_hasDerivAt (1 / 2) (hasDerivAt_eightCurve t)
      (hasDerivAt_height t)]
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i
      · simp [eightVectors, eightVelocity, hre]
      · simp [eightVectors, eightVelocity, hre, e3, Real.cos_two_mul]
    · simp [eightVectors, him]
  · refine tangentBundle_mk_congr hq ?_
    rw [mfderiv_verticalBand_of_hasDerivAt (1 / 2) (hasDerivAt_eightCurve t)
      (hasDerivAt_height t)]
    simp [eightVectors]

variable {p₀ : OrientedFrameBundle orientation}

/-- Every spin structure of the thickened plane takes the value `1` on the frame loop of the
lifted figure-eight. -/
theorem spinStructure_eightFrameLoop (σ : SpinStructureB orientation p₀)
    {g : FundamentalGroup (OrientedFrameBundle orientation) p₀}
    (hg : RepresentsLoop g eightFrameLoop) : σ.1 g = 1 := by
  rw [hg.eq_one_iff_nullhomotopic.2 nullhomotopic_eightFrameLoop, map_one]

/-- Every spin structure of the thickened plane takes the value `1` on every frame loop of the
vertical band over the lifted figure-eight, whatever the third vectors of its frames are. -/
theorem spinStructure_of_isBandFrameLoop_eight (σ : SpinStructureB orientation p₀)
    {h : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {φ : C(Circle, OrientedFrameBundle orientation)}
    (hφ : IsBandFrameLoop (Manifold.Orientation.euclidean 2) h
      (verticalBand eightCurve FigureEight.height (1 / 2)) φ)
    {g : FundamentalGroup (OrientedFrameBundle orientation) p₀} (hg : RepresentsLoop g φ) :
    σ.1 g = 1 :=
  spinStructure_eightFrameLoop σ
    (hg.of_homotopic (hφ.homotopic isBandFrameLoop_eightFrameLoop))

end ThickenedPlane

end Skein
