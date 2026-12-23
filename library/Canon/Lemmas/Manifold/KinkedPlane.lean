import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# A plane with two incompatible charts

`KinkedPlane` is the plane with an atlas of two charts: the identity, which is the preferred chart
at every point, and a chart that bends the plane along the vertical axis.  The two are not
smoothly compatible, so the charted space is not a smooth manifold, and what is smooth read in the
preferred charts need not be smooth read in the atlas: the unit circle is a smooth immersed
closed curve in the preferred charts and has a corner in the second chart.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

/-- The plane, to be given two charts that are not smoothly compatible. -/
def KinkedPlane : Type :=
  ℝ × ℝ

namespace KinkedPlane

instance : TopologicalSpace KinkedPlane :=
  inferInstanceAs (TopologicalSpace (ℝ × ℝ))

instance : T2Space KinkedPlane :=
  inferInstanceAs (T2Space (ℝ × ℝ))

/-- The homeomorphism `x ↦ 2x + |x|` of the line, of slope `1` on the left of `0` and of slope
`3` on its right. -/
def kink : ℝ ≃ₜ ℝ where
  toFun x := 2 * x + |x|
  invFun y := (2 * y - |y|) / 3
  left_inv x := by
    change (2 * (2 * x + |x|) - abs (2 * x + |x|)) / 3 = x
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]
      ring
  right_inv y := by
    change 2 * ((2 * y - |y|) / 3) + abs ((2 * y - |y|) / 3) = y
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The second chart of the plane: the first coordinate is bent at `0`. -/
def chart : OpenPartialHomeomorph KinkedPlane (ℝ × ℝ) :=
  (kink.prodCongr (Homeomorph.refl ℝ)).toOpenPartialHomeomorph

/-- The second chart is defined on the whole plane. -/
@[simp]
theorem chart_source : chart.source = univ :=
  rfl

/-- The second chart sends `(x, y)` to `(2x + |x|, y)`. -/
theorem chart_apply (p : KinkedPlane) : chart p = (2 * p.1 + |p.1|, p.2) :=
  rfl

/-- The plane with the identity as preferred chart at every point, and the bent chart as a second
member of its atlas. -/
instance : ChartedSpace (ℝ × ℝ) KinkedPlane where
  atlas := {OpenPartialHomeomorph.refl (ℝ × ℝ), chart}
  chartAt _ := OpenPartialHomeomorph.refl (ℝ × ℝ)
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := Or.inl rfl

/-- The bent chart belongs to the atlas. -/
theorem chart_mem_atlas : chart ∈ atlas (ℝ × ℝ) KinkedPlane :=
  Or.inr rfl

/-- The unit circle of the plane, met by the vertical axis at the parameter `0`. -/
def circle (t : ℝ) : KinkedPlane :=
  (Real.sin t, Real.cos t)

/-- The unit circle as a curve of the plane `ℝ × ℝ` has velocity `(cos t, - sin t)`. -/
theorem hasDerivAt_circle (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((Real.sin s, Real.cos s) : ℝ × ℝ)) (Real.cos t, -Real.sin t) t :=
  (Real.hasDerivAt_sin t).prodMk (Real.hasDerivAt_cos t)

/-- The circle is a smooth curve: in the preferred charts it is the unit circle of the plane. -/
theorem contMDiff_circle : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ circle := by
  have hc : ContDiff ℝ ∞ (fun s : ℝ => ((Real.sin s, Real.cos s) : ℝ × ℝ)) :=
    Real.contDiff_sin.prodMk Real.contDiff_cos
  intro t
  rw [contMDiffAt_iff]
  refine ⟨hc.continuous.continuousAt, ?_⟩
  simp only [mfld_simps]
  exact hc.contDiffAt.contDiffWithinAt

/-- The circle has period `2π`. -/
theorem periodic_circle : Function.Periodic circle (2 * Real.pi) := fun t => by
  rw [circle, circle, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Two parameters have the same point of the circle exactly when they differ by a multiple of
`2π`. -/
theorem circle_eq_iff {s t : ℝ} : circle s = circle t ↔ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  constructor
  · intro h
    have h1 : Real.sin s = Real.sin t := congrArg Prod.fst h
    have h2 : Real.cos s = Real.cos t := congrArg Prod.snd h
    have h3 : Real.cos (s - t) = 1 := by
      rw [Real.cos_sub, h1, h2]
      nlinarith [Real.sin_sq_add_cos_sq t]
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h3
    exact ⟨m, hm.symm⟩
  · rintro ⟨m, hm⟩
    have e : s = t + m * (2 * Real.pi) := by linarith
    rw [e]
    exact (periodic_circle.int_mul m) t

/-- The differential of the circle vanishes nowhere. -/
theorem mfderiv_circle_ne_zero (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) circle t ≠ 0 := by
  intro h0
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) circle t :=
    contMDiff_circle.mdifferentiable (by simp) t
  have h := hmd.hasMFDerivAt.2
  rw [h0] at h
  simp only [writtenInExtChartAt, mfld_simps] at h
  have h' : HasFDerivAt (fun s : ℝ => ((Real.sin s, Real.cos s) : ℝ × ℝ))
      (0 : ℝ →L[ℝ] ℝ × ℝ) t := hasFDerivWithinAt_univ.1 h
  have h3 : ((Real.cos t, -Real.sin t) : ℝ × ℝ) = 0 := by
    have h4 := (hasDerivAt_circle t).hasFDerivAt.unique h'
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ => L 1) h4
  have hc : Real.cos t = 0 := congrArg Prod.fst h3
  have hs : -Real.sin t = 0 := congrArg Prod.snd h3
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The absolute value of the sine has a corner at `0`. -/
theorem not_differentiableAt_abs_sin : ¬ DifferentiableAt ℝ (fun s : ℝ => |Real.sin s|) 0 := by
  intro h
  refine not_differentiableAt_abs_zero ?_
  have h0 : DifferentiableAt ℝ (fun s : ℝ => |Real.sin s|) (Real.arcsin 0) := by
    rwa [Real.arcsin_zero]
  have h1 := h0.comp 0 (Real.differentiableAt_arcsin.2 ⟨by norm_num, by norm_num⟩)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
    with x hx
  simp [Real.sin_arcsin hx.1 hx.2]

/-- Read in the bent chart, the circle is not smooth where it meets the vertical axis. -/
theorem not_contMDiffAt_chart_comp_circle :
    ¬ ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s => chart (circle s)) 0 := by
  intro h
  have h1 : DifferentiableAt ℝ (fun s => chart (circle s)) 0 :=
    (contMDiffAt_iff_contDiffAt.1 h).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun s : ℝ => 2 * Real.sin s + |Real.sin s|) 0 := h1.fst
  refine not_differentiableAt_abs_sin ?_
  have h3 := h2.sub ((Real.differentiableAt_sin (x := 0)).const_mul 2)
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp

/-- The two charts are not smoothly compatible: the plane with these charts is not a smooth
manifold. -/
theorem not_isManifold : ¬ IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ KinkedPlane := by
  intro h
  refine not_contMDiffAt_chart_comp_circle ?_
  exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas chart_mem_atlas)
    (mem_univ _)).comp 0 (contMDiff_circle 0)

end KinkedPlane
