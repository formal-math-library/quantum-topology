/-
The area 2-form of the plane with a dilating chart.
-/
import Canon.Lemmas.Manifold.ScalePlane
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# The area form on the plane with a dilating chart

On `Manifold.ScalePlane` the area of the plane is, in the preferred coordinates at a point, the
area 2-form divided by the square of the factor of the chart.  Its pullback along the inverse of
any preferred chart is constant; the pullback of the frame-constant form jumps.

## Main definitions

* `Manifold.ScalePlane.areaTwoForm`: the 2-form `(v, w) ↦ v.re * w.im - w.re * v.im` on `ℂ`.

## Main results

* `Manifold.ScalePlane.areaTwoForm_comp_smul`, `Manifold.ScalePlane.mfderivWithin_symm`,
  `Manifold.ScalePlane.not_continuousAt_of_eq`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

namespace ScalePlane

/-- The area 2-form `dx ∧ dy` of `ℂ`. -/
def areaTwoForm : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (Complex.reCLM.smulRight (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
      Complex.imCLM))

/-- The value of the area 2-form. -/
theorem areaTwoForm_apply (v w : ℂ) : areaTwoForm ![v, w] = v.re * w.im - w.re * v.im := by
  simp [areaTwoForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply]
  ring

/-- A nonzero multiple of the area 2-form is nondegenerate. -/
theorem areaTwoForm_nondegenerate {c : ℝ} (hc : c ≠ 0) (v : ℂ)
    (hv : ∀ w, (c • areaTwoForm) ![v, w] = 0) : v = 0 := by
  have h0 := hv Complex.I
  have h1 := hv 1
  simp [areaTwoForm_apply, hc] at h0 h1
  exact Complex.ext h0 h1

/-- A homothety of factor `a` multiplies the area 2-form by `a²`. -/
theorem areaTwoForm_comp_smul (c a : ℝ) :
    (c • areaTwoForm).compContinuousLinearMap (a • ContinuousLinearMap.id ℝ ℂ) =
      (c * a ^ 2) • areaTwoForm := by
  ext v
  rw [show v = ![v 0, v 1] by funext i; fin_cases i <;> rfl,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    show (⇑(a • ContinuousLinearMap.id ℝ ℂ) ∘ ![v 0, v 1]) = ![a • v 0, a • v 1] by
      funext i; fin_cases i <;> rfl,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, areaTwoForm_apply,
    areaTwoForm_apply]
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, smul_eq_mul]
  ring

/-- The derivative, as a map of the model, of the inverse of the preferred chart at `x`. -/
theorem mfderivWithin_symm (x : ScalePlane) (y : ℂ) :
    (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm (Set.range 𝓘(ℝ, ℂ)) y :
        ℂ →L[ℝ] ℂ) =
      (chartScale ((extChartAt 𝓘(ℝ, ℂ) x).symm y) * (chartScale x)⁻¹) •
        ContinuousLinearMap.id ℝ ℂ := by
  rw [show Set.range 𝓘(ℝ, ℂ) = Set.univ by simp, mfderivWithin_univ]
  exact mfderiv_extChartAt_symm x y

/-- The coefficient `(chartScale)⁻²` of the area is constant after pulling back by a chart. -/
theorem inv_sq_mul_sq (x p : ScalePlane) :
    (chartScale p)⁻¹ ^ 2 * (chartScale p * (chartScale x)⁻¹) ^ 2 = (chartScale x)⁻¹ ^ 2 := by
  have h1 := (chartScale_pos p).ne'
  have h2 := (chartScale_pos x).ne'
  field_simp

/-- The point under `y` in the preferred chart at the origin is `y`. -/
theorem extChartAt_zero_symm (y : ℂ) : (extChartAt 𝓘(ℝ, ℂ) (mk 0)).symm y = mk y := by
  rw [coe_extChartAt_symm, chartScale_of_nonpos (by simp), inv_one]
  exact congrArg mk (one_smul ℝ y)

/-- The pullback of the frame-constant form by the chart at the origin is not continuous there:
it is four times the area on the open right half-plane. -/
theorem not_continuousAt_of_eq (f : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ)
    (hf : ∀ y, f y = ((1 : ℝ) * (chartScale (mk y) * (chartScale (mk 0))⁻¹) ^ 2) • areaTwoForm) :
    ¬ ContinuousAt f 0 := by
  intro h
  have h' : Continuous (ContinuousAlternatingMap.apply ℝ ℂ ℝ ![1, Complex.I]) :=
    ContinuousLinearMap.continuous _
  have hA : areaTwoForm ![1, Complex.I] = 1 := by simp [areaTwoForm_apply]
  have hz : chartScale (mk 0) = 1 := chartScale_of_nonpos (by simp)
  have hlim := ((h'.continuousAt.comp h).comp_of_eq
    (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))) Complex.ofReal_zero).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hv : ∀ t : ℝ, 0 < t →
      ((⇑(ContinuousAlternatingMap.apply ℝ ℂ ℝ ![1, Complex.I]) ∘ f) ∘ Complex.ofReal) t = 4 :=
    fun t ht => by
      simp [hf, hA, hz, chartScale_of_pos (z := (t : ℂ)) (by simpa using ht)]
      norm_num
  have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
    (eventually_nhdsWithin_of_forall fun t ht => (hv t ht).symm))
  simp [hf, hA, hz] at this

end ScalePlane

end Manifold
