/-
The values of stationary pairs for perturbations with a primitive.
-/
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.MonopoleFloer.Levels.Value
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.GaugeEnergy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Flux
import Canon.Lemmas.SeibergWitten.LargeField.Setting
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The values of stationary pairs

If the perturbation is the exterior derivative of a one-form `l`, then the value at a pair with a
harmonic spinor is that of the pair without spinor plus the integral of the curvature against `l`.

## Main results

* `SeibergWitten.LargeField.isPath_of_isStationary`: the units of large perturbations.
* `FurtherProofs.MonopoleKnot.SliceDatum.value_eq_integral`: the value.
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace
open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten

noncomputable section

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {x : MonopoleFloer.Field Y}

/-- The exterior derivative of a multiple of a one-form. -/
theorem Manifold.frameCurl_const_mul (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e
    Set.univ) (c : ℝ) {μ : Fin 3 → Y → ℝ} {y : Y} (h : ∀ i, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (μ i) y)
    (k : Fin 3) : frameCurl he (fun i y => c * μ i y) k y = c * frameCurl he μ k y := by
  have h1 (i j : Fin 3) : frameDeriv e i (fun y => c * μ j y) y = c * frameDeriv e i (μ j) y :=
    frameDeriv_clm_apply e i (c • ContinuousLinearMap.id ℝ ℝ) (h j)
  rw [frameCurl, frameCurl, h1, h1, mul_sub, mul_sub, Finset.mul_sum]
  simp only [mul_left_comm c]

/-- A stationary pair for the perturbation `r v - b`, with the spinor divided by `√r`. -/
theorem SeibergWitten.LargeField.isPath_of_isStationary {v b : Y → Fin 3 → ℝ} {r : ℝ} (hr : 0 < r)
    (hx : IsStationary he u (perturbation v b r) x) :
    IsPath he u v b r fun _ => (x.1, (√r)⁻¹ • x.2) := by
  refine (isPath_const_iff_gradient hr).2 ⟨⟨hx.smooth.1,
    ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.smooth.2⟩, ?_⟩
  rw [smul_inv_smul₀ (Real.sqrt_pos.2 hr).ne']
  exact hx.gradient_eq_zero

/-- The functional at a pair with a harmonic spinor. -/
theorem SeibergWitten.chernSimonsDirac_eq_of_diracOperator_eq_zero [T2Space Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (hx : IsSmoothField x)
    (h : diracOperator he u x.1 x.2 = 0) :
    chernSimonsDirac he u x = chernSimonsDirac he u (x.1, 0) := by
  rw [chernSimonsDirac_eq _ _ hx, chernSimonsDirac_eq _ _ (x := (x.1, 0)) ⟨hx.1, contMDiff_const⟩]
  simp [functionalDensity, h]

/-- The curvatures of two connections against a one-form with the exterior derivative `c`. -/
theorem SeibergWitten.integral_dotProduct_starCurvature_sub [T2Space Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {l c a b : Y → Fin 3 → ℝ}
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l)
    (hdl : ∀ y k, frameCurl he (fun k y => l y k) k y = c y k)
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    ∫ y, l y ⬝ᵥ (starCurvature he u a y - starCurvature he u b y) ∂frameVolume e =
      ∫ y, (a - b) y ⬝ᵥ c y ∂frameVolume e := by
  have h (y : Y) : starCurvature he u a y - starCurvature he u b y =
      fun k => frameCurl he (fun i z => (a - b) z i) k y :=
    funext fun k => (frameCurl_sub ha hb y k).symm
  simp only [h, dotProduct]
  refine (FrameHodge.integral_sum_mul_frameCurl_comm he hl (ha.sub hb)).trans ?_
  simp only [hdl, Pi.sub_apply]

/-- **The value at a pair with a harmonic spinor**, if the perturbation has the primitive `l`. -/
theorem FurtherProofs.MonopoleKnot.SliceDatum.value_eq_integral {D : SliceDatum}
    {c l : D.Slice → Fin 3 → ℝ} {x : MonopoleFloer.Field D.Slice}
    (hD : D.perturbation = fun _ => (c, 0)) (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l)
    (hdl : ∀ y k, frameCurl D.isLocalFrameOn (fun k y => l y k) k y = c y k) (hx : IsSmoothField x)
    (h : diracOperator D.isLocalFrameOn D.field x.1 x.2 = 0) (m : ℤ) :
    D.value x m = chernSimonsDirac D.isLocalFrameOn D.field (x.1, 0) + 2 * Real.pi ^ 2 * m +
      1 / 4 * ∫ y, l y ⬝ᵥ (starCurvature D.isLocalFrameOn D.field x.1 y -
        starCurvature D.isLocalFrameOn D.field 0 y) ∂frameVolume D.frame := by
  have h1 : fieldInner D.frame (c, 0) x = 1 / 4 * ∫ y, l y ⬝ᵥ (starCurvature D.isLocalFrameOn
      D.field x.1 y - starCurvature D.isLocalFrameOn D.field 0 y) ∂frameVolume D.frame := by
    rw [integral_dotProduct_starCurvature_sub hl hdl hx.1 (b := 0) contMDiff_const, fieldInner,
      ← integral_const_mul]
    simp [dotProduct, mul_comm]
  rw [SliceDatum.value_eq hD hx, chernSimonsDirac_eq_of_diracOperator_eq_zero hx h, h1]
  exact add_right_comm _ _ _
