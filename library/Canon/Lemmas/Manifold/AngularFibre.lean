/-
The fibre over one of a function to the circle, near one of its points.
-/
import Canon.Manifold.Period

/-!
# Regular fibres of functions to the circle

Near a point of its regular fibre over one, a function to the circle is one exactly where its
imaginary part is zero, and the differential of the imaginary part is not zero there.

## Main results

* `Manifold.mfderiv_im_ne_zero`
* `Manifold.eventually_im_eq_zero_iff`
-/

open Filter Topology
open scoped Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] {θ : Y → ℂ} {y : Y}

/-- The imaginary part is regular where the angle is. -/
theorem mfderiv_im_ne_zero [ChartedSpace H Y] (hθ : MDifferentiableAt I 𝓘(ℝ, ℂ) θ y) (h1 : θ y = 1)
    (hr : angularForm I θ y ≠ 0) : mfderiv I 𝓘(ℝ, ℝ) (fun z => (θ z).im) y ≠ 0 := by
  let D : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) θ y
  refine fun h0 => hr (DFunLike.ext _ _ fun v => ?_)
  have h2 : (D (v 0)).im = 0 := DFunLike.congr_fun
    ((Complex.imCLM.hasMFDerivAt.comp y hθ.hasMFDerivAt).mfderiv.symm.trans h0) (v 0)
  show (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (θ y) * D (v 0)).im = 0
  rw [h1, map_one, one_mul, h2, mul_zero]

/-- Near a point where it is one, a function to the circle is one where its imaginary part is
zero. -/
theorem eventually_im_eq_zero_iff (hθ : ContinuousAt θ y) (hn : ∀ z, ‖θ z‖ = 1) (h1 : θ y = 1) :
    ∀ᶠ z in 𝓝 y, (θ z).im = 0 ↔ θ z = 1 := by
  filter_upwards [hθ.eventually ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (0 : ℝ) < (θ y).re by rw [h1]; exact one_pos))] with z (hz : 0 < (θ z).re)
  refine ⟨fun h => Complex.ext ?_ h, fun h => by simp [h]⟩
  rw [← abs_of_pos hz, Complex.abs_re_eq_norm.2 h, hn, Complex.one_re]

end Manifold
