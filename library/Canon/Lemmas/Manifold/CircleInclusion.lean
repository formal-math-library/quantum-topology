/-
The inclusion of the circle in the complex plane is an immersion.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The inclusion of the circle in the plane

* `HigherBord.injective_mfderiv_circle_coe`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

/-- The differential of the inclusion of the circle in the complex plane is injective. -/
theorem injective_mfderiv_circle_coe (x : Circle) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) x) := by
  have := finrank_real_complex_fact'
  exact injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) x

end HigherBord
