/-
The unit circle of the plane with the lines through its points, in the index of a `1`-framed
submanifold of the plane.
-/
import Canon.Lemmas.Tangle.Higher.Framing
import Canon.Lemmas.Tangle.Higher.GaussExamples
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The lines through the points of the unit circle

The unit circle of the complex plane has codimension `n - k` for `n = 2`, the dimension of the
plane, and `k = 1`.  This file gives its local equations and its Gauss map, the continuous map
sending `z` to the line through `z`, with the codimension written as `finrank ℝ ℂ - 1`, the form
in which the laws of a `1`-framed submanifold of the plane ask for them.
-/

open scoped Manifold ContDiff

open Module

namespace HigherTangle

open HigherBord StarProjection

/-- The unit circle of the plane has, at each of its points, a local equation with values in
`ℝ^(2 - 1)`. -/
theorem exists_isLocalEquationAt_circle {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ F : ℂ → Fin (finrank ℝ ℂ - 1) → ℝ,
      IsLocalEquationAt 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1) z F := by
  have hc : finrank ℝ ℂ - 1 = 1 := by simp [Complex.finrank_real_complex]
  rw [hc]
  exact ⟨circleEq, isLocalEquationAt_self_iff.mpr
    (isLocalEquation_circle (mem_sphere_zero_iff_norm.1 hz))⟩

/-- The Gauss map of the unit circle of the plane framed by itself, as a continuous map to the
Grassmannian of `(2 - 1)`-planes: its value at `z` is the line through `z`. -/
theorem exists_circleLine :
    ∃ G : Metric.sphere (0 : ℂ) 1 → RealGrassmannian (finrank ℝ ℂ - 1) ℂ, Continuous G ∧
      (∀ z, (G z).toSubmodule =
        (StableFraming.self ℂ).gaussPlane (Metric.sphere (0 : ℂ) 1) (z : ℂ)) ∧
      ∀ z, (G z).toSubmodule = ℝ ∙ (z : ℂ) := by
  have hc : finrank ℝ ℂ - 1 = 1 := by simp [Complex.finrank_real_complex]
  rw [hc]
  have hn : ∀ z : Metric.sphere (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 := fun z =>
    mem_sphere_zero_iff_norm.1 z.2
  have hn2 : ∀ z : Metric.sphere (0 : ℂ) 1, ‖(z : ℂ) ^ 2‖ = 1 := fun z => by simp [hn z]
  refine ⟨fun z => ⟨lineProj ((z : ℂ) ^ 2), isStarProjection_lineProj (hn2 z),
      finrank_range_lineProj (hn2 z)⟩,
    Continuous.subtype_mk (continuous_lineProj.comp (continuous_subtype_val.pow 2)) _,
    fun z => ?_, fun z => range_lineProj_sq (hn z)⟩
  rw [StableFraming.gaussPlane_self]
  exact (orthogonal_tangentSpace_circle (hn z)).symm

end HigherTangle
