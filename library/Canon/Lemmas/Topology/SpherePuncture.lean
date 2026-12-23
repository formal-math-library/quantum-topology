import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The punctured sphere

The unit sphere of `ℝ³` without one of its points is homeomorphic to the plane, by the
stereographic projection from that point.
-/

open Metric

/-- The unit sphere of `ℝ³` without the point `p` is homeomorphic to the plane. -/
theorem nonempty_homeomorph_compl_singleton_sphere
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Nonempty (({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ
      EuclideanSpace ℝ (Fin 2)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have e := (stereographic' 2 p).toHomeomorphSourceTarget
  rw [stereographic'_source, stereographic'_target] at e
  exact ⟨e.trans (Homeomorph.Set.univ _)⟩
