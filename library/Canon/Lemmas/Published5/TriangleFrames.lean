/-
The linearised equation along a triangle in two frames.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Reframe

/-!
# Frames along a triangle

## Main results

* `Published5.surjOn_of_map_eq`: whether the linearised equation along a triangle can be solved for
  every right-hand side does not depend on the frame.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FarFloer.ContactIndependence

noncomputable section

namespace Published5

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ x y v}

/-- The frame is no choice: for a smooth family, of two linearisations along one triangle, if one
is onto then so is the other. -/
theorem surjOn_of_map_eq {r r' : StripRep d X} (hK : FarFloer.Signs.IsSmoothTriangleFamily K)
    (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle r' K ψ)
    (hm : ∀ p ∈ FarFloer.ContactIndependence.triangleStrip, r'.map p = r.map p)
    (hl : IsTriangleLinearization r K) (hl' : IsTriangleLinearization r' K)
    (hs : SurjOn (triangleOperator r K) (triangleSections d) (triangleTargets d)) :
    SurjOn (triangleOperator r' K) (triangleSections d) (triangleTargets d) := by
  intro f hf
  have hm' : ∀ p ∈ FarFloer.ContactIndependence.triangleStrip, r.map p = r'.map p :=
    fun p hp => (hm p hp).symm
  obtain ⟨ξ, hξ, e⟩ := hs (FarFloer.Signs.reframe_mem_triangleTargets hr' hr hm' hf)
  refine ⟨r.reframe r' 0 ξ, FarFloer.Signs.reframe_mem_triangleSections hr hr' hm hξ, ?_⟩
  funext p
  by_cases hp : p ∈ FarFloer.ContactIndependence.triangleStrip
  · rw [FarFloer.Signs.triangleOperator_reframe_strip hr hr' hK hm hl hl' hξ p hp, e,
      FarFloer.Signs.reframe_reframe_triangle hr' hr hf.1]
  · rw [hf.1 p hp]
    simp [triangleOperator, hp]

end Published5

end
