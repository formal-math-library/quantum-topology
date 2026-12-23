import Canon.Models.CircleEmbedding.StepTwo
import Canon.Models.CircleEmbedding.PlaneCircle

namespace KnotEmbedding

open Function Set Real Topology Manifold Complex
open scoped ContDiff Manifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "E¹" => EuclideanSpace ℝ (Fin 1)

/-- Step 1, the open half, proved: a map of `S¹` with smooth lift is smooth on Mathlib's
manifold `Circle`. -/
theorem contMDiffOfLift : ContMDiffOfLift := by
  intro f hf z
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  have hA := angleChartAt_mem_maximalAtlas (Circle.exp θ)
  have hz : Circle.exp θ ∈ (angleChartAt (Circle.exp θ)).source := by
    refine ⟨trivial, ?_⟩
    show (((Circle.exp θ)⁻¹ * Circle.exp θ : Circle) : ℂ) ∈ slitPlane
    rw [inv_mul_cancel, Circle.coe_one]
    exact one_mem_slitPlane
  rw [← contMDiffWithinAt_univ, contMDiffWithinAt_iff_source_of_mem_maximalAtlas hA hz]
  simp only [preimage_univ, modelWithCornersSelf_coe, range_id, inter_univ]
  rw [contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  have e : f ∘ ((angleChartAt (Circle.exp θ)).extend (𝓡 1)).symm =
      fun u : E¹ => f (Circle.exp (θ + u 0)) := funext fun u => by
    show f ((Circle.exp θ)⁻¹⁻¹ * Circle.exp (u 0)) = _
    rw [inv_inv, Circle.exp_add]
  rw [e]
  exact (hf.comp (contDiff_const.add
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)).contDiffAt

/-- Step 1, proved: a map of `S¹` is smooth for Mathlib's charts iff its lift is. -/
theorem liftSmoothIff : LiftSmoothIff :=
  fun f => ⟨contDiff_lift_of_contMDiff, contMDiffOfLift f⟩

end KnotEmbedding
