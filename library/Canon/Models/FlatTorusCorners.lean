import Canon.AlgebraicTopology.FactorizationHomology.Surface
import Canon.Lemmas.Bordism.ClosedTorus
import Mathlib.Topology.Compactness.Paracompact

/-!
# The torus as an oriented surface with corners

The torus `S¹ × S¹`, charted on the quadrant by its angle charts, whose changes are locally
translations, with the constant orientation sign `1`: a closed oriented surface, compact and
without boundary.
-/

open Set Topology Filter
open scoped ContDiff Manifold

noncomputable section

namespace Canon.Models.FlatTorusCorners

open FlatTorus

/-- Every chart of the torus has Jacobian sign `1` at every point of its domain. -/
theorem cornerJacobianSign_chart (x₀ : Tor) {y : Tor}
    (hy : y ∈ (chartAt (EuclideanQuadrant 2) x₀).source) :
    cornerJacobianSign (chartAt (EuclideanQuadrant 2) x₀) y = 1 := by
  have h : MDifferentiableAt (modelWithCornersEuclideanQuadrant 2)
      (modelWithCornersEuclideanQuadrant 2) (chartAt (EuclideanQuadrant 2) x₀) y :=
    mdifferentiableAt_atlas (chart_mem_atlas _ x₀) hy
  have hd : mfderiv (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2)
      (chartAt (EuclideanQuadrant 2) x₀) y =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [h.mfderiv]
    refine (fderivWithin_congr ?_ ?_).trans (fderivWithin_transition x₀ y hy)
    · intro w _
      simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    · simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
  unfold cornerJacobianSign
  rw [hd]
  exact (congrArg _ LinearMap.det_id).trans sign_one

/-- The torus as an oriented surface with corners, with the orientation of the angle charts. -/
def torus : OrientedMfldCorners where
  carrier := Tor
  sign _ := 1
  sign_ne_zero _ := one_ne_zero
  eventually_eq e he x hx := by
    obtain ⟨x₀, rfl⟩ := he
    filter_upwards [(chart x₀).open_source.mem_nhds hx] with y hy
    have h₁ := cornerJacobianSign_chart x₀ (y := y) hy
    have h₂ := cornerJacobianSign_chart x₀ (y := x) hx
    exact (congrArg _ h₁).trans (congrArg _ h₂).symm

end Canon.Models.FlatTorusCorners
