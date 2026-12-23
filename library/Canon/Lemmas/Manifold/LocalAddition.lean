/-
Maps like the exponential map of a Riemannian metric.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Local additions

A local addition sends the tangent vectors near zero to the manifold, like the exponential map of a
Riemannian metric.

## Main definitions

* `Manifold.chartVector`: the tangent vectors in a chart.
* `Manifold.IsLocalAddition`: maps like an exponential map.
-/

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {x₀ x : M}

/-- The tangent vector which is `w` in the chart at `x₀`, at the point `y` of the chart. -/
def chartVector (x₀ : M) (y w : EuclideanSpace ℝ (Fin n)) : TangentBundle (𝓡 n) M :=
  let x := (extChartAt (𝓡 n) x₀).symm y
  ⟨x, tangentCoordChange (𝓡 n) x₀ x x w⟩

theorem chartVector_extChartAt (hx : x ∈ (extChartAt (𝓡 n) x₀).source)
    (w : EuclideanSpace ℝ (Fin n)) :
    chartVector x₀ (extChartAt (𝓡 n) x₀ x) w = ⟨x, tangentCoordChange (𝓡 n) x₀ x x w⟩ := by
  dsimp only [chartVector]
  rw [(extChartAt (𝓡 n) x₀).left_inv hx]

/-- A chart gives coordinates of the tangent bundle. -/
theorem contMDiffOn_chartVector (x₀ : M) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (𝓡 n).tangent ∞
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => chartVector x₀ q.1 q.2)
      ((extChartAt (𝓡 n) x₀).target ×ˢ univ) := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) x₀
  have hx {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡 n) x₀).target) :=
    (extChartAt (𝓡 n) x₀).map_target hy
  refine (e.contMDiffOn_iff fun q hq => e.mem_source.2 ?_).2 ⟨(contMDiffOn_extChartAt_symm x₀).comp
    contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1, contDiff_snd.contMDiff.contMDiffOn.congr
      fun q hq => ?_⟩
  · have h := hx hq.1
    rwa [extChartAt_source] at h
  · exact (tangentCoordChange_comp ⟨⟨hx hq.1, mem_extChartAt_source _⟩, hx hq.1⟩).trans
      (tangentCoordChange_self (hx hq.1))

/-- The map `E` is smooth near the zero vectors, and it behaves like an exponential map there: it
takes zero at the point `x` to `x`, and its derivative along the tangent space of `x` is the
identity. -/
structure IsLocalAddition (E : TangentBundle (𝓡 n) M → M) : Prop where
  contMDiffAt (x : M) : ∀ᶠ w in 𝓝 (⟨x, 0⟩ : TangentBundle (𝓡 n) M),
    ContMDiffAt (𝓡 n).tangent (𝓡 n) ∞ E w
  apply_zero (x : M) : E ⟨x, 0⟩ = x
  mfderiv_zero (x : M) (w : EuclideanSpace ℝ (Fin n)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
      (fun w : EuclideanSpace ℝ (Fin n) => E ⟨x, w⟩) 0 w = w

end Manifold
