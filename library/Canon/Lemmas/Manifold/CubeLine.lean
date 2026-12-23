/-
The real line with the two charts `x` and `x ^ 3`: a charted space that is not a smooth manifold.
-/
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# The line with the charts `x` and `x ^ 3`

`CubeLine` is the real line with an atlas of two charts, the identity and the homeomorphism
`x ↦ x ^ 3`.  The change of charts `x ↦ x ^ (1/3)` is not differentiable at `0`, so this charted
space is not a smooth manifold (`CubeLine.not_isManifold`), although it is a Hausdorff topological
manifold: it is the standard example of an atlas whose charts are not smoothly compatible.
-/

open Set Filter
open scoped Manifold ContDiff

noncomputable section

/-- The real line, to be charted by `x ↦ x` and `x ↦ x ^ 3`. -/
def CubeLine : Type :=
  ℝ

namespace CubeLine

instance : TopologicalSpace CubeLine :=
  inferInstanceAs (TopologicalSpace ℝ)

instance : T2Space CubeLine :=
  inferInstanceAs (T2Space ℝ)

/-- The cube `x ↦ x ^ 3` is a surjection of the real line. -/
theorem cube_surjective : Function.Surjective fun x : ℝ => x ^ 3 := by
  refine (continuous_pow 3).surjective (tendsto_pow_atTop (by norm_num)) ?_
  have h : Tendsto (fun x : ℝ => -(-x) ^ 3) atBot atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num)).comp tendsto_neg_atBot_atTop)
  exact h.congr fun x => by ring

/-- The homeomorphism `x ↦ x ^ 3` of the real line. -/
def cube : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3) (Odd.strictMono_pow (by decide))
    cube_surjective).toHomeomorph

/-- The value of the homeomorphism `x ↦ x ^ 3`. -/
theorem cube_apply (x : ℝ) : cube x = x ^ 3 :=
  rfl

/-- The chart `x ↦ x` of the line. -/
def chartId : OpenPartialHomeomorph CubeLine ℝ :=
  (Homeomorph.refl ℝ).toOpenPartialHomeomorph

/-- The chart `x ↦ x ^ 3` of the line. -/
def chartCube : OpenPartialHomeomorph CubeLine ℝ :=
  cube.toOpenPartialHomeomorph

instance : ChartedSpace ℝ CubeLine where
  atlas := {chartId, chartCube}
  chartAt _ := chartId
  mem_chart_source _ := Set.mem_univ _
  chart_mem_atlas _ := Set.mem_insert _ _

/-- The line with the charts `x` and `x ^ 3` is not a smooth manifold: the change of charts
`x ↦ x ^ (1/3)` is not differentiable at `0`. -/
theorem not_isManifold : ¬ IsManifold 𝓘(ℝ, ℝ) ∞ CubeLine := by
  intro hinf
  have hc : chartCube.symm ≫ₕ chartId ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℝ) :=
    StructureGroupoid.compatible _ (Set.mem_insert_of_mem _ rfl) (Set.mem_insert _ _)
  have h10 : (𝓘(ℝ, ℝ) ∘ ⇑(chartCube.symm ≫ₕ chartId) ∘ 𝓘(ℝ, ℝ).symm) = cube.symm := by
    funext x
    rfl
  have hcd : ContDiffOn ℝ ∞ (cube.symm : ℝ → ℝ) univ := by
    have h1 : ContDiffOn ℝ ∞ (𝓘(ℝ, ℝ) ∘ ⇑(chartCube.symm ≫ₕ chartId) ∘ 𝓘(ℝ, ℝ).symm)
        (𝓘(ℝ, ℝ).symm ⁻¹' (chartCube.symm ≫ₕ chartId).source ∩ range 𝓘(ℝ, ℝ)) := hc.1
    rw [h10] at h1
    exact h1.mono fun x _ => ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, Set.mem_range_self _⟩
  have hd : DifferentiableAt ℝ (cube.symm : ℝ → ℝ) 0 :=
    (contDiffOn_univ.1 hcd).differentiable (by simp) 0
  have h0 : cube.symm 0 = 0 := by
    rw [Homeomorph.symm_apply_eq, cube_apply]
    norm_num
  have hg : (⇑cube.symm ^ 3 : ℝ → ℝ) = fun x => x :=
    funext fun x => cube.apply_symm_apply x
  have hder := hd.hasDerivAt.pow 3
  rw [hg, h0] at hder
  have h1 := hder.unique (hasDerivAt_id' (0 : ℝ))
  norm_num at h1

end CubeLine
