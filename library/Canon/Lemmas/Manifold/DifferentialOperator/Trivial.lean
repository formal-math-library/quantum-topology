/-
Smooth sections of trivial bundles, and their smooth inner products.
-/
import Canon.Geometry.Manifold.DifferentialOperator.FormalAdjoint
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Trivial bundles

* `Manifold.mem_contMDiffSections_trivial_iff`: the smooth sections of a trivial bundle are the
  smooth functions.
* A trivial bundle with an inner product on its fibre is a smooth Hermitian bundle.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {𝕜 : Type*} [RCLike 𝕜]

/-- The smooth sections of a trivial bundle are the smooth functions. -/
theorem mem_contMDiffSections_trivial_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    {s : M → F} :
    s ∈ contMDiffSections I 𝕜 F (Bundle.Trivial M F) ↔ ContMDiff I 𝓘(ℝ, F) ∞ s := by
  refine forall_congr' fun x₀ => ?_
  rw [contMDiffAt_section]
  simp [Bundle.Trivial.trivialization, Bundle.Trivial.homeomorphProd, Bundle.TotalSpace.toProd]

/-- A trivial bundle with an inner product on its fibre is a smooth Hermitian bundle. -/
instance isSmoothHermitianBundle_trivial {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] :
    IsSmoothHermitianBundle I 𝕜 F (Bundle.Trivial M F) where
  contMDiff_inner s t := (contDiff_inner (𝕜 := 𝕜) (n := ∞)).comp_contMDiff
    ((mem_contMDiffSections_trivial_iff.1 s.2).prodMk_space (mem_contMDiffSections_trivial_iff.1 t.2))

end Manifold
