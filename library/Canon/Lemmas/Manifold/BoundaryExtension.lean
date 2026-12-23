/-
Smooth extensions of functions on the boundary.
-/
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Extensions of functions on the boundary

A smooth function on the boundary of a compact manifold with boundary is the restriction of a
smooth function: it is carried along a collar and cut off.

## Main results

* `Manifold.exists_contMDiff_boundary_extension`: the extension.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Manifold

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

/-- A smooth function on the boundary extends to a smooth function on the manifold. -/
theorem exists_contMDiff_boundary_extension {g : (𝓡∂ (m + 1)).boundary M → ℝ}
    (hg : letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
        BoundaryChart.boundaryChartedSpace (m + 1) M
      ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ g) :
    ∃ G : M → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ G ∧ ∀ y : (𝓡∂ (m + 1)).boundary M, G y = g y := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
    BoundaryChart.boundaryChartedSpace (m + 1) M
  have : CompactSpace ((𝓡∂ (m + 1)).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨c, hloc, hopen, hc0, -⟩ := exists_collar_boundary_halfSpace (m := m) (M := M)
  let f : EuclideanHalfSpace 1 × (𝓡∂ (m + 1)).boundary M → ℝ := fun p =>
    (1 - Real.smoothTransition (halfLineCoord p.1)) * g p.2
  have hf : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) ∞ f :=
    ((contMDiff_const.sub (Real.smoothTransition.contDiff.contMDiff.comp
      contMDiff_halfLineCoord)).comp contMDiff_fst).mul (hg.comp contMDiff_snd)
  refine ⟨extend c f 0, contMDiff_extend_zero hloc hopen.injective hf
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image continuous_halfLineMk |>.prod isCompact_univ)
    fun p hp => ?_, fun y => ?_⟩
  · have h : 1 ≤ halfLineCoord p.1 := (not_le.1 fun h => hp
      ⟨⟨_, ⟨halfLineCoord_nonneg _, h⟩, halfLineMk_coord _⟩, mem_univ _⟩).le
    simp [f, Real.smoothTransition.one_of_one_le h]
  · rw [← hc0 y, hopen.injective.extend_apply]
    simp [f, halfLineCoord_mk_of_nonneg le_rfl, Real.smoothTransition.zero]

end Manifold
