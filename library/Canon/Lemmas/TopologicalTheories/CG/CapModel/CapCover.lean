/-
The orientation and the infinite cyclic covering of a cap.
-/
import Canon.Lemmas.CassonGordon.Twisted.BoundaryModel
import Canon.Lemmas.CassonGordon.Twisted.ConvexModel
import Canon.Lemmas.CassonGordon.Twisted.Cover
import Canon.Lemmas.TopologicalTheories.CG.Assembly.PieceOrientation
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Cycle

/-!
# The covering of the interior of a cap

A compact oriented topological 4-manifold bounded by a fundamental cycle has a relative fundamental
cycle with that boundary, whose negative orients the interior, and an integral cocycle has an
infinite cyclic covering over the interior.

## Main results

* `FarTopology.CG.exists_capCover`: these data, in the form the cap step takes.
-/

open Set Topology AlgebraicTopology TopManifold TopManifold.IsRhoInvariant
open Knot.CassonGordon
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.CG

variable {N C : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [ConnectedSpace N] [TopologicalSpace C] [T2Space C] [CompactSpace C]
  [ConnectedSpace C] {iC : C(N, C)}

/-- **The orientation and the covering of the interior of a cap.** -/
theorem exists_capCover (hC : IsTopologicalManifold 4 C) (μ : Orientation 4 C)
    (hiC : IsEmbedding iC) (hib : range iC = boundary 4 C)
    {oN : Manifold.Orientation (𝓡 3) N} {zN : singularChain N 3}
    (hzN : Manifold.IsFundamentalCycle oN zN) {aC : singularCochain C ℤ 1}
    (haC : aC ∈ singularCocyclesB ℤ C ℤ 1) :
    ∃ zC bC : singularChain C 4, IsRelativeFundamentalCycle zC ∧
      bC ∈ singularChainsIn C (boundary 4 C) 4 ∧
      singularChainBoundary C 4 zC =
        singularChainPush 3 iC zN + singularChainBoundary C 4 bC ∧
      ∃ OC : singularChain ↥(range iC)ᶜ 4 → ↥(range iC)ᶜ → Prop, IsOrientation OC ∧
        (∀ c w, OC c w → HomologousRel {(w : C)}ᶜ
          (singularChainPush 4 (subsetInclusion (range iC)ᶜ) c) (-zC)) ∧
        ∃ (E : Type) (_ : TopologicalSpace E) (_ : AddAction ℤ E) (pC : C(E, ↥(range iC)ᶜ))
          (b : E → ℤ), IsAddQuotientCoveringMap pC ℤ ∧
          IsCocycleCover
            (fun e => aC (singularSimplexMap 1 (subsetInclusion (range iC)ᶜ) e)) pC b ∧
          ∀ (j : ℤ) e, b (j +ᵥ e) = j + b e := by
  obtain ⟨z, bC, hz, hbC, heC⟩ := Rho.exists_boundingCycle hC μ hiC hib hzN
  have hA : IsClosed (range iC) := hib ▸
    isClosed_boundary_of_forall_exists_chart fun x => hC.exists_halfSpace_chart x
  obtain ⟨OC, hOC, hOCz⟩ :=
    exists_isOrientation_compl hC hz (s := -1) (by simp) hA hib.symm.subset
  refine ⟨z, bC, hz, hbC, heC, OC, hOC,
    fun c w h => by simpa using (hOCz c w).1 h, ?_⟩
  choose ch hch _ using id hOC
  let csU : ChartedSpace (EuclideanSpace ℝ (Fin 4)) ↥(range iC)ᶜ :=
    { atlas := range ch, chartAt := ch, mem_chart_source := hch,
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  have hUm := convexModel_manifold (M := ↥(range iC)ᶜ) (𝓡 4)
  have := locallyPathConnectedSpace_of_convexModel hUm
  have ha := (singularCocycleMap ℤ ℤ 1 (subsetInclusion (range iC)ᶜ) ⟨aC, haC⟩).2
  obtain ⟨E, tE, aE, p, b, hp, hb, hbt⟩ := exists_isCocycleCover ha (exists_primitive_near hUm ha)
  exact ⟨E, tE, aE, p, b, hp, hb, hbt⟩

end FarTopology.CG

end
