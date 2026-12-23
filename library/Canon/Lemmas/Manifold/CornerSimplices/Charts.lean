/-
Simplices that are smooth on the closed simplex, in charts.
-/
import Canon.Lemmas.Analysis.Seeley.Simplex
import Canon.Lemmas.Manifold.DeRhamPeriods.Flattening

/-!
# Smooth simplices of a manifold with boundary, in charts

A map of the closed standard simplex to a manifold, which may have a boundary, is smooth there
exactly when, near every point, its coordinates extend to smooth functions on the space around the
simplex.

## Main result

* `Manifold.DeRhamPeriods.isClassWithinSimplex_iff_extChartAt`
-/

open AbstractSimplicialComplex Set
open scoped ContDiff Manifold Topology

universe u

namespace Manifold.DeRhamPeriods

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- **Smooth simplices in charts.**  A simplex is smooth on the closed standard simplex exactly when
near every point its coordinates extend to a smooth map to the model vector space. -/
theorem isClassWithinSimplex_iff_extChartAt [CompleteSpace E] [IsManifold I ∞ M] {k : ℕ}
    {σ : C(stdSimplex ℝ (Fin (k + 1)), M)} :
    IsClassWithinSimplex I ∞ σ ↔ ∀ x : stdSimplex ℝ (Fin (k + 1)),
      ∃ c : (Fin (k + 1) → ℝ) → E, ContDiff ℝ ∞ c ∧
        ∀ᶠ y : stdSimplex ℝ (Fin (k + 1)) in 𝓝 x, extChartAt I (σ x) (σ y) = c y := by
  classical
  have hface : closedFace (Finset.univ : Finset (Fin (k + 1))) = stdSimplex ℝ (Fin (k + 1)) :=
    ext fun y => ⟨fun h => h.1, fun h => ⟨h, fun i hi => (hi (Finset.mem_univ i)).elim⟩⟩
  refine ⟨fun ⟨f, hf, hσ⟩ x => ?_, fun h => ?_⟩
  · obtain ⟨W, hW, hxW, hWs⟩ := mem_nhdsWithin.1 ((hf.continuousOn x x.2).preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds (I := I) (f x)))
    obtain ⟨c, hc, hcf⟩ := SeeleyExtension.exists_contDiff_extension_closedFace
      (s := Finset.univ) (hface.ge x.2) (hW.mem_nhds hxW) (f := extChartAt I (f x) ∘ f) (by
        rw [hface, ← contMDiffOn_iff_contDiffOn]
        exact (contMDiffOn_extChartAt (x := f x)).comp (hf.mono inter_subset_left)
          fun y hy => by simpa only [mem_preimage, extChartAt_source] using hWs ⟨hy.2, hy.1⟩)
    refine ⟨c, hc, (continuous_subtype_val.tendsto x).eventually hcf |>.mono fun y hy => ?_⟩
    rw [← hσ x, ← hσ y]
    exact (hy (hface.ge y.2)).symm
  · let g : (Fin (k + 1) → ℝ) → M := fun y =>
      if h : y ∈ stdSimplex ℝ (Fin (k + 1)) then σ ⟨y, h⟩ else σ (stdSimplex.vertex 0)
    have hg : ∀ y : stdSimplex ℝ (Fin (k + 1)), g y.1 = σ y := fun y => dif_pos y.2
    refine ⟨g, fun x hx => contMDiffWithinAt_iff_target.2 ⟨?_, ?_⟩, hg⟩
    · rw [continuousWithinAt_iff_continuousAt_domRestrict _ hx]
      exact (σ.continuous.congr fun y => (hg y).symm).continuousAt
    · obtain ⟨c, hc, hcσ⟩ := h ⟨x, hx⟩
      refine (hc.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hx).contMDiffWithinAt
      refine (eventually_nhds_subtype_iff _ ⟨x, hx⟩ fun y => (extChartAt I (g x) ∘ g) y = c y).1
        (hcσ.mono fun y hy => ?_)
      rw [Function.comp_apply, hg y, show g x = σ ⟨x, hx⟩ from hg ⟨x, hx⟩]
      exact hy

end Manifold.DeRhamPeriods
