/-
On a manifold without boundary simplices smooth on the closed simplex extend to a neighbourhood.
-/
import Canon.Lemmas.Analysis.Seeley.Simplex
import Canon.Lemmas.Links2.SmoothBall.Extension
import Canon.Lemmas.Manifold.DeRhamPeriods.Flattening

/-!
# Smooth simplices of a manifold without boundary

A simplex `σ : Δ → M` may be called smooth if it is smooth on the closed simplex `Δ`, with
derivatives within `Δ`, or if it extends to a smooth map of an open neighbourhood of `Δ` to `M`.  If
`M` has no boundary, the two agree.

## Main results

* `Manifold.isSmoothOnSimplex_iff_isClassWithinSimplex`: the two notions agree without boundary.
-/

open AbstractSimplicialComplex Published2.SmoothBall Set
open scoped ContDiff Manifold Topology

universe u

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- **Smooth simplices of a manifold without boundary.**  A simplex is smooth on the closed standard
simplex exactly when it extends to a smooth map of an open neighbourhood to the manifold. -/
theorem isSmoothOnSimplex_iff_isClassWithinSimplex [CompleteSpace E] [IsManifold I ∞ M]
    [BoundarylessManifold I M] {k : ℕ} {σ : C(stdSimplex ℝ (Fin (k + 1)), M)} :
    IsSmoothOnSimplex I M k σ ↔ DeRhamPeriods.IsClassWithinSimplex I ∞ σ := by
  constructor
  · rintro ⟨U, g, -, hsub, hg, hσ⟩
    exact ⟨g, hg.mono hsub, hσ⟩
  rintro ⟨f, hf, hσ⟩
  obtain ⟨g, U, hU, hsub, hg, hgf⟩ := exists_contMDiffOn_extension_of_extChartAt
    (isCompact_stdSimplex ℝ (Fin (k + 1))) hf.continuousOn fun x hx => by
      obtain ⟨W, hW, hxW, hWs⟩ := mem_nhdsWithin.1 ((hf.continuousOn x hx).preimage_mem_nhdsWithin
        (extChartAt_source_mem_nhds (I := I) (f x)))
      have hface : closedFace (Finset.univ : Finset (Fin (k + 1))) = stdSimplex ℝ (Fin (k + 1)) :=
        ext fun y => ⟨fun h => h.1, fun h => ⟨h, fun i hi => (hi (Finset.mem_univ i)).elim⟩⟩
      obtain ⟨c, hc, hcf⟩ := SeeleyExtension.exists_contDiff_extension_closedFace
        (s := Finset.univ) (hface ▸ hx) (hW.mem_nhds hxW) (f := extChartAt I (f x) ∘ f) (by
          rw [hface, ← contMDiffOn_iff_contDiffOn]
          exact (contMDiffOn_extChartAt (x := f x)).comp (hf.mono inter_subset_left)
            fun y hy => by simpa only [mem_preimage, extChartAt_source] using hWs ⟨hy.2, hy.1⟩)
      obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hcf
      exact ⟨c, O, hOo, hxO, hc.contDiffOn, fun y hy => hO y hy.1 (hface ▸ hy.2)⟩
  exact ⟨U, g, hU, hsub, hg, fun x => (hgf x.2).trans (hσ x)⟩

end Manifold
