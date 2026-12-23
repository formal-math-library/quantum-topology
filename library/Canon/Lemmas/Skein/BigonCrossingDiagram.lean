/-
The crossing rule of stated diagrams on two arcs of the bigon.
-/
import Canon.Lemmas.Skein.BigonCrossingPosition
import Canon.Lemmas.Skein.DiagramPictures
import Canon.Skein.DiagramRewriting

/-!
# The crossing rule on two arcs of the bigon

The crossing of two arcs of the bigon and its two smoothings
(`Canon.Lemmas.Skein.BigonCrossingPosition`) differ by the skein relation in a disc of the
surface, in the sense of the rewriting rules for stated diagrams
(`Skein.StatedTangle.IsDiagramCrossing`): the crossing rule applies to a diagram all of whose
strands are arcs with stated ends.

## Main statement

* `Skein.Bigon.isDiagramCrossing_crossTangle`: the crossing and its smoothings differ by the
  skein relation in a disc of the surface.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

namespace Bigon

/-- **The crossing of two arcs of the bigon over a disc.**  In the bigon, the crossing of the
two arcs over the graphs `x = xi y` and `x = xi (-y)` and its two smoothings differ by the skein
relation in a disc of the surface: the chart is `(u, v) ↦ (sigmoid (u - v), u + v)` and the
heights are not changed. -/
theorem isDiagramCrossing_crossTangle (σ : Fin 2 → Bool → ℤˣ) :
    StatedTangle.IsDiagramCrossing orientation (crossTangle σ) (zeroTangle σ) (inftyTangle σ) := by
  have hball : diagramChart crossDisc id = crossBall := by
    funext p
    simp [diagramChart, crossDisc, crossBall]
  refine ⟨crossDisc, id, ⟨contMDiff_crossDisc, preserves_crossDisc, injective_crossDisc.injOn⟩,
    ⟨contDiff_id, fun h => by simp⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hball]
    exact exists_crossStrip_crossBall σ
  · rw [hball, standardDisc_eq]
    exact crossTangle_inter_cylinder σ
  · rw [hball, standardDisc_eq]
    exact zeroTangle_inter_cylinder σ
  · rw [hball, standardDisc_eq]
    exact inftyTangle_inter_cylinder σ
  · rw [standardDisc_eq]
    exact crossTangle_diff_zeroTangle_cylinder σ
  · rw [standardDisc_eq]
    exact crossTangle_diff_inftyTangle_cylinder σ
  · rw [crossTangle_snd, zeroTangle_snd]
  · rw [crossTangle_snd, inftyTangle_snd]

end Bigon

end Skein
