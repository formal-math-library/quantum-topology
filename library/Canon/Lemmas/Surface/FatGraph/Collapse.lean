/-
Collapsing an edge of a fat graph is induced by a homeomorphism of the thickenings.
-/
import Canon.Lemmas.Surface.FatGraph.Collapse.EdgeMap
import Canon.Lemmas.Surface.FatGraph.Collapse.Squeeze
import Canon.Lemmas.Surface.FatGraph.InducedMap

/-!
# Collapsing edges

The squeeze of the strips of an edge which is collapsed and the collapse of the edge inside the
thickening are two maps with the same factorisations, so they differ by a homeomorphism of the
thickenings, which on the graph is homotopic to the map of graphs.

* `Surface.FatGraph.WalkMap.IsEdgeCollapse.exists_isInducedBy`: collapses are induced.
-/

noncomputable section

namespace Surface

namespace FatGraph

variable {G H : FatGraph} {w : WalkMap G H} {e : G.Dart}

/-- Collapsing an edge which is no loop is induced by a homeomorphism of the thickenings. -/
theorem WalkMap.IsEdgeCollapse.exists_isInducedBy (hw : w.IsEdgeCollapse e) :
    ∃ Φ, w.IsInducedBy Φ := by
  obtain ⟨F, hF⟩ := w.exists_isSpaceMap
  obtain ⟨q, hqs, hqe, hqF, hqu⟩ := hw.exists_squeeze hF
  obtain ⟨p, hps, hpe, hpid, hpu⟩ := exists_collapseMap hw.not_loop
  obtain ⟨g, hg⟩ := hpu q hqe
  obtain ⟨f, hf⟩ := hqu p hpe
  have hgf : ∀ y, g (f y) = y := fun y => by
    obtain ⟨z, rfl⟩ := hqs y
    rw [show f (q z) = p z from DFunLike.congr_fun hf z]
    exact DFunLike.congr_fun hg z
  have hfg : ∀ x, f (g x) = x := fun x => by
    obtain ⟨z, rfl⟩ := hps x
    rw [show g (p z) = q z from DFunLike.congr_fun hg z]
    exact DFunLike.congr_fun hf z
  let Φ : G.Thickening ≃ₜ H.Thickening :=
    { toFun := g
      invFun := f
      left_inv := hfg
      right_inv := hgf
      continuous_toFun := g.continuous
      continuous_invFun := f.continuous }
  refine ⟨Φ, F, hF, ?_⟩
  rw [hqF, ← hg]
  exact ContinuousMap.Homotopic.comp
    (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl g) hpid)
    (ContinuousMap.Homotopic.refl G.toThickening)

end FatGraph

end Surface

end
