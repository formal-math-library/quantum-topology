/-
The deformed volume of a fundamental shadow link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.LinkVolume

/-!
# The deformed volume of a fundamental shadow link

For small parameters the complement of a fundamental shadow link has a hyperbolic structure in which
the meridians have the given holonomies, and all these structures have one volume.

## Main result

* `RefinedNotions.eventually_deformedLinkVolume_eq`
-/

open Filter Hyperbolic
open scoped Topology

noncomputable section

namespace RefinedNotions

/-- **The deformed volume of a fundamental shadow link.** For small parameters there are deformed
structures, and every one of them has the deformed volume. -/
theorem eventually_deformedLinkVolume_eq {g : ℕ} (D : FundamentalShadowLink g) :
    ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ),
      (∃ m, IsDeformedLinkStructure D.link a m) ∧ ∀ m, IsDeformedLinkStructure D.link a m →
        @deformedVolume.metricVolume _ m = deformedLinkVolume D.link a := by
  filter_upwards [D.eventually_metricVolume_eq, D.eventually_deformedLinkVolume_eq_metricVolume,
    D.eventually_nonempty_blockModel] with a h1 h2 ⟨B⟩
  refine ⟨B.exists_isDeformedLinkStructure.imp fun m hm => hm.1, fun m hm => ?_⟩
  have := B.toSpace.secondCountableTopology
  obtain ⟨m', h3, h4, -, h5, h6⟩ := hm.exists_isConeManifold
  rw [h2 B, h1 B m' h3 h4 h5, h6]

end RefinedNotions
