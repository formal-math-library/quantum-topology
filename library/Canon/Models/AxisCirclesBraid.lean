/-
Space without a line: a circle around the line and a circle beside it are not related by
insertions of pure braids.
-/
import Canon.Lemmas.Clasper.BraidWinding
import Canon.Models.AxisCircles

/-!
# Circles in space without a line and insertions of pure braids

Space without the vertical axis is a connected 3-manifold (`Clasper.isConnected_offAxis`, in
`Canon.Models.AxisCircles`).  The insertion of a pure braid changes a link inside a cylinder
only, on which the angle about the axis is a continuous real function, so a closed component of
two links related by a pure braid, or of two `P'_k`-equivalent links, goes equally often around
the axis (`Clasper.Link.IsRelatedByBraid.sameWinding`,
`Clasper.Link.PEquivalentUpToIsotopy.sameWinding`).  The unit circle around the axis and a unit
circle beside the axis are therefore related by no pure braid and are `P'_k`-equivalent for
no `k`.

## Main results

* `Clasper.not_isRelatedByBraid_roundCircle_sideCircle`,
  `Clasper.not_pEquivalentUpToIsotopy_roundCircle_sideCircle`.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- **A circle around a line and a circle beside it are related by no pure braid.**  In space
without the vertical axis, a connected 3-manifold, the unit circle around the axis and the unit
circle about the point `(3, 0, 0)` are related, up to ambient isotopy, by no pure braid on any
number of strands, for any orientation: a closed component of two links so related goes equally
often around the axis. -/
theorem not_isRelatedByBraid_roundCircle_sideCircle
    (o : Manifold.Orientation (𝓡 3) offAxis) {n : ℕ} (b : Braid.PureBraidGroup n) :
    ¬ Link.IsRelatedByBraid o roundCircle sideCircle b := fun h =>
  not_sameWinding_roundCircle_sideCircle (h.sameWinding continuous_axisAngle 0)

/-- **A circle around a line and a circle beside it are not `P'_k`-equivalent.**  In space
without the vertical axis, a connected 3-manifold, the unit circle around the axis and the unit
circle about the point `(3, 0, 0)` are `P'_k`-equivalent up to ambient isotopy for no `k`:
a closed component of two such links goes equally often around the axis. -/
theorem not_pEquivalentUpToIsotopy_roundCircle_sideCircle (k : ℕ) :
    ¬ Link.PEquivalentUpToIsotopy k roundCircle sideCircle := fun h =>
  not_sameWinding_roundCircle_sideCircle (h.sameWinding continuous_axisAngle 0)

end Clasper
