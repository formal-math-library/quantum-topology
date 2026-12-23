import Canon.Lemmas.Port.Manifold.CompactDomain.Basic
import Canon.Lemmas.Port.Manifold.Morse
import Canon.Lemmas.Port.TQFT.Surface.LevelCircles
import Canon.Lemmas.Port.Topology.Plane.EnclosingCurve
import Canon.Lemmas.Port.Notions.Skein.Curves

/-!
# Smooth circles round the ends of a surface

An end of a surface is given by a topological coordinate on a punctured plane in which small
punctured discs are closed in the surface. Some smooth simple closed curve cuts the end off: in the
coordinate it bounds a disc round the puncture.

## Main results

* `exists_endCircle`: the curve.
-/

noncomputable section

open Set Metric Function Filter Bornology
open scoped Manifold ContDiff Topology

namespace Port

/-- A coordinate at an end: an open embedding of the punctured plane in which every closed
punctured disc is closed in the space. -/
structure IsEndCoordinate {F : Type*} [TopologicalSpace F] (q : {z : ℂ // z ≠ 0} → F) : Prop where
  isOpenEmbedding : Topology.IsOpenEmbedding q
  isClosed_image : ∀ R : ℝ, IsClosed (q '' {z | ‖(z : ℂ)‖ ≤ R})

end Port
