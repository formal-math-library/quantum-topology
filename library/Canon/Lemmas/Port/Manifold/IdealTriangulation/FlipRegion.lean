import Canon.Lemmas.Port.Manifold.IdealTriangulation.QuadChart
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Canon.Lemmas.Port.Manifold.IdealTriangulation.OpenFace
import Canon.Lemmas.Port.Manifold.IdealTriangulation.IdealArc
import Canon.Lemmas.Port.Notions.Manifold.Surface.IdealTriangulation
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Canon.Lemmas.Port.Manifold.Isotopy.Orientation
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Connected.Basic
import Canon.Lemmas.Port.Skein.ChekhovFock.Adjacency

/-!
# The region of an exchanged edge

Let a homeomorphism isotopic to the identity match all edges but one of two triangulations. Then
it matches the regions of the two remaining edges and the other open faces. Either the two edges
are boundary edges and are matched too, or both are interior edges, and then both lie on two sides
of one face or both separate two faces.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace Port

namespace IdealTriangulation

variable {S : MarkedSurface}

/-- Open faces consist of interior points. -/
lemma isInteriorPoint_of_mem_openFace (T : IdealTriangulation S) {f : Fin T.numFaces}
    {x : S.carrier} (hx : x ∈ T.openFace f) : (𝓡∂ 2).IsInteriorPoint x := by
  obtain ⟨z, hz, rfl⟩ := hx
  have ho : IsOpen stdTriangleInterior := interior_stdTriangle ▸ isOpen_interior
  exact isInteriorPoint_of_plane_injOn ho
    ((T.face_continuousOn f).mono (interior_stdTriangle ▸ interior_subset)) (T.face_injOn f) hz

end IdealTriangulation

end Port

end
