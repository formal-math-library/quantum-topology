/-
The stages of a hierarchy that the certificate of knottedness runs through.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Counting
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Level
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Curve
import Canon.Lemmas.NormalSurfaces.Knottedness.DiscLinks
import Canon.Lemmas.NormalSurfaces.Knottedness.EndTest
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.EmbeddedRegions
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariants

/-!
# Good stages

The stages of a hierarchy of the exterior of a knot: cells bounded by spheres with capped
vertices, steady bridges, disc links, regular boundary, exact with connected boundary, marks on
seams without loose ends, useful, and no region meeting an edge twice. These are what the existence
of the next surface and the fall of the potential need.

## Main definitions

* `PatternedComplex.IsGoodStage`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

variable (C : PatternedComplex)

/-- A stage of a hierarchy in which every disc crossing the pattern at most three times is
trivial. -/
structure IsGoodStage : Prop where
  /-- The cells are balls. -/
  spherical : C.IsSpherical
  /-- Every corner of a cell is on a lake or a cap. -/
  capped : C.IsVertexCapped
  /-- No edge has one region on both sides. -/
  bridgeless : C.IsBridgeless
  /-- Bridges are inside the complex. -/
  steady : C.HasSteadyBridges
  /-- Lakes do not meet caps along edges of the boundary. -/
  separateCaps : C.HasSeparateCaps
  /-- Every vertex is one point of the boundary. -/
  regular : C.HasRegularVertices
  /-- The links of the vertices are discs. -/
  discLinks : C.HasDiscLinks
  /-- The caps make spheres. -/
  sphereCaps : C.HasSphereCaps
  /-- Each component has one boundary component of lakes. -/
  connectedBoundary : C.HasConnectedBoundary
  /-- Closed surfaces separate. -/
  exact : C.IsExact (ZMod 2)
  /-- The pattern runs along seams only. -/
  marksOnSeams : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake
  /-- The pattern has no loose end. -/
  closedMarks : C.HasClosedMarks
  /-- Discs crossing the pattern at most three times are trivial. -/
  useful : C.IsUseful
  /-- No glued region meets an edge twice. -/
  embedded : C.HasEmbeddedRegions

end NormalSurfaces.Knottedness.PatternedComplex
