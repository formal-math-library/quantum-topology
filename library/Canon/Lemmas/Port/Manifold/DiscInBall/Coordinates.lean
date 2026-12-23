import Canon.Lemmas.Port.Manifold.HalfSpace
import Canon.Lemmas.Port.Manifold.TopologicalManifold
import Canon.Lemmas.Port.Topology.LocalDimension
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinates for discs in the ball

Three-space as the plane times a line, with the standard band about the equator of the unit
sphere and its extension along rays outside the ball.
-/

noncomputable section

open Set Metric

namespace Port.DiscInBall

/-- Euclidean three-space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

end Port.DiscInBall
