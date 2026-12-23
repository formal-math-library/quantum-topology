/-
Alexander's solid torus theorem for bicollared tori of the 3-sphere.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The solid torus theorem

The 3-sphere is the unit sphere of `ℝ⁴` and the solid torus is `S¹ × D²`, with `D²` the closed
unit disc of `ℂ`; its boundary torus consists of the points whose second coordinate has norm `1`.
-/

open Topology

namespace Manifold3

/-- Alexander's solid torus theorem: every bicollared torus in the 3-sphere is the boundary of an
embedded solid torus.  The handle-straightening property of smoothing theory for handles of index
at most three, on which the classical proof in the topological category rests, is not taken as a
hypothesis: it is a theorem in dimension three, so the statement holds without it.

Catalogue: qt-thm-w-port-exists-tube-of-bicollared-torus -/
theorem exists_solidTorus_of_bicollared_torus
    (e : (Circle × Circle) × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (he : IsOpenEmbedding e) :
    ∃ τ : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding τ ∧
        τ '' {p | ‖(p.2 : ℂ)‖ = 1} = Set.range fun x => e (x, 0) := sorry

end Manifold3
