import Canon.Manifold3.SolidTorusTheorem.Statements
import Canon.Lemmas.Port.Knot.CompanionTorus.TorusTheorem
import Canon.Lemmas.Port.Manifold.Smoothing.Straightening

/-!
# The solid torus theorem: the proof

A bicollared torus is made regular by straightening handles of index at most three, and then
bounds a tube by the smooth argument; the boundary of the standard solid torus is the set of its
points whose second coordinate has norm one.
-/

open Topology

-- the complex numbers take their metric from the normed field, as in the statement
attribute [local instance 10000] NormedField.toNormedCommRing

namespace Manifold3

/-- Alexander's solid torus theorem for bicollared tori of the 3-sphere.

Route: straightening of handles of index at most three (`Port.Smoothing.handleStraightens`), a
thick meridian disc on one side of the regular collar
(`Port.exists_thickDisc_of_regular_bicollar`) and the tube that it gives
(`Port.exists_tube_of_bicollared_torus`). -/
theorem exists_solidTorus_of_bicollared_torus_proved
    (e : (Circle × Circle) × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (he : IsOpenEmbedding e) :
    ∃ τ : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding τ ∧
        τ '' {p | ‖(p.2 : ℂ)‖ = 1} = Set.range fun x => e (x, 0) := by
  obtain ⟨τ, hτ, hτb⟩ :=
    Port.exists_tube_of_bicollared_torus Port.Smoothing.handleStraightens he
  refine ⟨τ, hτ.isEmbedding, ?_⟩
  rw [← hτb]
  congr 1
  ext p
  constructor
  · exact fun hp => ⟨(p.1, ⟨p.2, by simpa [Submonoid.unitSphere] using hp⟩), rfl⟩
  · rintro ⟨q, rfl⟩
    exact Circle.norm_coe q.2

end Manifold3
