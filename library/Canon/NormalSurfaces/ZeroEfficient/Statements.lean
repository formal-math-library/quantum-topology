/-
Almost normal 2-spheres in 0-efficient triangulations: statements.
-/
import Canon.NormalSurface.Gluing
import Canon.TopManifold.Closed
import Canon.TopManifold.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Almost normal spheres in 0-efficient triangulations

The two directions of the criterion of Rubinstein and Thompson.  The manifold is the space of a
gluing of finitely many tetrahedra along their faces, with any number of vertices, in which every
normal 2-sphere is the linking sphere of a vertex.
-/

open Metric TetrahedralGluing

namespace NormalSurfaces

/-- Let finitely many tetrahedra, glued along their faces in pairs by affine maps, form a closed,
connected, orientable 3-manifold in which every normal 2-sphere links a vertex.  If some almost
normal surface of the triangulation with no tube between parallel discs is a 2-sphere, the
manifold is the 3-sphere.

Convention: a tube joins discs of different types, stated as ¬ HasParallelTube since IsAlmostNormalSurface allows parallel ones, as the definition read literally does; tubes are straight, hence unknotted.

Catalogue: qt-thm-w-step-almost-normal-sphere-gives-sphere -/
theorem homeomorph_sphere_of_almostNormal_sphere {n : ℕ}
    (g : TetrahedralGluing (Fin n)) [ConnectedSpace g.space]
    (hM : TopManifold.IsClosedManifold 3 g.space)
    (hO : Nonempty (TopManifold.Orientation 3 g.space))
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    (hS : ∃ S : Set g.space, g.IsAlmostNormalSurface S ∧ ¬ g.HasParallelTube S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  sorry

/-- Let finitely many tetrahedra, glued along their faces in pairs by affine maps, form a closed,
connected, orientable 3-manifold in which every normal 2-sphere links a vertex.  If the manifold
is the 3-sphere, it contains an almost normal surface that is a 2-sphere and has no tube between
parallel discs.

Convention: a tube joins discs of different types, stated as ¬ HasParallelTube since IsAlmostNormalSurface allows parallel ones, as the definition read literally does; tubes are straight, hence unknotted.

Catalogue: qt-thm-w-step-sphere-contains-almost-normal-sphere -/
theorem exists_almostNormal_sphere_of_homeomorph_sphere {n : ℕ}
    (g : TetrahedralGluing (Fin n)) [ConnectedSpace g.space]
    (hM : TopManifold.IsClosedManifold 3 g.space)
    (hO : Nonempty (TopManifold.Orientation 3 g.space))
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    (h : Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ S : Set g.space, g.IsAlmostNormalSurface S ∧ ¬ g.HasParallelTube S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  sorry

end NormalSurfaces
