import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.SphereOrientation

/-!
# The oriented three-sphere as a closed oriented manifold
-/

noncomputable section

open Module

namespace Canon

/-- The three-sphere with the orientation that bounds the ball, as a closed oriented manifold. -/
def orientedSphereThree : ClosedOrientedManifold 3 :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  { carrier := SphereThree
    orientation := ManifoldOrientation.sphere 3 }

end Canon

end
