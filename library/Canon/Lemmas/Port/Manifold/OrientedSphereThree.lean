import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.Oriented
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation

/-!
# The oriented three-sphere as a closed oriented manifold
-/

noncomputable section

open Module

namespace Port

/-- The three-sphere with the orientation that bounds the ball, as a closed oriented manifold. -/
def orientedSphereThree : ClosedOrientedManifold 3 :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  { carrier := SphereThree
    orientation := ManifoldOrientation.sphere 3 }

end Port

end
