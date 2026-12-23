import Canon.Bridge.Proofs.Manifold.BoundaryJoin.Weighted
import Canon.Export.TQFT.BoundaryRelation

/-!
# The image of a Lagrangian under a linear relation

The library has a second image of a subspace under a linear relation inside its proofs, for real
vector spaces. It is the official one, so the join of two surfaces along discs carries the
Lagrangian of the disjoint union to that of the connected sum in the official sense, too.
-/

open scoped Manifold
open CategoryTheory MonoidalCategory Canon Canon.BoundaryJoin Canon.ExtendedSurface

namespace SharedLemmasB

/-- The two images of a subspace under a linear relation of real vector spaces are equal. -/
theorem relationImage_eq_relationImage {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (N : Submodule ℝ (V × W)) (L : Submodule ℝ V) :
    Canon.relationImage N L = Export.relationImage N L := by
  ext w
  simp [Canon.relationImage, Export.relationImage]

/-- The join of two surfaces along discs carries their Lagrangians to the one of the connected
sum. -/
theorem relationImage_joinHom {S S' : ExtendedSurface} {F : ClosedOrientedManifold 2}
    {iL : Plane → S.surface.carrier} {iR : Plane → S'.surface.carrier}
    {ψ₁ : puncturedAt (𝓡 2) (iL 0) → F.carrier} {ψ₂ : puncturedAt (𝓡 2) (iR 0) → F.carrier}
    (h : IsOrientedConnectedSumBy S.surface.orientation S'.surface.orientation F.orientation iL iR
      ψ₁ ψ₂) :
    Export.relationImage (relation (joinHom h).bordism) (S ⊗ S').lagrangian =
      (sumSurface h).lagrangian :=
  (relationImage_eq_relationImage _ _).symm.trans (BoundaryJoin.relationImage_joinHom h)

end SharedLemmasB
