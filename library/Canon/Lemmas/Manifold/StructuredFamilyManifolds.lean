import Canon.Geometry.Manifold.StructuredManifold.FamilySite
import Canon.Lemmas.Manifold.StructuredSiteManifolds

/-!
# Families of manifolds over the site of smooth manifolds

A family of the site of smooth manifolds with a submersion in the covering sense gives a family of
the structured site of manifolds with the same projection, so the plane over the point and over
the line are families there, and so are the trivial families of the plane and the line.
-/

open CategoryTheory Limits
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace StructuredSite

open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity

/-- A submersion of the site of manifolds is a submersion of the structured site of manifolds. -/
theorem isSubmersion_manifolds {d : ℕ} {A B : manSite.C} (f : A ⟶ B)
    (hf : StructuredManifoldSite.IsSubmersion d f) :
    StructuredSite.IsSubmersion manifolds d (X := A) (Y := B) f := by
  intro x
  obtain ⟨N, k, hk, -, hx⟩ := isLocallyOpen_of_mem hf x
  obtain ⟨V, j, a, ⟨ha, D, U, b, e, hD, hU, hb, hfac⟩, rfl⟩ := hk
  obtain ⟨z, rfl⟩ := hx
  exact ⟨V, a, U, b, D, e, ha, ⟨(manifolds.reduction.map j) z, rfl⟩, hb, hD, hU, hfac⟩

/-- A family of the site of manifolds as a family of the structured site of manifolds. -/
abbrev familyOfManifolds {d : ℕ} (X : manSite.FEmb d) : manifolds.FEmb d where
  total := X.obj.obj.left
  base := X.obj.obj.right
  proj := X.obj.obj.hom
  isSubmersion := isSubmersion_manifolds _ X.obj.property.1
  cartesian_base := X.obj.property.2

/-- The plane over the point. -/
abbrev planePointFamily : manifolds.FEmb 2 :=
  familyOfManifolds planeOverPoint

/-- The plane over the line, by the second coordinate. -/
abbrev planeLineFamily : manifolds.FEmb 1 :=
  familyOfManifolds planeOverLine

/-- The point as a cartesian space of the site of manifolds. -/
abbrev pointCart : manifolds.StCart :=
  ⟨point, 0, point_isDiffeomorphicEuclidean_zero⟩

/-- The line as a cartesian space of the site of manifolds. -/
abbrev lineCart : manifolds.StCart :=
  ⟨line, 1, ⟨lineDiffeo⟩⟩

end StructuredSite

end Manifold

end
