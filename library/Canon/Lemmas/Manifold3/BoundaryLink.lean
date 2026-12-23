/-
Boundary links of the three-sphere.
-/
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Manifold3.FiniteType

/-!
# Boundary links of the three-sphere

Every knot of the three-sphere is a boundary link, because it has a Seifert surface.  The image in
the three-sphere of a boundary link of `ℝ³` is a boundary link: the inverse of the stereographic
projection carries disjoint Seifert surfaces to disjoint ones.

## Main statements

* `Knot.Link.isBoundaryLink_sphere`: every knot of the three-sphere is a boundary link.
* `Knot.Link.IsBoundaryLink.toSphere`: boundary links of `ℝ³` are boundary links of the sphere.
-/

open scoped Manifold ContDiff
open Metric

namespace Knot.Link

/-- **Every knot of the three-sphere is a boundary link**: it has a Seifert surface. -/
theorem isBoundaryLink_sphere (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    K.IsBoundaryLink := by
  obtain ⟨F, hF⟩ := exists_isSeifertSurface_sphere K
  have hK (i : Fin 1) : K.component i = K := Link.ext fun j t => by
    rw [Subsingleton.elim i j]
    rfl
  exact ⟨fun _ => F, fun i => (hK i).symm ▸ hF, fun i j h => absurd (Subsingleton.elim i j) h⟩

/-- The image in the three-sphere of a boundary link of `ℝ³` is a boundary link. -/
theorem IsBoundaryLink.toSphere {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsBoundaryLink) : L.toSphere.IsBoundaryLink := by
  obtain ⟨F, hF, hd⟩ := h
  exact ⟨fun i => stereoInv '' F i, fun i => toSphere_component L i ▸ (hF i).toSphere,
    fun i j hij => (Set.disjoint_image_iff stereoInv_injective).2 (hd hij)⟩

end Knot.Link
