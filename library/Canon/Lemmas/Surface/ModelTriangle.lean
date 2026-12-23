/-
A model ideal triangle in every universe.
-/
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Surface.IdealTriangle

/-!
# The model ideal triangle

The stated skein algebra of a triangulated surface is cut into the stated skein algebras of its
faces, all read on one ideal triangle, which has to live in the universe of the surface.  This
file gives such a triangle in every universe: the glued space of one triangle, none of whose
sides is glued, with its charts and its orientation, parametrised by itself.

## Main definitions and results

* `Surface.ModelTriangle`: the model triangle of a universe, a smooth oriented surface with
  boundary.
* `Surface.ModelTriangle.triangulation`: its parametrisation by the triangle, an ideal
  triangulation with one face, indexed by `Unit`, and the three edges `0, 1, 2`.
* `Surface.ModelTriangle.isIdealTriangle`: the model triangle is an ideal triangle in the sense
  of `Surface.IsIdealTriangle`.
-/

universe u

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Surface

/-- The side labelling of a single triangle whose three sides are three different edges, the
face being the point of the one-point type of the universe `u`. -/
def modelTriangleSide : PUnit.{u + 1} → Fin 3 → Fin 3 := fun _ k => k

/-- No edge of the model triangle is a side twice. -/
theorem sideLeTwo_modelTriangleSide : SideLeTwo modelTriangleSide.{u} :=
  fun _ _ _ hpq _ => Or.inl (Prod.ext (Subsingleton.elim _ _) hpq)

instance : Fact (SideLeTwo modelTriangleSide.{u}) := ⟨sideLeTwo_modelTriangleSide⟩

/-- The *model ideal triangle* of the universe `u`: the space obtained from one ideal triangle by
gluing nothing, with the charts and the orientation of a glued space of triangles.  It is a
smooth oriented surface with boundary, homeomorphic to the closed triangle minus its vertices. -/
abbrev ModelTriangle : Type u := IdealRealization modelTriangleSide.{u}

namespace ModelTriangle

/-- The orientation of the model triangle, for which the vertices `0, 1, 2` follow each other
counterclockwise. -/
abbrev orientation : Manifold.Orientation (𝓡∂ 2) ModelTriangle.{u} :=
  IdealRealization.orientation

/-- The parametrisation of the model triangle by the ideal triangle, as an ideal triangulation
with one face, whose side `k` is the edge `k`. -/
def triangulation : IdealTriangulation ModelTriangle.{u} Unit (Fin 3) where
  side := fun _ k => k
  finite_faces := inferInstance
  side_surjective := fun e => ⟨(), e, rfl⟩
  side_le_two := fun _ _ _ hpq _ => Or.inl (Prod.ext rfl hpq)
  toHomeomorph := IdealRealization.mapHomeomorph (Equiv.ofUnique Unit PUnit.{u + 1})
    (Equiv.refl (Fin 3)) fun _ _ => rfl

/-- The side `k` of the model triangle is the edge `k`. -/
@[simp]
theorem triangulation_side (k : Fin 3) : triangulation.{u}.side () k = k := rfl

/-- The characteristic map of the face of the model triangle is the inclusion of the triangle
in the glued space. -/
theorem triangulation_faceMap (x : idealTriangle) :
    triangulation.{u}.faceMap () x = IdealRealization.mk modelTriangleSide PUnit.unit x := rfl

/-- The parametrisation of the model triangle is smooth, and the vertices `0, 1, 2` follow each
other counterclockwise for its orientation. -/
theorem isSmooth_triangulation : triangulation.{u}.IsSmooth (𝓡∂ 2) orientation :=
  ⟨finrank_euclideanSpace_fin, fun _ =>
    ⟨IdealRealization.planeFace modelTriangleSide PUnit.unit,
      fun _ hp => IdealRealization.planeFace_of_mem PUnit.unit hp,
      IdealRealization.contMDiffOn_planeFace PUnit.unit,
      fun _ hp => IdealRealization.exists_basis_mfderivWithin_planeFace PUnit.unit hp⟩⟩

/-- **The model triangle is an ideal triangle**, in every universe. -/
theorem isIdealTriangle : IsIdealTriangle orientation.{u} triangulation.{u} :=
  ⟨Nat.card_unique, fun _ _ hpq => Prod.ext rfl hpq, isSmooth_triangulation⟩

end ModelTriangle

end Surface
