/-
The ideal triangulation of the surface glued from labelled sides.
-/
import Canon.Surface.IdealTriangulation

/-!
# Triangulations given by their sides

Finitely many triangles whose sides are labelled so that every label is used, and at most twice,
triangulate the surface glued from them.
-/

namespace Surface

variable {F E : Type*} {side : F → Fin 3 → E}

/-- The labelled sides are those of an ideal triangulation of the surface glued from them, as
soon as there are finitely many triangles and every label is on a side and on at most two. -/
theorem exists_idealTriangulation_side [Finite F] (hsurj : ∀ e, ∃ f k, side f k = e)
    (hle : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r) :
    ∃ T : IdealTriangulation (IdealRealization side) F E, T.side = side :=
  ⟨{ side := side, finite_faces := inferInstance, side_surjective := hsurj, side_le_two := hle,
     toHomeomorph := Homeomorph.refl _ }, rfl⟩

/-- The sides of an ideal triangulation of any space also triangulate the space glued from
them. -/
theorem IdealTriangulation.exists_side_eq {S : Type*} [TopologicalSpace S]
    (T : IdealTriangulation S F E) :
    ∃ T' : IdealTriangulation (IdealRealization T.side) F E, T'.side = T.side :=
  have := T.finite_faces
  exists_idealTriangulation_side T.side_surjective T.side_le_two

end Surface
