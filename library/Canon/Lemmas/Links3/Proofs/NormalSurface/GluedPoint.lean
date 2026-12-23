import Canon.Lemmas.NormalSurfaces.Haken.Trace.Deck
import Canon.Published3.Triangulation.FaceMap

/-!
# Mates of points of faces

In a triangulation by glued tetrahedra the proofs move a point of a face to the partner tetrahedron
by relabelling its barycentric coordinates.  On the face this is the official face pairing.

## Main result

* `Published3.Links.GluedPoint.gluedPoint_eq_faceMap`: the two maps agree.
-/

namespace Published3.Links.GluedPoint

open NormalSurfaces.Haken

/-- **The mate of a point** of the face `f` is its image under the face pairing, in the partner
tetrahedron. -/
theorem gluedPoint_eq_faceMap {τ : Type} (g : TetrahedralGluing τ) (f : τ × Fin 4)
    (z : OppositeFace f.2) : gluedPoint g f z.1 = ⟨(g.partner f).1, (faceMap g f z).1⟩ := by
  refine Sigma.ext rfl (heq_of_eq (stdSimplex.ext ?_))
  funext c
  obtain ⟨b, rfl⟩ := (g.vertexMap f).surjective c
  simp [gluedPoint, faceMap, affineFaceMap, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

end Published3.Links.GluedPoint
