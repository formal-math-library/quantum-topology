import Canon.Lemmas.NormalSurface.Gluing.LinkCoordinates
import Canon.Published3.NormalSurface.VertexLinkCoordinates

/-!
# The coordinates of a vertex link

The coordinates `g.linkCoordinates v` of the link of a vertex `v`, used by the proofs, are the
official ones.
-/

namespace Published3.Links.NormalSurface

/-- **Coordinates of vertex links.** The two vectors of coordinates agree: both have a triangle at
each corner at the vertex and no other piece. -/
theorem linkCoordinates_eq {τ : Type*} (g : TetrahedralGluing τ) (v : g.space) :
    g.linkCoordinates v = Published3.NormalSurface.vertexLinkCoordinates g v := by
  classical
  funext ⟨t, i⟩
  rw [TetrahedralGluing.linkCoordinates, Published3.NormalSurface.vertexLinkCoordinates]
  refine Fin.addCases (m := 4) (n := 6) (fun a => ?_) (fun b => ?_) i
  · rw [Fin.append_left, Set.indicator_apply]
    exact dif_pos a.2
  · rw [Fin.append_right]
    exact dif_neg (by simp)

end Published3.Links.NormalSurface
