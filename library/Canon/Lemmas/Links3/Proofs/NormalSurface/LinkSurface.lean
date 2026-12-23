import Canon.Lemmas.NormalSurfaces.LinkSurface
import Canon.Published3.NormalSurface.FlatSurface

/-!
# The triangles of the link of a vertex

The points of a tetrahedron with the coordinate `3 / 4` at a corner form the triangle that the
proofs use for the link of the vertex there.  It is an official flat normal disc, and it separates
this corner from the other ones.
-/

namespace Published3.Links.LinkSurface

open NormalSurfaces

/-- **The triangle at a corner** is a flat normal disc that separates the corner from the others. -/
theorem isFlatNormalDisc_cornerTriangle (a : Fin 4) : IsFlatNormalDisc {a} (cornerTriangle a) := by
  refine ⟨cornerFunction a, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · norm_num [cornerFunction, Finset.mem_singleton.1 hi]
  · norm_num [cornerFunction, Finset.notMem_singleton.1 hi]
  · ext x
    simp [cornerTriangle, affineValue_cornerFunction, sub_eq_zero, eq_comm (a := (3 / 4 : ℝ))]

end Published3.Links.LinkSurface
