import Canon.Bridge.Proofs.TuraevViro.VertexLink
import Canon.Lemmas.ThreeDIndex.Models
import Canon.Published3.ThreeManifold.WhiteheadLink

/-!
# The triangulation of the complement of the Whitehead link

The 3D index is tested on `TuraevViro.GluedTetrahedra.IndexExamples.twoCusped`, a gluing of four
ideal tetrahedra with two torus cusps. This is the ideal triangulation of the complement of the
Whitehead link, with other names for the tetrahedra and their vertices.

## Main result

* `Published3.Links.isIso_whiteheadLink_twoCusped`
-/

namespace Published3.Links

open Equiv TuraevViro.GluedTetrahedra.IndexExamples

/-- The official triangulation of the complement of the Whitehead link and the triangulation
`twoCusped` are isomorphic: the tetrahedra `0, 1, 2, 3` of the first are the tetrahedra `0, 2, 3, 1`
of the second, with the vertices renumbered. All vertices of both are ideal. -/
theorem isIso_whiteheadLink_twoCusped :
    whiteheadLink.toOtherGluing.plain.IsIso twoCusped.toOtherGluing.plain :=
  ⟨⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩,
    ![finRotate 4, (finRotate 4)⁻¹, swap 1 3, swap 0 1], by decide⟩

end Published3.Links
