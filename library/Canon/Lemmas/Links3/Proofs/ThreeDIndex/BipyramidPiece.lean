import Canon.Lemmas.ThreeDIndex.BipyramidHomeo
import Canon.Topology.Triangulation.Ideal

/-!
# The tetrahedra of a truncated bipyramid

The homeomorphism between the figure-eight triangulation and its 2–3 neighbour is built from
tetrahedra with four truncated vertices.  They are the official truncated tetrahedra.

## Main result

* `Published3.Links.BipyramidPiece.piece_eq`: the tetrahedra agree.
-/

open TuraevViro.GluedTetrahedra.IndexExamples.Bipyramid

namespace Published3.Links.BipyramidPiece

/-- **The tetrahedra of the bipyramid** are truncated at every vertex. -/
theorem piece_eq : Piece = truncatedTetrahedron fun _ => True :=
  rfl

/-- They consist of the points of the standard simplex with coordinates at most `2 / 3`. -/
theorem mem_piece_iff {x : Fin 4 → ℝ} :
    x ∈ Piece ↔ x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ k, x k ≤ 2 / 3 :=
  and_congr_right fun _ => forall_congr' fun _ => true_imp_iff

end Published3.Links.BipyramidPiece
