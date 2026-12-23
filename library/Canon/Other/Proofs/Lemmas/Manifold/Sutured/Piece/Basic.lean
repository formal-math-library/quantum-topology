import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece

/-!
# The sets of a sutured piece

The piece, its edge, both parts of the edge, the sutures and the filled sutures are compact; the
parts cover the edge and meet in the sutures.

## Main results

* `Canon.Sutured.Piece.isCompact_side`, `Canon.Sutured.Piece.isCompact_sutures`
* `Canon.Sutured.Piece.rPlus_union_rMinus`, `Canon.Sutured.Piece.rPlus_inter_rMinus`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (P : Piece N)

theorem continuous_height : Continuous P.height := P.isCompactSide.contMDiff.continuous

theorem continuous_sign : Continuous P.sign := P.contMDiff_sign.continuous

theorem isCompact_side : IsCompact P.side := P.isCompactSide.isCompact

theorem isCompact_edge : IsCompact P.edge := P.isCompactSide.isCompact_zeros

theorem isCompact_rPlus : IsCompact P.rPlus :=
  P.isCompact_edge.inter_right (isClosed_le continuous_const P.continuous_sign)

theorem isCompact_rMinus : IsCompact P.rMinus :=
  P.isCompact_edge.inter_right (isClosed_le P.continuous_sign continuous_const)

theorem isCompact_sutures : IsCompact P.sutures :=
  P.isCompact_edge.inter_right (isClosed_eq P.continuous_sign continuous_const)

theorem rPlus_union_rMinus : P.rPlus ∪ P.rMinus = P.edge :=
  ext fun x => ⟨fun h => h.elim And.left And.left,
    fun h => (le_total 0 (P.sign x)).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩⟩

theorem rPlus_inter_rMinus : P.rPlus ∩ P.rMinus = P.sutures :=
  ext fun _ => ⟨fun h => ⟨h.1.1, h.2.2.antisymm h.1.2⟩,
    fun h => ⟨⟨h.1, h.2.ge⟩, h.1, h.2.le⟩⟩

end Canon.Sutured.Piece

end
