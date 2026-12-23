import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSets

/-!
# Pieces with one side

The edge of a piece is the frontier of its side. So two pieces with one side have the same sets
when their suture functions have the same signs on the edge and the same sutures are filled.

## Main results

* `Canon.Sutured.Piece.HasSameSets.of_side_eq`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece.HasSameSets

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P Q : Piece N}

/-- Pieces with one side, the same signs on the edge and the same filled sutures have the same
sets. -/
theorem of_side_eq (h : Q.side = P.side)
    (hs : ∀ x ∈ P.edge, (0 < Q.sign x ↔ 0 < P.sign x) ∧ (Q.sign x = 0 ↔ P.sign x = 0))
    (hf : Q.filled = P.filled) : HasSameSets P Q := by
  have hpos : ∀ x, 0 < Q.height x ↔ 0 < P.height x := fun x => by
    have hP : interior P.side = {y | 0 < P.height y} := P.isCompactSide.interior_eq
    have hQ : interior Q.side = {y | 0 < Q.height y} := Q.isCompactSide.interior_eq
    exact Set.ext_iff.1 (hQ.symm.trans ((congrArg interior h).trans hP)) x
  have hzero : ∀ x, Q.height x = 0 ↔ P.height x = 0 := fun x => by
    have h1 : 0 ≤ Q.height x ↔ 0 ≤ P.height x := Set.ext_iff.1 h x
    rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt (a := (0 : ℝ)) (b := P.height x),
      hpos]
    exact and_congr_right' h1
  refine ⟨h, Set.ext fun x => ?_, Set.ext fun x => ?_, hf⟩
  · show Q.height x = 0 ∧ 0 ≤ Q.sign x ↔ P.height x = 0 ∧ 0 ≤ P.sign x
    rw [hzero]
    refine and_congr_right fun hx => ?_
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, eq_comm (a := (0 : ℝ)), (hs x hx).1,
      (hs x hx).2]
  · show Q.height x = 0 ∧ Q.sign x ≤ 0 ↔ P.height x = 0 ∧ P.sign x ≤ 0
    rw [hzero]
    refine and_congr_right fun hx => ?_
    rw [← not_lt, ← not_lt, (hs x hx).1]

end Canon.Sutured.Piece.HasSameSets

end
