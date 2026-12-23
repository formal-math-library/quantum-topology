import Canon.Lemmas.Links3.Proofs.NormalSurface.PieceCoordinates
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSearch

/-!
# The test for squares on lists

A list of ten numbers for each tetrahedron counts triangles, squares and octagons.  It passes the
test `NormalSurfaces.isSquareList` exactly when it has no octagons and its squares satisfy the
official compatibility condition.
-/

open NormalSurfaces NormalSurface TetrahedralGluing

namespace Published3.Links.PieceCoordinates

variable {n : ℕ} (g : TetrahedralGluing (Fin n)) (x : Fin n × Fin 10 → ℕ)

/-- **The test for squares.** The coordinates of triangles, squares and octagons pass the test on
lists exactly when there are no octagons and at most one type of square in each tetrahedron. -/
theorem isSquareList_iff : isSquareList g.numberList (coordinateList x) = true ↔
    (∀ t (k : Fin 10), 7 ≤ k.val → x (t, k) = 0) ∧
      HasOneSquareType fun p : Fin n × Fin 7 => x (p.1, p.2.castLE (by norm_num)) := by
  have hoct : octagonCount x = 0 ↔ ∀ t (k : Fin 10), 7 ≤ k.val → x (t, k) = 0 :=
    ⟨apply_eq_zero_of_octagonCount, fun h => Finset.sum_eq_zero fun t _ => by
      simp [h t 7 le_rfl, h t 8 (by decide), h t 9 (by decide)]⟩
  rw [NormalSurfaces.isSquareList_iff, hoct]
  exact and_congr_right isCompatible_iff_hasOneSquareType

end Published3.Links.PieceCoordinates
