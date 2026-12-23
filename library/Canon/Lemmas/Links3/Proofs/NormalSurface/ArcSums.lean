import Canon.Lemmas.NormalSurface.Gluing.MatchingEquations
import Canon.Published3.NormalSurface.PieceCoordinates

/-!
# The arcs around a corner of a face

The matching equations of the proof compare the numbers of normal arcs around the corners of two
glued faces.  These are the official numbers.

## Main result

* `Published3.Links.ArcSums.arcSum_eq_arcCount`
-/

namespace Published3.Links.ArcSums

open Published3.NormalSurface

/-- A piece leaves an arc around a corner exactly if its type is listed for this corner. -/
private theorem arcNumber_eq : ∀ (k : Fin 10) (a b : Fin 4), a ≠ b →
    _root_.NormalSurface.arcNumber k a b = if k ∈ arcTypes a b then 1 else 0 := by
  decide

/-- **The numbers of arcs agree**, at every corner `b` of the face of `t` opposite to the vertex
`a`. -/
theorem arcSum_eq_arcCount {τ : Type*} (x : τ × Fin 10 → ℕ) (t : τ) {a b : Fin 4} (h : a ≠ b) :
    TetrahedralGluing.arcSum x (t, a) b = arcCount x t a b := by
  simp [TetrahedralGluing.arcSum, arcCount, arcNumber_eq _ a b h, Finset.sum_ite_mem]

end Published3.Links.ArcSums
