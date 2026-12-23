import Canon.Lemmas.Links3.Surface.FlagSurface
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CellSurface

/-!
# The spheres of the cells of a patterned complex

A patterned complex is glued from balls, the cells, with a map drawn on the sphere of each. The
proofs describe the union of these spheres by three involutions of the darts with one of their ends.
They are the switches of an official surface given by flags.

## Main results

* `Published3.Links.CellSpheres.existsUnique_surface`: the surface.
* `Published3.Links.CellSpheres.card_cell`: its vertices, edges and faces are the corners, the edges
  and the regions of the cells.
-/

namespace Published3.Links.CellSpheres

open Equiv StateCircles NormalSurfaces.Knottedness PatternedComplex

variable (C : PatternedComplex)

/-- The three involutions of the proofs are the switches of exactly one official surface given by
flags. -/
theorem existsUnique_surface : ∃! S : Published3.FlagSurface (Fin C.size × Bool),
    S.switch = ![C.cellEnd, C.cellCorner, C.cellMate] := by
  have h := C.isFlagSurface_cell
  refine ⟨⟨![C.cellEnd, C.cellCorner, C.cellMate], Fin.forall_fin_succ.2 ⟨h.invol₀,
    Fin.forall_fin_two.2 ⟨h.invol₁, h.invol₂⟩⟩, h.comm, h.ne₀, h.ne₁,
    fun x e => h.ne₀₂ x e.symm⟩, rfl, fun S hS => ?_⟩
  cases S
  cases hS
  rfl

/-- The vertices, edges and faces of this surface are the corners, the edges and the regions of the
cells. It has no boundary. -/
theorem card_cell {S : Published3.FlagSurface (Fin C.size × Bool)}
    (hS : S.switch = ![C.cellEnd, C.cellCorner, C.cellMate]) :
    Nat.card (S.Cell 0) = Nat.card (Quotient (Perm.SameCycle.setoid C.rot)) ∧
      Nat.card (S.Cell 1) = numCircles C.flip C.flip ∧
      Nat.card (S.Cell 2) = Nat.card (Quotient (Perm.SameCycle.setoid C.next)) ∧
      ∀ x, S.switch 2 x ≠ x := by
  have h (k i j : Fin 3) (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j) :
      Nat.card (S.Cell k) = numCircles (S.switch i) (S.switch j) :=
    Nat.card_congr (S.cellEquiv hi hj hij)
  rw [h 0 1 2 (by decide) (by decide) (by decide), h 1 0 2 (by decide) (by decide) (by decide),
    h 2 0 1 (by decide) (by decide) (by decide), hS]
  exact ⟨C.numCircles_corner, C.numCircles_edge, C.numCircles_region, C.isFlagSurface_cell.ne₂⟩

end Published3.Links.CellSpheres
