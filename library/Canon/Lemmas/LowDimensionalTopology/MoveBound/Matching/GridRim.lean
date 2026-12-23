/-
The rim of a grid diagram.
-/
import Canon.Grid.Diagram
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Basic

/-!
# Rims of grid diagrams

The binding vertices of the arc presentation of a grid diagram are its columns, the levels are its
rows, and the arc at a row joins the columns of its two decorations.  A rim is one of the diagram
when the surface starts and stops at each vertex at the rows of the two decorations of its column,
before it has made one turn.

## Main definitions

* `LowDimensionalTopology.Matching.Rim.IsRimOf`.
-/

namespace LowDimensionalTopology.Matching.Rim

variable {n : ℕ}

/-- The rim is one of the grid diagram: at each column the surface starts at one decoration and
stops at the other within one turn. -/
structure IsRimOf (R : Rim n) (G : Grid.Diagram n) : Prop where
  /-- Less than one turn at each vertex. -/
  hi_lt : ∀ s, R.hi s < R.lo s + n
  /-- The start and the stop are at the two decorations of the column. -/
  rows : ∀ s, (((R.lo s : ZMod n) = ((G.O s).val : ℕ)) ∧ ((R.hi s : ZMod n) = ((G.X s).val : ℕ))) ∨
    (((R.lo s : ZMod n) = ((G.X s).val : ℕ)) ∧ ((R.hi s : ZMod n) = ((G.O s).val : ℕ)))

/-- Rows are determined by their residues. -/
theorem natCast_val_injective : Function.Injective fun r : Fin n => ((r.val : ℕ) : ZMod n) := by
  intro a b h
  have := (ZMod.natCast_eq_natCast_iff' a.val b.val n).1 h
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this
  exact Fin.ext this

variable {R : Rim n} {G : Grid.Diagram n}

/-- Each decoration is at a start or at a stop. -/
theorem IsRimOf.eq_lo_or_eq_hi (h : R.IsRimOf G) (s : Fin n) {r : Fin n}
    (hr : r = G.O s ∨ r = G.X s) :
    ((r.val : ℕ) : ZMod n) = R.lo s ∨ ((r.val : ℕ) : ZMod n) = R.hi s := by
  rcases h.rows s with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hr with rfl | rfl
  · exact Or.inl h₁.symm
  · exact Or.inr h₂.symm
  · exact Or.inr h₂.symm
  · exact Or.inl h₁.symm

end LowDimensionalTopology.Matching.Rim
