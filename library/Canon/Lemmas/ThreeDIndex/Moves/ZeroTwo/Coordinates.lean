/-
The tetrahedra after a 0–2 move and the order of their three parameters.
-/
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Pillow
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.PillowType

/-!
# Coordinates of the two sides of a 0–2 move

The tetrahedra after the move are the old ones and the two of the pillow.  In the pillow the three
parameters are read in the order of the named pairs, the last two exchanged in the second
tetrahedron, as the quadratic identity takes them.
-/

noncomputable section

open Equiv

namespace TuraevViro.GluedTetrahedra.ZeroTwoMove

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')

/-- The old tetrahedra and the two new ones are the tetrahedra after the move. -/
def newTetEquiv : T.Tet ⊕ Fin 2 ≃ T'.Tet :=
  Equiv.ofBijective (Sum.elim (fun t => (m.keep t).1) m.pillow)
    ⟨((Subtype.val_injective.comp m.keep.injective).sumElim m.pillow_injective)
      fun t p h => (m.keep t).2 ⟨p, h.symm⟩,
    fun t' => by
      rcases m.tet_cases t' with ⟨p, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨Sum.inr p, rfl⟩
      · exact ⟨Sum.inl t, rfl⟩⟩

/-- An old tetrahedron after the move. -/
theorem newTetEquiv_inl (t : T.Tet) : m.newTetEquiv (Sum.inl t) = (m.keep t).1 := rfl

/-- A tetrahedron of the pillow. -/
theorem newTetEquiv_inr (p : Fin 2) : m.newTetEquiv (Sum.inr p) = m.pillow p := rfl

/-- The order of the parameters of a tetrahedron after the move. -/
def newCoord : T.Tet ⊕ Fin 2 → Perm (Fin 3) :=
  Sum.elim (fun _ => 1) fun p =>
    Equiv.ofBijective (m.pillowType p) (m.pillowType_bijective p) * swap 1 2 ^ (p : ℕ)

/-- An old tetrahedron keeps the order of its parameters. -/
theorem newCoord_inl (t : T.Tet) (j : Fin 3) : m.newCoord (Sum.inl t) j = j := rfl

/-- The first tetrahedron of the pillow has the order of the named pairs. -/
theorem newCoord_zero (j : Fin 3) : m.newCoord (Sum.inr 0) j = m.pillowType 0 j := rfl

/-- In the second tetrahedron the last two named pairs are exchanged. -/
theorem newCoord_one (j : Fin 3) :
    m.newCoord (Sum.inr 1) j = m.pillowType 1 (swap 1 2 j) := by
  simp [newCoord]

end TuraevViro.GluedTetrahedra.ZeroTwoMove

end
