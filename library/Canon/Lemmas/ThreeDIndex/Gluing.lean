/-
Neighbouring sides in glued tetrahedra.
-/
import Canon.KnotResurgence.CuspLoop

/-!
# Neighbouring sides

The neighbour of the neighbour of a side is the side, no side is its own neighbour, and the gluing
map carries apex to apex and is undone by that of the neighbour.
-/

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The neighbour of the first side of a face is the second. -/
theorem neighbourSide_side_false (f : T.Face) :
    T.neighbourSide (T.side (f, false)).1 (T.side (f, false)).2 = T.side (f, true) := by
  simp [neighbourSide]

/-- The neighbour of the second side of a face is the first. -/
theorem neighbourSide_side_true (f : T.Face) :
    T.neighbourSide (T.side (f, true)).1 (T.side (f, true)).2 = T.side (f, false) := by
  simp [neighbourSide]

/-- The gluing map at the first side of a face. -/
theorem gluingPerm_side_false (f : T.Face) :
    T.gluingPerm (T.side (f, false)).1 (T.side (f, false)).2 = T.perm f := by
  simp [gluingPerm]

/-- The gluing map at the second side of a face. -/
theorem gluingPerm_side_true (f : T.Face) :
    T.gluingPerm (T.side (f, true)).1 (T.side (f, true)).2 = (T.perm f).symm := by
  simp [gluingPerm]

/-- Every side is a side of a face. -/
theorem exists_side_eq (x : T.Tet × Fin 4) : ∃ f b, T.side (f, b) = x :=
  ⟨(T.side.symm x).1, (T.side.symm x).2, T.side.apply_symm_apply x⟩

/-- Neighbours are mutual. -/
theorem neighbourSide_neighbourSide (t : T.Tet) (a : Fin 4) :
    T.neighbourSide (T.neighbourSide t a).1 (T.neighbourSide t a).2 = (t, a) := by
  simp [neighbourSide]

/-- No side is glued to itself. -/
theorem neighbourSide_ne (t : T.Tet) (a : Fin 4) : T.neighbourSide t a ≠ (t, a) := by
  intro h
  have := congrArg (fun x => (T.side.symm x).2) h
  simp [neighbourSide] at this

/-- The gluing map sends apex to apex. -/
theorem gluingPerm_apply_self (t : T.Tet) (a : Fin 4) :
    T.gluingPerm t a a = (T.neighbourSide t a).2 := by
  obtain ⟨f, b, h⟩ := T.exists_side_eq (t, a)
  obtain ⟨rfl, rfl⟩ : (T.side (f, b)).1 = t ∧ (T.side (f, b)).2 = a := by simp [h]
  cases b
  · rw [gluingPerm_side_false, neighbourSide_side_false, T.perm_apex]
  · rw [gluingPerm_side_true, neighbourSide_side_true, Equiv.symm_apply_eq, T.perm_apex]

/-- The gluing map at the neighbour is the inverse one. -/
theorem gluingPerm_neighbourSide (t : T.Tet) (a : Fin 4) :
    T.gluingPerm (T.neighbourSide t a).1 (T.neighbourSide t a).2 = (T.gluingPerm t a).symm := by
  obtain ⟨f, b, h⟩ := T.exists_side_eq (t, a)
  obtain ⟨rfl, rfl⟩ : (T.side (f, b)).1 = t ∧ (T.side (f, b)).2 = a := by simp [h]
  cases b
  · rw [neighbourSide_side_false, gluingPerm_side_true, gluingPerm_side_false]
  · rw [neighbourSide_side_true, gluingPerm_side_true, gluingPerm_side_false, Equiv.symm_symm]

/-- In an oriented ideal triangulation every gluing map is odd. -/
theorem IsOrientedIdeal.sign_gluingPerm {T : GluedTetrahedra M} (h : T.IsOrientedIdeal)
    (t : T.Tet) (a : Fin 4) : Equiv.Perm.sign (T.gluingPerm t a) = -1 := by
  unfold gluingPerm
  split_ifs
  · rw [Equiv.Perm.sign_symm, h.2]
  · exact h.2 _

end TuraevViro.GluedTetrahedra
