/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.SteadyLinks

/-!
# Lakes joined along the boundary

The lakes of one region, on the two sides of an edge in one cell and at one corner of a cell are
joined along the boundary.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

/-- Lakes of one region are joined along the boundary. -/
theorem boundarySetoid_of_sameRegion {d e : Fin C.size} (hd : C.kind d = .lake)
    (h : C.SameRegion d e) : C.boundarySetoid d e := by
  obtain ⟨k, rfl⟩ := h.exists_iterate
  clear h
  induction k with
  | zero => exact Setoid.refl' _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine Setoid.trans' _ ih (Relation.EqvGen.rel _ _ ⟨?_, ?_, Or.inl rfl⟩)
    · rw [kind_iterate_next, hd]
    · rw [next_apply, C.kind_next, kind_iterate_next, hd]

/-- The lakes on the two sides of an edge in one cell are joined along the boundary. -/
theorem boundarySetoid_flip {d : Fin C.size} (hd : C.kind d = .lake)
    (hf : C.kind (C.flip d) = .lake) : C.boundarySetoid d (C.flip d) :=
  Relation.EqvGen.rel _ _
    ⟨hd, hf, Or.inr (boundaryMate_eq_flip (by simp [hd]) (by simp [hf])).symm⟩

/-- The lakes at one corner of a cell are joined along the boundary. -/
theorem boundarySetoid_of_sameCycle_rot {x y : Fin C.size} (hx : C.kind x = .lake)
    (hy : C.kind y = .lake) (h : C.rot.SameCycle x y) : C.boundarySetoid x y := by
  have step : ∀ {x : Fin C.size}, C.kind x = .lake → C.kind (C.rot x) = .lake →
      C.boundarySetoid x (C.rot x) := fun {x} hx hr => by
    have hf : C.kind (C.flip x) = .lake := by rw [← kind_rot, hr]
    exact Setoid.trans' _ (boundarySetoid_flip hx hf) (Relation.EqvGen.rel _ _
      ⟨hf, hr, Or.inl (C.next_flip x).symm⟩)
  rcases sameCycle_rot_iff.1 h with rfl | rfl | rfl
  · exact Setoid.refl' _ _
  · exact step hx hy
  · exact Setoid.symm' _ (by
      simpa [C.rot_rot_rot] using step hy (by rw [C.rot_rot_rot]; exact hx))

end NormalSurfaces.Knottedness.PatternedComplex
