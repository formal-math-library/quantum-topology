/-
Points round a set of edges as a run marking.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Marks
import Canon.Lemmas.NormalSurfaces.Knottedness.DiscLinks

/-!
# Points round a set of edges

A set of edges, closed along flips and gluings, is taken as band. On every other edge a point is
put near each end that lies at a corner with an edge of the set. When at the corners of glued
regions the third edge is in the set only with one of the other two, and the set avoids the caps,
these points and the runs along the set make a surface: the boundary of a neighbourhood of the
set.

## Main definitions

* `PatternedComplex.IsEdgeBand`: what the set needs.
* `PatternedComplex.bandEndTail`, `bandEndHead`: the marks.

## Main results

* `PatternedComplex.IsEdgeBand.isRunMarking`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

/-- A set of edges round which points may be put. -/
structure IsEdgeBand (M : Fin C.size → Prop) : Prop where
  /-- An edge is in the set from both sides. -/
  flip : ∀ d, M (C.flip d) ↔ M d
  /-- An edge is in the set from glued regions. -/
  glue : ∀ d, M (C.glue d) ↔ M d
  /-- At a corner of a glued region the third edge comes with one of the other two. -/
  third : ∀ d, C.kind d = .glued → M (C.rot d) → M d ∨ M (C.rot (C.rot d))
  /-- The edges at caps are outside. -/
  not_of_cap : ∀ d, C.kind d = .cap → ¬ M d ∧ ¬ M (C.rot d)

/-- A point near the tail: off the set, at a corner with an edge of it. -/
def bandEndTail (M : Fin C.size → Prop) (d : Fin C.size) : Prop :=
  ¬ M d ∧ (M (C.rot d) ∨ M (C.rot (C.rot d)))

/-- A point near the head: one near the tail of the flip. -/
def bandEndHead (M : Fin C.size → Prop) (d : Fin C.size) : Prop :=
  bandEndTail M (C.flip d)

namespace IsEdgeBand

variable {M : Fin C.size → Prop} (h : IsEdgeBand M)
include h

/-- The edge before a dart along its rim is the second one at its tail. -/
theorem rot_rot_iff (d : Fin C.size) : M (C.rot (C.rot d)) ↔ M (C.next⁻¹ d) := by
  rw [next_inv_apply, h.flip, rot_inv_apply]

/-- **The marks round the set are a run marking.** -/
theorem isRunMarking : C.IsRunMarking M (bandEndTail M) (bandEndHead M) := by
  have hh : ∀ {d}, bandEndHead M d → ¬ M d := fun {d} hd hM => hd.1 ((h.flip d).2 hM)
  refine isRunMarking_of_tail_firstReturn (fun hd => hd.1) hh (fun {d} hd => ?_)
    (fun d => by rw [bandEndHead]) (fun {d} hd => ?_) h.glue (fun {d} hd ht => ?_)
    fun {d} hd ht => ?_
  · set r := firstReturn C.next (fun e => ¬ M e) ⟨d, hh hd⟩ with hr
    refine ⟨r.2, ?_⟩
    rcases Nat.eq_zero_or_pos (returnTime C.next (fun e => ¬ M e) ⟨d, hh hd⟩) with h0 | hpos
    · have hn : r.1 = C.next d := by
        show (C.next ^ (returnTime C.next (fun e => ¬ M e) ⟨d, hh hd⟩ + 1)) d = _
        rw [h0, zero_add, pow_one]
      rw [hn]
      rcases hd.2 with h₁ | h₂
      · exact absurd (show M r.1 by rwa [hn, next_apply]) r.2
      · exact Or.inl (by rwa [next_apply])
    · refine Or.inr ((h.rot_rot_iff _).2 ?_)
      have := not_not.1 (not_mem_of_le_returnTime (π := C.next) (P := fun e => ¬ M e)
        (a := ⟨d, hh hd⟩) hpos le_rfl)
      show M (C.next⁻¹ ((C.next ^ (returnTime C.next (fun e => ¬ M e) ⟨d, hh hd⟩ + 1)) d))
      rwa [pow_succ', Perm.mul_apply, show ∀ x, C.next⁻¹ (C.next x) = x from
          C.next.symm_apply_apply]
  · have hk : C.kind (C.next d) = .glued := by rw [next_apply, C.kind_next, hd]
    have hg : C.kind (C.glue d) = .glued := (C.kind_glue d).trans hd
    have e₂ : M (C.rot (C.rot (C.glue d))) ↔ M (C.next d) := by
      rw [h.rot_rot_iff, next_inv_glue hd, h.glue]
    have e₁ : M (C.rot (C.flip d)) ↔ M (C.next d) := by rw [next_apply]
    have e₀ : M (C.rot (C.rot (C.rot (C.flip d)))) ↔ M d := by rw [C.rot_rot_rot, h.flip]
    simp only [bandEndTail, bandEndHead, e₁, e₂, h.glue, h.flip]
    constructor
    · rintro ⟨hn, h₁ | h₂⟩
      · rcases h.third _ hg h₁ with a | a
        · exact absurd ((h.glue d).1 a) hn
        · exact ⟨hn, Or.inl (e₂.1 a)⟩
      · exact ⟨hn, Or.inl h₂⟩
    · rintro ⟨hn, h₁ | h₂⟩
      · exact ⟨hn, Or.inr h₁⟩
      · rcases h.third _ hk (by rwa [next_apply]) with a | a
        · exact ⟨hn, Or.inr a⟩
        · rw [next_apply] at a
          exact absurd (e₀.1 a) hn
  · rcases ht.2 with a | a
    · exact (h.not_of_cap d hd).2 a
    · refine (h.not_of_cap (C.next⁻¹ d) ?_).1 ((h.rot_rot_iff d).1 a)
      rw [← hd, ← C.kind_next (C.next⁻¹ d), ← next_apply]
      simp
  · have hk : C.kind (C.next d) = .cap := by rw [next_apply, C.kind_next, hd]
    rcases ht.2 with a | a
    · exact (h.not_of_cap _ hk).1 (by rwa [next_apply])
    · exact (h.not_of_cap _ hk).2 (by rwa [next_apply])

end IsEdgeBand

end NormalSurfaces.Knottedness.PatternedComplex
