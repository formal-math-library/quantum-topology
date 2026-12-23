/-
The test of outer chains on codes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.PlateEdges

/-!
# Outer chains on codes

When the maps on codes are those of a complex and the edges are no longer than the bound, the
test of a chain on codes passes exactly on outer chains.

## Main results

* `CodeMaps.IsMapsOf.isChain_iff`: the test.
-/

namespace NormalSurfaces.Knottedness.CodeMaps.IsMapsOf

open StateCircles

variable {α : Type*} [DecidableEq α] {M : CodeMaps α} {C : PatternedComplex}
variable {code : Fin C.size → α} (h : M.IsMapsOf C code) {bound : ℕ}
include h

/-- **The test of a chain** passes exactly on the outer chains. -/
theorem isChain_iff (hedge : ∀ d, ∃ L : List (Fin C.size), L.length ≤ bound ∧ d ∈ L ∧
      (∀ x ∈ L, C.flip x ∈ L) ∧ ∀ x ∈ L, C.glue x ∈ L)
    {out : List (Fin C.size)} {closed : Bool} :
    M.isChain bound (out.map code) closed = true ↔ C.IsOuterChain out closed := by
  have hquad : (out.map code).flatMap M.quad = (out.flatMap fun o =>
      [o, C.next o, C.next (C.next o), C.next (C.next (C.next o))]).map code := by
    simp [List.flatMap_map, List.map_flatMap, h.quad, -PatternedComplex.next_apply]
  have hone : ∀ k : RegionKind, k.code = 1 ↔ k = .lake := fun k => by cases k <;> decide
  have hkind : ∀ o, C.kind o = .lake →
      C.kind (C.next (C.next (C.next o))) ≠ .glued := fun o ho => by
    simp [C.kind_next, ho]
  have hmate : ∀ o x, C.kind o = .lake →
      (M.mate bound (code (C.next (C.next (C.next o)))) = code x ↔
        C.boundaryMate (C.next (C.next (C.next o))) = x) := fun o x ho => by
    rw [h.mate_code (hedge _) (hkind o ho), h.injective.eq_iff]
  simp only [CodeMaps.isChain, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, ne_eq, List.map_eq_nil_iff, hquad,
    List.nodup_map_iff h.injective, List.all_eq_true, List.forall_mem_map, ← List.map_tail,
    List.zip_map, Prod.map_fst, Prod.map_snd, h.next, h.mark, h.kind, hone, h.isQuad_iff,
    List.head?_map, List.getLast?_map, Option.elim_map]
  constructor
  · rintro ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    refine ⟨h₁, h₂, fun o ho => (h₃ o ho).1.1.1, fun o ho => (h₃ o ho).1.1.2,
      fun o ho => ⟨(h₃ o ho).1.2, (h₃ o ho).2⟩, fun p hp => ?_, fun a ha z hz => ?_⟩
    · obtain ⟨h₆, h₇⟩ := h₄ p hp
      exact ⟨h₆, (hmate p.1 _ (h₃ p.1 (List.of_mem_zip hp).1).1.1.1).1 h₇⟩
    · rw [Option.mem_def.1 ha, Option.mem_def.1 hz] at h₅
      have hl := (h₃ z (List.mem_of_mem_getLast? hz)).1.1.1
      cases closed <;> simpa [h.next, h.mark, hmate z _ hl, -PatternedComplex.next_apply] using h₅
  · intro ho
    refine ⟨⟨⟨⟨ho.ne_nil, ho.nodup⟩, fun o hx =>
        ⟨⟨⟨ho.kind o hx, ho.rim o hx⟩, (ho.mark_ends o hx).1⟩, (ho.mark_ends o hx).2⟩⟩,
      fun p hp => ⟨(ho.follows p hp).1, (hmate p.1 _ (ho.kind _ (List.of_mem_zip hp).1)).2
        (ho.follows p hp).2⟩⟩, ?_⟩
    cases ha : out.head? with
    | none => rfl
    | some a =>
      cases hz : out.getLast? with
      | none => rfl
      | some z =>
        have he := ho.ends a ha z hz
        have hl := ho.kind z (List.mem_of_mem_getLast? hz)
        cases closed <;> simpa [h.next, h.mark, hmate z _ hl, -PatternedComplex.next_apply] using he

end NormalSurfaces.Knottedness.CodeMaps.IsMapsOf
