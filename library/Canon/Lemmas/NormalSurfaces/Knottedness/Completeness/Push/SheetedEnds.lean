/-
Sheets at the ends of a product part.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.UsefulOff
import Canon.Lemmas.NormalSurfaces.Knottedness.ProductSet

/-!
# Sheeted ends

The lakes at the ends of a product part are pieces of two sheets, which meet no common vertex and
are bounded by marked seams. Every vertical leads from one sheet to the other, and where a side
of the part is glued the sheet goes on beyond it.

## Main definitions

* `PatternedComplex.IsSheetedEnds`: the two sheets of a product part.

## Main results

* `PatternedComplex.IsSheetedEnds.exists_mem_ends`: the vertices at the ends of a vertical.
* `PatternedComplex.IsSheetedEnds.mem_opposite`: the rims facing each other in a side.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

/-- The two sheets in which the verticals of a product part end. -/
structure IsSheetedEnds (C : PatternedComplex) (V : Finset (Fin C.size))
    (S : Bool → Finset (Fin C.size)) : Prop where
  /-- A sheet is in the lakes. -/
  lake : ∀ b, ∀ d ∈ S b, C.kind d = .lake
  /-- A sheet holds whole lakes. -/
  next_mem : ∀ b, ∀ d ∈ S b, C.next d ∈ S b
  /-- A sheet is bounded by marked seams. -/
  seam : ∀ b, ∀ d ∈ S b, C.boundaryMate d ∉ S b → C.mark d = true
  /-- The sheets meet no common vertex. -/
  apart : ∀ b, ∀ d ∈ S b, ∀ e ∈ S (!b), ¬ C.vertexSetoid d e
  /-- A vertical leads from one sheet to the other. -/
  ends : ∀ v ∈ V, ∃ b, C.flip (C.next v) ∈ S b ∧ C.flip (C.next (C.flip v)) ∈ S (!b)
  /-- The end of a glued side carries no mark. -/
  rim : ∀ v ∈ V, C.kind v = .glued → C.mark (C.next v) = false

namespace IsSheetedEnds

variable {C : PatternedComplex} {V : Finset (Fin C.size)} {S : Bool → Finset (Fin C.size)}
  (h : C.IsSheetedEnds V S)
include h

/-- The sheet at the end after a side is at the head of the side's vertical. -/
theorem exists_mem_head {b : Bool} {v : Fin C.size} (hb : C.flip (C.next v) ∈ S b) :
    ∃ e ∈ S b, C.vertexSetoid (C.flip v) e :=
  ⟨C.next (C.flip (C.next v)), h.next_mem b _ hb,
    Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inl (C.next_apply v)))
      (Relation.EqvGen.rel _ _ (Or.inl (C.next_flip _)))⟩

/-- A vertical has a sheet at each end, and they differ. -/
theorem exists_mem_ends {v : Fin C.size} (hv : v ∈ V) :
    ∃ b, (∃ e ∈ S b, C.vertexSetoid v e) ∧ ∃ e ∈ S (!b), C.vertexSetoid (C.flip v) e := by
  obtain ⟨b, hb, hb'⟩ := h.ends v hv
  refine ⟨!b, ?_, ?_⟩
  · simpa only [C.flip_flip] using h.exists_mem_head hb'
  · simpa only [Bool.not_not] using h.exists_mem_head hb

/-- The two sheets at the ends of a vertical are found again at its ends only. -/
theorem sheet_unique {b b' : Bool} {x d e : Fin C.size} (hd : d ∈ S b) (he : e ∈ S b')
    (hxd : C.vertexSetoid x d) (hxe : C.vertexSetoid x e) : b = b' := by
  by_contra hne
  obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
  exact h.apart b d hd e he (Setoid.trans' _ (Setoid.symm' _ hxd) hxe)

/-- The rim facing one in a side ends in the other sheet. -/
theorem mem_opposite (hV : C.IsProductSet V) {b : Bool} {v : Fin C.size} (hv : v ∈ V)
    (hb : C.flip (C.next v) ∈ S b) :
    C.flip (C.next (C.next (C.next v))) ∈ S (!b) := by
  obtain ⟨c, hc, hc'⟩ := h.ends v hv
  obtain ⟨c₁, hc₁, -⟩ := h.ends _ (hV.next_next_mem v hv)
  obtain ⟨e, he, hev⟩ := h.exists_mem_head hb
  obtain ⟨e', he', hev'⟩ := h.exists_mem_head hc
  obtain rfl := h.sheet_unique he he' hev hev'
  obtain ⟨f, hf, hfv⟩ := h.exists_mem_head (v := C.flip v) hc'
  rw [C.flip_flip] at hfv
  have hx : C.vertexSetoid v (C.flip (C.next (C.next (C.next v)))) := by
    have := C.next_apply (C.next (C.next (C.next v)))
    rw [hV.rim v hv] at this
    exact Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl this))
  obtain rfl := h.sheet_unique hf hc₁ hfv hx
  exact hc₁

end IsSheetedEnds

end NormalSurfaces.Knottedness.PatternedComplex
