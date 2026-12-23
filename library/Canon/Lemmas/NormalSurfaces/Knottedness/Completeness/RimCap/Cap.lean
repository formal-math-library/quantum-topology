/-
The cells over a band disc are a cap.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Colour
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Degrees
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Euler
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Faces
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.FarFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Sides

/-!
# The cells over a band disc are a cap

With a colouring of the parallel the cells over a band disc are a cap over the quads. It has no
lake at its rim if the disc has no lake end, one if it has two and crosses no mark inside, and two
otherwise.

## Main results

* `IsBallRim.exists_isCap`: the cap, with the inner marks bounded by its lakes.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

namespace IsBallRim

variable (h : P.IsBallRim s A)
include h

open Classical in
/-- **The cells over a band disc are a cap over the quads**, closed exactly without lakes at its
rim, and the inner marks are fewer than these lakes. -/
theorem exists_isCap (hG : C.IsGoodStage) (hu : (C.cut P).IsUseful)
    (hP : ∀ p : Point P.count, ∃ q, C.kind q.1 = .lake ∧ Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q)
    (N : Finset (Fin (C.cut P).size)) (hN : ∀ d, d ∈ N ↔ h.IsOver d)
    (out : List (Fin h.opened.size)) (closed : Bool) (hch : h.opened.IsOuterChain out closed)
    (hout : ∀ o, o ∈ out ↔ ∃ p, P.IsFrontier A p ∧ s p = false ∧ o = cutEquiv P (.along p))
    (hclosed : closed = true ↔ P.lakeEnds A = 0) :
    ∃ lakes : Fin 3, closed = decide ((lakes : ℕ) = 0) ∧ P.innerMarks A ≤ (lakes : ℕ) - 1 ∧
      ∀ (X : PatternedComplex) (f : Fin X.size → Fin h.opened.size), IsPartMap f →
        (∀ d, d ∈ N ↔ ∃ x, f x = d) → ∀ out', out'.map f = out → X.IsCap out' lakes := by
  obtain ⟨col, hcol, hfalse, htriv, hnone⟩ := h.exists_rimColour hG hu hP
  have hfew := h.disc.crossings_le
  refine ⟨if P.lakeEnds A = 0 then 0 else if P.innerMarks A = 0 then 1 else 2, ?_, ?_,
    fun X f hf hfN out' hmap => ?_⟩
  · rw [Bool.eq_iff_iff, hclosed, decide_eq_true_iff]
    split_ifs <;> simp [*]
  · split_ifs with h0 h1
    · simp [h.innerMarks_eq_zero_of_lakeEnds_eq_zero h0]
    · simp [h1]
    · rcases lakeEnds_eq_zero_or_two h.disc.arc hfew with e | e
      · exact absurd e h0
      · simp only [Fin.val_two]
        omega
  · subst hmap
    refine h.isCap_over hG (h.faceSetoid_farEdge hG) (h.exists_side_faceSetoid hG)
      (fun h0 => h.faceSetoid_sides hG h0)
      (fun hd => h.exists_runEdge_faceSetoid hG hcol hfalse htriv hnone hP hd)
      (fun hd => h.markDegree_mem hG hcol hfalse htriv hnone hd)
      (h.ncard_branches hG hcol hfalse htriv hnone)
      (fun d => h.isOver_iff_isCapLake hcol hfalse hG hP htriv hnone) hf
      (fun d => (hN d).symm.trans (hfN d))
      (h.lakeEuler_eq_two hG hcol hfalse htriv hnone hP hf fun d => (hN d).symm.trans (hfN d))
      hch hout hclosed

end IsBallRim

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
