/-
The group of cells over a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LayerRecord
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PartCollapse
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Lakes

/-!
# The group over a band disc

The regions of a chain over the frontier and those glued to them are the quads over the frontier
and their partners. With these unglued the cells over the disc are closed, and the partners are
outside. So these cells are the group of a rim record when they are a cap.

## Main results

* `Pattern.chainDarts_eq_rimRegions`: the regions to be unglued.
* `IsBallRim.exists_rimRecord`: the group, when its cells are a cap over the quads.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Finset StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

/-- **The regions of a chain over the frontier and those glued to them** are the quads and their
partners. -/
theorem chainDarts_eq_rimRegions {out : List (Fin (C.cut P).size)}
    (hout : ∀ o, o ∈ out ↔ ∃ p, P.IsFrontier A p ∧ s p = false ∧ o = cutEquiv P (.along p)) :
    (C.cut P).chainDarts out = P.rimRegions s A := by
  classical
  have key : ∀ u, cutEquiv P u ∈ (out.flatMap fun o => [o, (C.cut P).next o,
      (C.cut P).next ((C.cut P).next o),
      (C.cut P).next ((C.cut P).next ((C.cut P).next o))]) ↔ P.IsRimQuadDart s A u := fun u => by
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨o, ho, hu⟩
      obtain ⟨p, hp, hd, rfl⟩ := (hout o).1 ho
      simp only [cut_next, EmbeddingLike.apply_eq_iff_eq] at hu
      rcases hu with e | e | e | e
      exacts [⟨p, hp, hd, 0, by omega, e⟩, ⟨p, hp, hd, 1, by omega, e⟩,
        ⟨p, hp, hd, 2, by omega, e⟩, ⟨p, hp, hd, 3, by omega, e⟩]
    · rintro ⟨p, hp, hd, i, hi, e⟩
      refine ⟨_, (hout _).2 ⟨p, hp, hd, rfl⟩, ?_⟩
      simp only [cut_next, EmbeddingLike.apply_eq_iff_eq]
      match i, hi with
      | 0, _ => exact .inl e
      | 1, _ => exact .inr (.inl e)
      | 2, _ => exact .inr (.inr (.inl e))
      | 3, _ => exact .inr (.inr (.inr e))
  ext d
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [mem_rimRegions, chainDarts, mem_union, List.mem_toFinset, key]
  refine or_congr_right ⟨fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨x, hx, hxu⟩ := Finset.mem_image.1 hm
    obtain ⟨v, rfl⟩ := (cutEquiv P).surjective x
    rw [cut_glue, EmbeddingLike.apply_eq_iff_eq] at hxu
    rw [← hxu, P.cutGlue_cutGlue]
    exact (key v).1 (List.mem_toFinset.1 hx)
  · refine Finset.mem_image.2 ⟨_, List.mem_toFinset.2 ((key _).2 hm), ?_⟩
    rw [cut_glue, P.cutGlue_cutGlue]

namespace IsBallRim

variable (h : P.IsBallRim s A)
include h

/-- **The cells over a band disc are a rim record**, when they are a cap over the quads. The chain
of the record is closed exactly when the cap has no lake at its rim, and the inner marks are few. -/
theorem exists_rimRecord (hG : C.IsGoodStage) (hu : (C.cut P).IsUseful)
    (hP : ∀ p : Point P.count, ∃ q, C.kind q.1 = .lake ∧ Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q)
    (hcap : ∀ N : Finset (Fin (C.cut P).size), (∀ d, d ∈ N ↔ h.IsOver d) → ∀ out closed,
      h.opened.IsOuterChain out closed →
      (∀ o, o ∈ out ↔ ∃ p, P.IsFrontier A p ∧ s p = false ∧ o = cutEquiv P (.along p)) →
      (closed = true ↔ P.lakeEnds A = 0) → ∃ lakes : Fin 3,
        closed = decide ((lakes : ℕ) = 0) ∧ P.innerMarks A ≤ (lakes : ℕ) - 1 ∧
        ∀ (X : PatternedComplex) (f : Fin X.size → Fin h.opened.size), IsPartMap f →
          (∀ d, d ∈ N ↔ ∃ x, f x = d) → ∀ out', out'.map f = out → X.IsCap out' lakes) :
    ∃ r, P.IsRimRecord s A r ∧ h.opened.IsOuterChain r.out (decide ((r.lakes : ℕ) = 0)) ∧
      P.innerMarks A ≤ (r.lakes : ℕ) - 1 := by
  classical
  obtain ⟨col, hcol, hfalse, htriv, hnone⟩ := h.exists_rimColour hG hu hP
  obtain ⟨out, closed, hchain, hout, hclosed⟩ := h.exists_rimChain hG
  set N := univ.filter fun d => h.IsOver d
  have hN : ∀ d, d ∈ N ↔ h.IsOver d := fun d => by simp [N]
  obtain ⟨lakes, hclo, hmarks, hX⟩ := hcap N hN out closed hchain hout hclosed
  have hquad : ∀ o ∈ out, ∃ p, P.IsFrontier A p ∧ s p = false ∧ o = cutEquiv P (.along p) ∧
      P.IsRimQuadDart s A (.along p) := fun o ho => by
    obtain ⟨p, hp, hd, e⟩ := (hout o).1 ho
    exact ⟨p, hp, hd, e, (h.isRimQuadDart_along_iff hd).2 hp⟩
  have hclosedN : ∀ d e, d ∈ N → h.opened.componentSetoid d e → e ∈ N := fun d e hd hde =>
    (hN e).2 ((h.isOver_congr hde).1 ((hN d).1 hd))
  obtain ⟨r, hnode, hr, hl, hcoll⟩ := h.isUngluable_rimRegions.exists_capRecord_of_isCap
    (chainDarts_eq_rimRegions hout) (N := N) (fun o ho => by
      obtain ⟨p, -, -, rfl, hq⟩ := hquad o ho
      exact (hN _).2 (h.isOver_of_isRimQuadDart hq))
    (fun d hd => hclosedN d _ hd (Relation.EqvGen.rel _ _ (Or.inl rfl)))
    (fun d hd => hclosedN d _ hd (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))))
    (fun d hd => hclosedN d _ hd (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl)))) hX ∅
  refine ⟨r, ⟨h.disc, h.coorient, hcoll, fun p hp => hnode.symm ▸ (hN _).2
    (h.isOver_seg_upperGap hp), hr.symm ▸ hout, fun o ho hg => ?_⟩, ?_, hl.symm ▸ hmarks⟩
  swap
  · rw [hr, hl, ← hclo]
    exact hchain
  obtain ⟨p, -, -, rfl, hq⟩ := hquad o (hr ▸ ho)
  exact h.not_isOver_glue_of_isRimQuadDart hcol hfalse hG hP htriv hnone hq
    ((hN _).1 (hnode ▸ hg))

end IsBallRim

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
