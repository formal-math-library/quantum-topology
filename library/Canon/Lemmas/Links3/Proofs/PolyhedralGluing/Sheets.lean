/-
Two-sided surfaces in a patterned complex.
-/
import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.PatternedComplex
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Unglue
import Canon.Published3.PolyhedralGluing.TwoSided

/-!
# Sheets and two-sided surfaces

The certificate of knottedness cuts a patterned complex open along sheets: glued regions with a side
for each. The two-sided surfaces in the gluing of the complex are the sheets for which two regions
that meet at an edge of the complex cut open have the same side, which is one of the conditions on
proper sheets.

## Main results

* `Published3.Links.PatternedComplex.sheets`: the sheets of a two-sided surface.
* `Published3.Links.PatternedComplex.exists_twoSidedSurface_iff`: the sheets that are two-sided
  surfaces.
-/

namespace Published3.Links.PatternedComplex

open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open StateCircles PolyhedralGluing

variable {C : PatternedComplex}

open scoped Classical in
/-- The sheets of a two-sided surface. -/
noncomputable def sheets (T : TwoSidedSurface (gluing C)) : C.Sheets where
  carrier := {d | d ∈ T.faces}
  isUngluable :=
    { kind := fun _ hd => (C.glue_ne_iff _).1 fun h =>
        (T.side_glue _).2 (Finset.mem_filter.1 hd).2 (congrArg T.side h)
      next_mem := fun _ hd => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        T.next_mem (Finset.mem_filter.1 hd).2⟩
      glue_mem := fun d hd => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (T.side_glue _).1 fun h => (T.side_glue d).2 (Finset.mem_filter.1 hd).2
          (h.symm.trans (congrArg T.side (C.glue_glue d)))⟩ }
  side := T.side
  side_next _ hd := T.side_next (Finset.mem_filter.1 hd).2
  side_glue d hd := Bool.eq_not_of_ne ((T.side_glue d).2 (Finset.mem_filter.1 hd).2)

open scoped Classical in
/-- Sheets are those of a two-sided surface exactly when the two regions at an inner edge of the
complex cut open have the same side. -/
theorem exists_twoSidedSurface_iff (S : C.Sheets) :
    (∃ T : TwoSidedSurface (gluing C), (sheets T).carrier = S.carrier ∧
      ∀ d ∈ S.carrier, (sheets T).side d = S.side d) ↔
      ∀ d, S.mem d = true → S.mem (S.openMate d) = true → S.side (S.openMate d) = S.side d := by
  constructor
  · rintro ⟨T, hT, hs⟩ d hd he
    have hT' (x : Fin C.size) : x ∈ T.faces ↔ x ∈ S.carrier := by simp [← hT, sheets]
    have hle : circleSetoid C.flip S.isUngluable.keptGlue ≤ Setoid.ker T.side :=
      circleSetoid_le (fun x => (T.side_flip x).symm) fun x => by
        rw [IsUngluable.keptGlue_apply]
        split_ifs with hx
        · rfl
        · exact (not_not.1 (mt (T.side_glue x).1 (mt (hT' x).1 hx))).symm
    have := hle (circleSetoid_boundaryMate (C := S.unglue) d)
    rw [← hs _ (of_decide_eq_true hd), ← hs _ (of_decide_eq_true he)]
    exact this.symm
  · intro h
    have key : ∀ x ∈ S.carrier, ∀ y ∈ S.carrier,
        circleSetoid C.flip S.isUngluable.keptGlue x y → S.side y = S.side x := by
      intro x hx y hy hxy
      rcases eq_or_eq_boundaryMate (C := S.unglue) (S.kind_unglue_ne_glued (decide_eq_true hx))
        (S.kind_unglue_ne_glued (decide_eq_true hy)) hxy with e | e
      · rw [e]
      · rw [e]
        exact h x (decide_eq_true hx) (decide_eq_true (e ▸ hy))
    let side : Fin C.size → Bool := fun d => decide (∃ x ∈ S.carrier,
      circleSetoid C.flip S.isUngluable.keptGlue d x ∧ S.side x = true)
    have congr : ∀ d e, circleSetoid C.flip S.isUngluable.keptGlue d e → side d = side e :=
      fun d e hde => decide_eq_decide.2 <| exists_congr fun x => and_congr_right fun _ =>
        and_congr_left fun _ => ⟨fun k => Setoid.trans' _ (Setoid.symm' _ hde) k,
          fun k => Setoid.trans' _ hde k⟩
    have of_mem : ∀ d ∈ S.carrier, side d = S.side d := fun d hd => by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact ⟨fun ⟨x, hx, hdx, hsx⟩ => key d hd x hx hdx ▸ hsx,
        fun k => ⟨d, hd, Setoid.refl' _ d, k⟩⟩
    refine ⟨⟨S.carrier, side, fun d => (congr _ _ (circleSetoid_left _ _ d)).symm, fun d => ?_,
      fun {d} hd => S.isUngluable.next_mem d hd, fun {d} hd => ?_⟩, by simp [sheets], of_mem⟩
    · by_cases hd : d ∈ S.carrier
      · refine iff_of_true ?_ hd
        change side (C.glue d) ≠ side d
        rw [of_mem d hd, of_mem _ (S.isUngluable.glue_mem d hd), S.side_glue d hd]
        simp
      · refine iff_of_false (not_not.2 ?_) hd
        have := congr _ _ (circleSetoid_right C.flip S.isUngluable.keptGlue d)
        rw [IsUngluable.keptGlue_apply, if_neg hd] at this
        exact this.symm
    · change side (C.next d) = side d
      rw [of_mem d hd, of_mem _ (S.isUngluable.next_mem d hd), S.side_next d hd]

end Published3.Links.PatternedComplex
