/-
Marks beside chains that are unglued, on inward gaps.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.InwardGap
import Canon.Lemmas.NormalSurfaces.Knottedness.RestComponents

/-!
# Marks of inward cells beside a chain

An inward gap is inward all round its segment. So when the verticals of unglued regions are not
inward, no segment of an inward gap gets a mark: none of its ends is a new lake. Edges along arcs
run between two lakes of the copies and get no mark either.

## Main results

* `Pattern.mark_unglue_eq_false_of_isInwardGap`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern}

/-- **Inward cells get no marks** when the unglued verticals are not inward. -/
theorem mark_unglue_eq_false_of_isInwardGap {W : Finset (Fin (C.cut P).size)}
    (hW : (C.cut P).IsUngluable W)
    (hseam : ∀ d, (C.cut P).mark d = true → (C.cut P).kind d = .lake)
    {t : Point P.count → Bool} (ht : P.IsCoorientation t)
    (hout : ∀ x, cutEquiv P (.seg x) ∈ W → ¬ P.IsInwardGap t x)
    {d : Fin (C.cut P).size} (hdW : d ∉ W) (hk : (C.cut P).kind d = .glued)
    (hin : P.IsInwardGap t (dartGap ((cutEquiv P).symm d))) :
    ((C.cut P).unglue hW).mark d = false := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  have hmark : (C.cut P).mark (cutEquiv P u) = false := Bool.eq_false_iff.2 fun e => by
    rw [hseam _ e] at hk
    cases hk
  rw [Equiv.symm_apply_apply] at hin
  rw [cut_kind] at hk
  rcases u with x | p | p
  · rw [Bool.eq_false_iff]
    intro hm
    rcases (mark_unglue hW _).1 hm with hm | ⟨w, -, hw, -, hwW, -⟩
    · rw [hmark] at hm
      cases hm
    let T : Fin (C.cut P).size → Prop := fun e =>
      ∃ z, e = cutEquiv P (.seg z) ∧ P.IsInwardGap t z
    have hflip : ∀ e, T e → T ((C.cut P).flip e) := by
      rintro _ ⟨z, rfl, hz⟩
      exact ⟨P.flipGap z, cut_flip P (.seg z), hz.flipGap ht⟩
    have hglue : ∀ e, T e → T (hW.keptGlue e) := by
      intro e he
      rw [IsUngluable.keptGlue_apply]
      split_ifs
      · exact he
      obtain ⟨z, rfl, hz⟩ := he
      rw [cut_glue, cutGlue]
      split_ifs with hzk
      · exact ⟨P.glueGap z, rfl, hz.glueGap ht hzk⟩
      · exact ⟨z, rfl, hz⟩
    obtain ⟨z, rfl, hz⟩ := (circleSetoid_le (r := Setoid.ker T)
      (fun e => propext ⟨hflip e, fun h => (C.cut P).flip_flip e ▸ hflip _ h⟩)
      (fun e => propext ⟨hglue e, fun h => hW.keptGlue_keptGlue e ▸ hglue _ h⟩) hw :
        T (cutEquiv P (.seg x)) = T w).mp ⟨x, rfl, hin⟩
    exact hout z hwW hz
  · refine hW.mark_unglue_eq_false hdW hmark ?_ ?_
    · rw [cut_flip, cut_kind]
      rfl
    · have hk' : C.kind p.1 = .glued := hk
      rw [cut_glue, cutGlue, if_pos hk', cut_flip, cut_kind]
      rfl
  · cases hk

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
