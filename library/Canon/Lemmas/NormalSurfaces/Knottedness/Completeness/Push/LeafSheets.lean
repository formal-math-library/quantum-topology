/-
The sheets of a cut plated along a leaf list.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.Receivers
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.PlatedSheets

/-!
# The sheets of a cut plated along a leaf list

In a leaf list the leaves have an arc along every region of their chains, and so has a group
received in the bundle.  So the sheets at the ends of the product part exist as soon as the given
groups received outside the bundle have such arcs and no kept parallel gap is inward for either
coorientation.

## Main results

* `Pattern.IsLeafList.exists_along_of_side`, `Pattern.IsLeafList.exists_isSheetedEnds_plated`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

variable {C : PatternedComplex} {P : C.Pattern}

/-- In a leaf list the receiving regions have an arc at an end. -/
theorem IsLeafList.exists_along_of_side
    {hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)}
    {es rs : List (C.cut P).CapRecord} (h : IsLeafList hV es rs) {D : (C.cut P).PlateData}
    {kept : Finset (Fin (C.cut P).size)} (hD : D.IsPlateOf kept ((C.cut P).receivedPlates rs))
    (harc : ∀ r ∈ es, ∀ o ∈ r.out,
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      ∃ q, cutEquiv P (.along q) = o ∨
        cutEquiv P (.along q) = (C.cut P).next ((C.cut P).next o))
    {i : Fin D.sides} {e : Fin (C.cut P).size} (he : D.side i = some e) :
    ∃ q, cutEquiv P (.along q) = e ∨
      cutEquiv P (.along q) = (C.cut P).next ((C.cut P).next e) := by
  refine Pattern.exists_along_of_side hD (fun r hr o ho => ?_) he
  rcases h.mem r hr with hes | ⟨x, -, hleaf, -⟩
  · by_cases hg : (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)
    · obtain hout | ⟨-, -, hrec⟩ := h.receivers r hr
      · exact absurd hg (hout o ho)
      · obtain ⟨p, hp⟩ := (hrec o ho).1
        have hk : C.kind p.1 = .glued := by
          by_contra hk
          refine (h.collapse.out_mem r hr o ho).2 ?_
          have e : o = cutEquiv P (.along p) := by
            rw [← (C.cut P).glue_glue o, hp, cut_glue, cutGlue, if_neg hk]
          rw [hp, ← e]
          exact (h.collapse.out_mem r hr o ho).1
        refine ⟨P.gluePoint (P.arc p), .inl ?_⟩
        rw [← (C.cut P).glue_glue o, hp, cut_glue, cutGlue, if_pos hk]
    · exact harc r hes o ho hg
  · obtain ⟨p, hp⟩ := exists_along_of_isLeafGroup hleaf ho
    exact ⟨p, .inl hp⟩

/-- **The sheets of a cut plated along a leaf list.** -/
theorem IsLeafList.exists_isSheetedEnds_plated
    {hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)}
    {es rs : List (C.cut P).CapRecord} (h : IsLeafList hV es rs) {t : Point P.count → Bool}
    (ht : P.IsCoorientation t) {D : (C.cut P).PlateData}
    (hD : D.IsPlateOf ((C.cut P).keptDarts rs) ((C.cut P).receivedPlates rs))
    (harc : ∀ r ∈ es, ∀ o ∈ r.out,
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      ∃ q, cutEquiv P (.along q) = o ∨
        cutEquiv P (.along q) = (C.cut P).next ((C.cut P).next o))
    (hcoh : ∀ y, P.IsParallelGap y → cutEquiv P (.seg y) ∈ (C.cut P).keptDarts rs →
      ¬ P.IsInwardGap t y ∧ ¬ P.IsInwardGap (fun p => !t p) y) :
    ∃ S, ((C.cut P).plated D).IsSheetedEnds
        ((D.verticals (P.bundleVerticals P.parallelGaps)
          ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
        S ∧
      (∀ b p (h : cutEquiv P (.beside p) ∈ D.kept),
        D.dartNumber (.old ⟨_, h⟩) ∈ S b ↔ t p = b) ∧
      ∀ b u, D.dartNumber u ∈ S b → InSheet t D u b :=
  ht.exists_isSheetedEnds_plated h.collapse hD
    (fun _ _ he => h.exists_along_of_side hD harc he) hcoh

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
