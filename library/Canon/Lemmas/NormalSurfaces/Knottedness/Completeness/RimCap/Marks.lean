/-
The marks on the upper side of a band disc, with the quads unglued.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Quads
import Canon.Lemmas.NormalSurfaces.Knottedness.GoodStage
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Unglue

/-!
# The marks on the upper side of a band disc

With the quads over the frontier unglued, the upper copy of a band disc is bounded by marks: where
it meets a lake and where it meets a quad. A segment rising from it is marked where the edge was or
where a quad meets a lake.

## Main definitions

* `PatternedComplex.Pattern.rimCornerSetoid`: the points at one corner of the upper copy.
* `PatternedComplex.Pattern.IsCornerEnd`: the points at which such a corner reaches marks.

## Main results

* `IsBallRim.mark_along`, `IsBallRim.mark_seg_upperGap`.
* `of_rimCornerSetoid`, `pieceGlue_eq_self_iff`: such a corner lies at one point, and where it ends.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

variable (P A) in
/-- Points at one corner of the upper copy of the disc, cut out along its frontier. -/
noncomputable def rimCornerSetoid : Setoid (Point P.count) :=
  circleSetoid P.flipPoint (P.pieceGlue fun q => A q ∧ A (P.gluePoint q))

variable (P A) in
/-- A point at which a corner of the upper copy ends: in a lake or on the frontier. -/
def IsCornerEnd (x : Point P.count) : Prop :=
  A x ∧ (C.kind x.1 = .lake ∨ P.IsFrontier A x)

/-- A corner of the cut out disc lies at one point of the surface, and in the disc. -/
theorem of_rimCornerSetoid (hflip : ∀ p, A (P.flipPoint p) ↔ A p) {x y : Point P.count}
    (h : P.rimCornerSetoid A x y) :
    circleSetoid P.flipPoint P.gluePoint x y ∧ (A x ↔ A y) := by
  induction h with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · exact ⟨circleSetoid_left _ _ a, (hflip a).symm⟩
    · rw [pieceGlue]
      split_ifs with hI
      · exact ⟨circleSetoid_right _ _ a, iff_of_true hI.1 hI.2⟩
      · exact ⟨Setoid.refl' _ _, Iff.rfl⟩
  | refl a => exact ⟨Setoid.refl' _ _, Iff.rfl⟩
  | symm a b _ ih => exact ⟨Setoid.symm' _ ih.1, ih.2.symm⟩
  | trans a b c _ _ ih ih' => exact ⟨Setoid.trans' _ ih.1 ih'.1, ih.2.trans ih'.2⟩

/-- The ends of corners are where the gluing of the cut out disc stays. -/
theorem pieceGlue_eq_self_iff {x : Point P.count} (hx : A x) :
    P.pieceGlue (fun q => A q ∧ A (P.gluePoint q)) x = x ↔ P.IsCornerEnd A x := by
  by_cases hk : C.kind x.1 = .glued
  · have hne : P.gluePoint x ≠ x := fun e =>
      (C.glue_ne_iff _).2 hk ((P.fst_gluePoint x).symm.trans (congrArg Sigma.fst e))
    constructor
    · intro e
      refine ⟨hx, Or.inr ⟨hx, fun hg => hne ?_⟩⟩
      exact (if_pos ⟨hx, hg⟩).symm.trans e
    · rintro ⟨-, hl | hf⟩
      · rw [hk] at hl
        cases hl
      · exact if_neg fun hI => hf.2 hI.2
  · have e := P.gluePoint_eq_self hk
    refine iff_of_true ?_ ⟨hx, Or.inl (kind_eq_lake_of_ne hk fun hc => ?_)⟩
    · rw [pieceGlue]
      split_ifs
      exacts [e, rfl]
    · have := x.2.2
      have := P.count_eq_zero_of_cap x.1 hc
      omega

namespace IsBallRim

variable (h : P.IsBallRim s A)

include h in
/-- The ends of a corner are on the rim together. -/
theorem isRim_iff_of_corner {x y : Point P.count} (hxy : P.rimCornerSetoid A x y) :
    P.IsRim A x ↔ P.IsRim A y :=
  isRim_congr (of_rimCornerSetoid h.disc.flip hxy).1

variable (hG : C.IsGoodStage)
include hG

/-- **The upper copy is marked exactly at lakes and at the frontier.** -/
theorem mark_along {p : Point P.count} (hA : A p) (hd : s p = false) :
    ((C.cut P).unglue h.isUngluable_rimRegions).mark (cutEquiv P (.along p)) = true ↔
      (C.kind p.1 = .lake ∨ P.IsFrontier A p) := by
  rw [mark_unglue, h.isUngluable_rimRegions.isUnglueMarked_iff (hG.steady.cut P), cut_flip,
    cut_mark, h.along_mem_rimRegions_iff hA hd]
  have hW : cutEquiv P (.beside p) ∉ P.rimRegions s A :=
    h.isUngluable_rimRegions.not_mem (by simp [cutKind])
  simp [cutMark, cutFlip, cutKind, hW]

/-- **A segment rising from the disc is marked exactly where the edge was and where a quad meets
a lake.** -/
theorem mark_seg_upperGap {a : Point P.count} (ha : A a) :
    ((C.cut P).unglue h.isUngluable_rimRegions).mark (cutEquiv P (.seg (P.upperGap s a))) = true ↔
      (C.mark a.1 = true ∨ (P.IsFrontier A a ∧ C.kind (C.flip a.1) = .lake) ∨
        (P.IsFrontier A (P.flipPoint a) ∧ C.kind a.1 = .lake)) := by
  have e : P.cutFlip (.seg (P.upperGap s a)) = .seg (P.upperGap s (P.flipPoint a)) := by
    rw [upperGap_flipPoint h.coorient]
    rfl
  rw [mark_unglue, h.isUngluable_rimRegions.isUnglueMarked_iff (hG.steady.cut P), cut_flip, e,
    h.seg_upperGap_mem_rimRegions_iff ha,
    h.seg_upperGap_mem_rimRegions_iff ((h.disc.flip a).2 ha)]
  simp [cutMark, cutKind, fst_upperGap]

end IsBallRim

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
