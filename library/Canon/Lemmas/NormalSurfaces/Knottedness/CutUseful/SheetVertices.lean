/-
The vertices on one side of a cut.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.SheetSide
import Canon.Lemmas.NormalSurfaces.Knottedness.Useful

/-!
# Vertices of a sheet

A vertex of the cut complex on one side of the cut is the end of one chain of segments glued one to
the next, which leaves the side there. Every dart at the vertex tells the chain: a dart of the side
by turning once, a dart with the side beyond its edge by turning twice, any other by itself.

## Main definitions

* `PatternedComplex.HasSheetVertices`: the vertices of a set of lakes as on one side of a cut.

## Main results

* `PatternedComplex.Pattern.IsCoorientation.hasSheetVertices_sheetLakes`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex}

/-- A vertex of the set is the end of one chain of edges leaving it. -/
structure HasSheetVertices (S : Finset (Fin C.size)) : Prop where
  /-- Two darts of the set at one vertex turn to one chain. -/
  sheet : ∀ u ∈ S, ∀ v ∈ S, C.vertexSetoid u v → C.endSetoid (C.rot u) (C.rot v)
  /-- A dart with the set beyond its edge turns twice to the chain. -/
  beside : ∀ u ∈ S, ∀ d, C.flip d ∈ S → C.vertexSetoid u d →
    C.endSetoid (C.rot u) (C.rot (C.rot d))
  /-- Other darts at the vertex are in the chain. -/
  off : ∀ u ∈ S, ∀ d ∉ S, C.flip d ∉ S → C.vertexSetoid u d → C.endSetoid (C.rot u) d

namespace Pattern

variable {P : C.Pattern}

/-- The segment after the point at the tail of a dart of the cut complex. -/
def tailSegment : P.CutDart → P.CutDart
  | .seg x => .seg x
  | .along p => .seg (P.flipPoint p).place
  | .beside p => .seg (P.arc p).place

/-- The point at the tail of a dart, if there is one. -/
def tailPointOf : P.CutDart → Option (Point P.count)
  | .seg x => if h : 0 < x.2.1 then some ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩ else none
  | .along p => some (P.flipPoint p)
  | .beside p => some (P.arc p)

/-- A gap at the tail of its edge has no point at its tail. -/
theorem tailPointOf_seg_eq_none (y : Place P.count) (hy : y.2.1 = 0) :
    tailPointOf (.seg y) = none :=
  dif_neg (by omega)

/-- Turning round a tail keeps the segment and the side there. -/
theorem tail_step_rot {s : Point P.count → Bool} (w : P.CutDart) :
    ((tailPointOf w).isSome → (C.cut P).endSetoid (cutEquiv P (tailSegment w))
        (cutEquiv P (tailSegment (P.cutNext (P.cutFlip w))))) ∧
      (tailPointOf w).map s = (tailPointOf (P.cutNext (P.cutFlip w))).map s := by
  rcases w with x | p | p
  · have hx2 := x.2.2
    by_cases hx : 0 < x.2.1
    · have hq : P.cutNext (P.cutFlip (.seg x)) =
          .along ⟨C.flip x.1, ⟨P.count x.1 - x.2.1, by rw [P.count_flip]; omega⟩⟩ :=
        P.cutNext_seg_eq_along rfl rfl
      have he : P.flipPoint ⟨C.flip x.1, ⟨P.count x.1 - x.2.1, by rw [P.count_flip]; omega⟩⟩ =
          ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩ :=
        Point.ext_val (by simp [C.flip_flip]) (by
          rw [val_flipPoint]
          simp only [P.count_flip]
          omega)
      rw [hq]
      refine ⟨fun _ => ?_, ?_⟩
      · simp only [tailSegment, he]
        rw [show Point.place (⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩ : Point P.count) = x from
          Place.ext_val rfl (Nat.sub_add_cancel hx)]
      · simp only [tailPointOf, he]
        rw [dif_pos hx]
    · have hq : P.cutNext (P.cutFlip (.seg x)) = .seg ⟨C.next (C.flip x.1), 0⟩ :=
        P.cutNext_seg_eq_seg (by simp [show x.2.1 = 0 by omega, P.count_flip]) rfl rfl
      rw [hq]
      refine ⟨fun e => ?_, ?_⟩
      · simp [tailPointOf_seg_eq_none x (by omega)] at e
      · simp only [tailPointOf_seg_eq_none x (by omega),
          tailPointOf_seg_eq_none ⟨C.next (C.flip x.1), 0⟩ rfl]
  · simp [cutFlip, cutNext, tailSegment, tailPointOf, P.arc_arc]
  · refine ⟨fun _ => ?_, ?_⟩
    · simp [cutFlip, cutNext, tailSegment]
    · have : 0 < ((P.arc p).place).2.1 := by simp [Point.place]
      simp only [cutFlip, cutNext, tailPointOf, dif_pos this]
      exact congrArg (Option.map s ∘ some) (Point.ext_val rfl (by simp [Point.place]))

/-- Across the gluing the segments at a tail are one edge and the sides agree. -/
theorem tail_step_glue {s : Point P.count → Bool} (hs : P.IsCoorientation s) (w : P.CutDart)
    (hk : P.cutKind w = .glued) :
    ((tailPointOf w).isSome → (C.cut P).endSetoid (cutEquiv P (tailSegment w))
        (cutEquiv P (tailSegment (P.cutNext (P.cutGlue w))))) ∧
      (tailPointOf w).map s = (tailPointOf (P.cutNext (P.cutGlue w))).map s := by
  rcases w with x | p | p
  · replace hk : C.kind x.1 = .glued := hk
    have hx2 := x.2.2
    by_cases hx : 0 < x.2.1
    · let q : Point P.count := ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩
      let r : Point P.count := ⟨C.glue x.1, ⟨P.count x.1 - x.2.1, by rw [P.count_glue]; omega⟩⟩
      have hq : P.cutNext (P.cutGlue (.seg x)) = .along r := by
        rw [cutGlue, if_pos hk]
        exact P.cutNext_seg_eq_along rfl rfl
      have hr : P.gluePoint q = r := Point.ext_val (by simp [q, r]) (by
        rw [P.val_gluePoint (p := q) hk]
        simp only [q, r]
        omega)
      rw [hq]
      refine ⟨fun _ => Relation.EqvGen.rel _ _ ⟨(cut_kind P _).trans hk, ?_⟩, ?_⟩
      · rw [cut_glue, cut_flip]
        refine congrArg (cutEquiv P) ?_
        simp only [tailSegment, cutGlue, hk, if_true, cutFlip]
        refine congrArg CutDart.seg (Place.ext_val (by simp [r, Point.place]) ?_)
        show (P.flipPoint r).2.1 + 1 = _
        rw [val_flipPoint]
        simp only [r, P.count_glue]
        omega
      · show (tailPointOf (.seg x)).map s = (tailPointOf (.along r)).map s
        simp only [tailPointOf, dif_pos hx, Option.map_some]
        rw [hs.flip, ← hr, hs.glue q hk, Bool.not_not]
    · have hq : P.cutNext (P.cutGlue (.seg x)) = .seg ⟨C.next (C.glue x.1), 0⟩ := by
        rw [cutGlue, if_pos hk]
        exact P.cutNext_seg_eq_seg (by simp [show x.2.1 = 0 by omega, P.count_glue]) rfl rfl
      rw [hq]
      refine ⟨fun e => ?_, ?_⟩
      · simp [tailPointOf_seg_eq_none x (by omega)] at e
      · simp only [tailPointOf_seg_eq_none x (by omega),
          tailPointOf_seg_eq_none ⟨C.next (C.glue x.1), 0⟩ rfl]
  · replace hk : C.kind p.1 = .glued := hk
    have hq : P.cutNext (P.cutGlue (.along p)) = .seg (P.gluePoint p).place := by
      rw [cutGlue, if_pos hk]
      simp only [cutNext, P.arc_gluePoint, P.arc_arc]
    rw [hq]
    refine ⟨fun _ => Setoid.symm' _ (Relation.EqvGen.rel _ _
      ⟨(cut_kind P _).trans (by simp [tailSegment, cutKind, Point.place, C.kind_glue, hk]),
        ?_⟩), ?_⟩
    · rw [cut_glue, cut_flip]
      refine congrArg (cutEquiv P) ?_
      have hg : C.kind (P.gluePoint p).place.1 = .glued := by
        simp [Point.place, C.kind_glue, hk]
      simp only [tailSegment, cutGlue, if_pos hg, cutFlip]
      refine congrArg CutDart.seg (Place.ext_val (by simp [Point.place, C.glue_glue]) ?_)
      have := p.2.2
      simp only [Point.place, Fin.val_succ, fst_gluePoint, P.count_glue, val_flipPoint,
        P.val_gluePoint hk]
      omega
    · have : 0 < ((P.gluePoint p).place).2.1 := by simp [Point.place]
      simp only [tailPointOf, dif_pos this, Option.map_some]
      rw [hs.flip]
      refine congrArg some
        (Eq.trans ?_ (congrArg s (Point.ext_val rfl (by simp [Point.place]))))
      exact (hs.glue p hk).symm
  · cases hk

/-- **Darts at one vertex turn to one chain**, and have their points on one side. -/
theorem endSetoid_of_vertexSetoid {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    {u v : P.CutDart} (h : (C.cut P).vertexSetoid (cutEquiv P u) (cutEquiv P v)) :
    ((tailPointOf u).isSome → (C.cut P).endSetoid (cutEquiv P (tailSegment u))
        (cutEquiv P (tailSegment v))) ∧
      (tailPointOf u).map s = (tailPointOf v).map s := by
  let σ : P.CutDart → Option Bool := fun w => (tailPointOf w).map s
  suffices ∀ a b, (C.cut P).vertexSetoid a b →
      (((tailPointOf ((cutEquiv P).symm a)).isSome → (C.cut P).endSetoid
          (cutEquiv P (tailSegment ((cutEquiv P).symm a)))
          (cutEquiv P (tailSegment ((cutEquiv P).symm b)))) ∧
        σ ((cutEquiv P).symm a) = σ ((cutEquiv P).symm b)) by
    simpa only [symm_apply_apply] using this _ _ h
  intro a b hab
  induction hab with
  | rel a b hab =>
    obtain ⟨w, rfl⟩ := (cutEquiv P).surjective a
    rcases hab with rfl | ⟨hk, rfl⟩
    · rw [cut_rot, symm_apply_apply, symm_apply_apply]
      exact tail_step_rot w
    · rw [cut_kind] at hk
      rw [cut_glue, cut_next, symm_apply_apply, symm_apply_apply]
      exact tail_step_glue hs w hk
  | refl a => exact ⟨fun _ => Setoid.refl' _ _, rfl⟩
  | symm a b _ ih =>
    refine ⟨fun e => Setoid.symm' _ (ih.1 ?_), ih.2.symm⟩
    have := congrArg Option.isSome ih.2
    simp only [σ, Option.isSome_map] at this
    exact this.trans e
  | trans a b c _ _ ih ih' =>
    refine ⟨fun e => Setoid.trans' _ (ih.1 e) (ih'.1 ?_), ih.2.trans ih'.2⟩
    have := congrArg Option.isSome ih.2
    simp only [σ, Option.isSome_map] at this
    exact this.symm.trans e

/-- **The vertices on one side of a cut.** -/
theorem IsCoorientation.hasSheetVertices_sheetLakes {s : Point P.count → Bool}
    (hs : P.IsCoorientation s) {b : Bool} :
    HasSheetVertices (P.sheetLakes s b) := by
  have hu : ∀ e ∈ P.sheetLakes s b, ∃ p, e = cutEquiv P (.beside p) ∧ s p = b := by
    intro e he
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective e
    rw [mem_sheetLakes] at he
    rcases u with x | p | p
    exacts [he.elim, he.elim, ⟨p, rfl, he⟩]
  have hrot : ∀ p : Point P.count,
      (C.cut P).rot (cutEquiv P (.beside p)) = cutEquiv P (tailSegment (.beside p)) := fun p => by
    rw [cut_rot]
    rfl
  refine ⟨fun u hu' v hv h => ?_, fun u hu' d hd h => ?_, fun u hu' d hd hd' h => ?_⟩ <;>
    obtain ⟨p, rfl, hp⟩ := hu u hu'
  · obtain ⟨q, rfl, -⟩ := hu v hv
    rw [hrot, hrot]
    exact (endSetoid_of_vertexSetoid hs h).1 rfl
  · obtain ⟨q, hq, -⟩ := hu _ hd
    obtain rfl : d = cutEquiv P (.along q) := by
      rw [← (C.cut P).flip_flip d, hq, cut_flip]
      rfl
    have e : (C.cut P).rot ((C.cut P).rot (cutEquiv P (.along q))) =
        cutEquiv P (tailSegment (.along q)) := by
      rw [cut_rot]
      show (C.cut P).rot (cutEquiv P (.beside (P.arc (P.flipPoint q)))) = _
      rw [hrot]
      simp [tailSegment, P.arc_arc]
    rw [hrot, e]
    exact (endSetoid_of_vertexSetoid hs h).1 rfl
  · obtain ⟨w, rfl⟩ := (cutEquiv P).surjective d
    obtain ⟨hch, hside⟩ := endSetoid_of_vertexSetoid hs h
    rw [cut_flip] at hd'
    rw [hrot]
    rcases w with x | q | q
    · exact hch rfl
    · simp only [cutFlip, mem_sheetLakes, IsSheetDart] at hd'
      simp only [tailPointOf, Option.map_some, Option.some.injEq, hs.arc, hs.flip, hp,
        Bool.not_inj_iff] at hside
      exact absurd hside.symm hd'
    · simp only [mem_sheetLakes, IsSheetDart] at hd
      simp only [tailPointOf, Option.map_some, Option.some.injEq, hs.arc, hp,
        Bool.not_inj_iff] at hside
      exact absurd hside.symm hd

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
