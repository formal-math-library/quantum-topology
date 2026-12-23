/-
The gaps and points of a pattern in the regions without gluing.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BoundarySurface
import Canon.Lemmas.NormalSurfaces.Knottedness.CycleChords
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.Noncrossing
import Canon.Lemmas.NormalSurfaces.Knottedness.Strip

/-!
# Gaps and points in the boundary

A point or a gap in a region without gluing has one other copy in the boundary, on the other
dart there at the same edge of the complex. The rims of the regions, jumped along the arcs, are
the rims of the pieces into which the arcs cut the boundary.

## Main definitions

* `PatternedComplex.Pattern.mateGap`, `matePoint`: the other copy in the boundary.
* `PatternedComplex.Pattern.succPerm`, `chordPerm`: going along a rim, and jumping along an arc.

## Main results

* `PatternedComplex.Pattern.gapSetoid_iff_mateGap`, `circleSetoid_iff_matePoint`: there are no
  further copies.
* `PatternedComplex.Pattern.nextGap_eq`: the rim of a piece goes along and jumps.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles Function

variable {C : PatternedComplex} (P : C.Pattern)

/-- The gap seen from the other dart in the boundary at its edge. -/
noncomputable def mateGap : Perm (Place P.count) :=
  Involutive.toPerm (P.reverseGap C.boundaryMate P.count_boundaryMate)
    (P.reverseGap_reverseGap boundaryMate_boundaryMate P.count_boundaryMate)

/-- The point seen from the other dart in the boundary at its edge. -/
noncomputable def matePoint : Perm (Point P.count) :=
  reversePoint C.boundaryMate boundaryMate_boundaryMate P.count_boundaryMate

/-- The next place along a rim, as a permutation of the places. -/
noncomputable def succPerm : Perm (Place P.count) :=
  Equiv.ofBijective (succPlace P.count) <| Finite.surjective_iff_bijective.1 fun x => by
    by_cases h : x.2.1 = 0
    · refine ⟨⟨C.next.symm x.1, Fin.last _⟩, ?_⟩
      simp only [succPlace, Fin.val_last, lt_irrefl, dite_false]
      exact Place.ext_val (C.next.apply_symm_apply x.1) h.symm
    · refine ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩, ?_⟩
      rw [succPlace, dif_pos (show x.2.1 - 1 < P.count x.1 by omega)]
      exact Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero h)

/-- The place of a point goes to that of the other end of its arc; corners stay. -/
noncomputable def chordPerm : Perm (Place P.count) :=
  let g : Place P.count → Place P.count := fun x =>
    if h : x.2.1 = 0 then x else (P.arc ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩).place
  have hp : ∀ p : Point P.count, g p.place = (P.arc p).place := fun p => by
    refine (dif_neg (by simp [Point.place])).trans (congrArg (fun q => (P.arc q).place) ?_)
    exact Point.ext_val rfl (by simp [Point.place])
  have hg : Involutive g := fun x => by
    by_cases h : x.2.1 = 0
    · rw [show g x = x from dif_pos h, show g x = x from dif_pos h]
    · rw [show x = Point.place ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩ from
        Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero h).symm, hp, hp, P.arc_arc]
  hg.toPerm g

/-- The successor permutation is the successor of a place. -/
@[simp]
theorem coe_succPerm : ⇑P.succPerm = succPlace P.count :=
  rfl

/-- The mate of a gap lies on the mate on the boundary. -/
@[simp]
theorem fst_mateGap (x : Place P.count) : (P.mateGap x).1 = C.boundaryMate x.1 :=
  rfl

/-- The number of the mate of a gap, counted from the other end. -/
theorem val_mateGap (x : Place P.count) : (P.mateGap x).2.1 = P.count x.1 - x.2.1 :=
  rfl

/-- Taking the mate of a gap twice returns. -/
theorem mateGap_mateGap (x : Place P.count) : P.mateGap (P.mateGap x) = x :=
  P.reverseGap_reverseGap boundaryMate_boundaryMate P.count_boundaryMate x

/-- The mate of a point lies on the mate on the boundary. -/
@[simp]
theorem fst_matePoint (p : Point P.count) : (P.matePoint p).1 = C.boundaryMate p.1 :=
  fst_reversePoint _ boundaryMate_boundaryMate P.count_boundaryMate p

/-- The numbers of the points at a pair of mates are opposite. -/
theorem val_matePoint {p : Point P.count} (h : C.kind p.1 ≠ .glued) :
    (P.matePoint p).2.1 = P.count p.1 - 1 - p.2.1 :=
  val_reversePoint boundaryMate_boundaryMate P.count_boundaryMate (boundaryMate_ne h)

/-- Taking the mate of a point twice returns. -/
theorem matePoint_matePoint (p : Point P.count) : P.matePoint (P.matePoint p) = p :=
  P.matePoint.symm_apply_apply p

/-- The gap after a point is the gap before its mate. -/
theorem mateGap_gapBefore {p : Point P.count} (h : C.kind p.1 ≠ .glued) :
    P.mateGap (P.gapBefore p) = (P.matePoint p).place := by
  refine Place.ext_val (P.fst_matePoint p).symm ?_
  have := p.2.2
  simp only [val_mateGap, gapBefore, Point.place, Fin.val_succ, P.val_matePoint h,
    Fin.val_castSucc]
  omega

/-- The mate of the gap after a point is the gap before its mate. -/
theorem mateGap_place {p : Point P.count} (h : C.kind p.1 ≠ .glued) :
    P.mateGap p.place = P.gapBefore (P.matePoint p) := by
  have hm : C.kind (P.matePoint p).1 ≠ .glued := by
    rw [P.fst_matePoint]; exact kind_boundaryMate_ne h
  rw [← P.mateGap_mateGap (P.gapBefore _), P.mateGap_gapBefore hm, P.matePoint_matePoint]

/-- Corners stay. -/
theorem chordPerm_of_zero {x : Place P.count} (h : x.2.1 = 0) : P.chordPerm x = x :=
  dif_pos h

/-- The place of a point goes to that of the other end of its arc. -/
@[simp]
theorem chordPerm_place (p : Point P.count) : P.chordPerm p.place = (P.arc p).place := by
  have h : p.place.2.1 ≠ 0 := Nat.succ_ne_zero _
  show (if h : p.place.2.1 = 0 then p.place else
    (P.arc ⟨p.1, ⟨p.place.2.1 - 1, by have := p.2.2; simp [Point.place]⟩⟩).place) = _
  rw [dif_neg h]
  exact congrArg (fun q => (P.arc q).place) (Point.ext_val rfl (by simp [Point.place]))

/-- The rim of a piece goes along the rim of its region and jumps along the arcs. -/
theorem nextGap_eq (x : Place P.count) : P.nextGap x = P.chordPerm (P.succPerm x) := by
  rw [coe_succPerm, nextGap, succPlace]
  split
  · next h => exact (P.chordPerm_place ⟨x.1, ⟨x.2.1, h⟩⟩).symm
  · exact (P.chordPerm_of_zero rfl).symm

/-- The places of a region are one cycle. -/
theorem sameCycle_succPerm_iff {x y : Place P.count} :
    P.succPerm.SameCycle x y ↔ C.SameRegion x.1 y.1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    rw [Perm.coe_pow, coe_succPerm]
    exact sameRegion_iterate_succPlace x n
  · obtain ⟨n, hn⟩ := exists_iterate_succPlace_eq h
    exact ⟨n, by rw [zpow_natCast, Perm.coe_pow, coe_succPerm, hn]⟩

/-- A moved place is that of a point. -/
theorem exists_place_of_chordPerm_ne {x : Place P.count} (h : P.chordPerm x ≠ x) :
    ∃ p : Point P.count, p.place = x := by
  have hx : x.2.1 ≠ 0 := fun e => h (P.chordPerm_of_zero e)
  exact ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩, Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero hx)⟩

/-- The arcs are chords without crossings. -/
theorem cycleBetween_chordPerm {x y : Place P.count} (hx : P.chordPerm x ≠ x)
    (hy : P.chordPerm y ≠ y) (h : CycleBetween P.succPerm x (P.chordPerm x) y) :
    CycleBetween P.succPerm x (P.chordPerm x) (P.chordPerm y) := by
  obtain ⟨p, rfl⟩ := P.exists_place_of_chordPerm_ne hx
  obtain ⟨q, rfl⟩ := P.exists_place_of_chordPerm_ne hy
  rw [chordPerm_place] at h ⊢
  rw [chordPerm_place]
  exact P.between_arc p q h

/-- A point has one other copy in the boundary at most. -/
theorem circleSetoid_iff_matePoint {p q : Point P.count} (hp : C.kind p.1 ≠ .glued)
    (hq : C.kind q.1 ≠ .glued) :
    circleSetoid P.flipPoint P.gluePoint p q ↔ q = p ∨ q = P.matePoint p := by
  have hrel : circleSetoid P.flipPoint P.gluePoint p (P.matePoint p) := by
    obtain ⟨x, ⟨y, rfl, hy, hrel⟩, hxe⟩ := exists_apply_eq_chainEnd C.flip_flip C.flip_ne
      C.glue_glue (glue_eq_self_iff.2 hp)
      (P := fun x => ∃ y : Point P.count, y.1 = x ∧ y.2.1 = p.2.1 ∧
        circleSetoid P.flipPoint P.gluePoint p y)
      ⟨p, rfl, rfl, Setoid.refl' _ _⟩
      fun x ⟨y, hyx, hy, hrel⟩ hne => by
        subst hyx
        refine ⟨P.gluePoint (P.flipPoint y), by simp, ?_, Setoid.trans' _ hrel
          (Setoid.trans' _ (circleSetoid_left _ _ y) (circleSetoid_right _ _ _))⟩
        have := y.2.2
        have hk : C.kind (C.flip y.1) = .glued := (C.glue_ne_iff _).1 hne
        have hcf : P.count (P.flipPoint y).1 = P.count y.1 := by simp [P.count_flip]
        rw [P.val_gluePoint (by rwa [fst_flipPoint])]
        have := P.val_flipPoint y
        omega
    have hlast : P.flipPoint y = P.matePoint p := by
      refine Point.ext_val (by simp only [fst_flipPoint, fst_matePoint]; exact hxe) ?_
      have hc : P.count y.1 = P.count p.1 := by
        rw [← P.count_flip y.1, hxe]
        exact P.count_boundaryMate p.1
      rw [P.val_flipPoint, P.val_matePoint hp]
      omega
    exact hlast ▸ Setoid.trans' _ hrel (circleSetoid_left _ _ y)
  refine ⟨fun h => or_iff_not_imp_left.2 fun hne => ?_, ?_⟩
  · obtain ⟨z, -, huniq⟩ := existsUnique_other_fixed P.flipPoint_flipPoint P.flipPoint_ne
      P.gluePoint_gluePoint (P.gluePoint_eq_self hp)
    refine (huniq q ⟨hne, P.gluePoint_eq_self hq, h⟩).trans (huniq _ ⟨fun e => ?_, ?_, hrel⟩).symm
    · exact boundaryMate_ne hp (by rw [← fst_matePoint, e])
    · exact P.gluePoint_eq_self (by rw [fst_matePoint]; exact kind_boundaryMate_ne hp)
  · rintro (rfl | rfl)
    · exact Setoid.refl' _ _
    · exact hrel

/-- A gap has one other copy in the boundary at most. -/
theorem gapSetoid_iff_mateGap {x y : Place P.count} (hx : C.kind x.1 ≠ .glued)
    (hy : C.kind y.1 ≠ .glued) : P.gapSetoid x y ↔ y = x ∨ y = P.mateGap x := by
  classical
  have hrel : P.gapSetoid x (P.mateGap x) := P.gapSetoid_boundaryMate hx x.2
  refine ⟨fun h => or_iff_not_imp_left.2 fun hne => ?_, ?_⟩
  · let a : Perm (Place P.count) := Involutive.toPerm P.flipGap P.flipGap_flipGap
    let g : Place P.count → Place P.count := fun z =>
      if C.glue z.1 = z.1 then z else P.glueGap z
    have hg : Involutive g := fun z => by
      by_cases hz : C.glue z.1 = z.1
      · simp [g, hz]
      · have hz' : C.glue (C.glue z.1) ≠ C.glue z.1 := fun e => hz (C.glue.injective e)
        simp [g, hz, hz', P.glueGap_glueGap]
    let b : Perm (Place P.count) := hg.toPerm g
    have hfix : ∀ z : Place P.count, C.kind z.1 ≠ .glued → b z = z := fun z hz => by
      show g z = z
      simp only [g, glue_eq_self_iff.2 hz, if_true]
    have hle : ∀ u w, P.gapSetoid u w → circleSetoid a b u w := by
      intro u w huw
      induction huw with
      | rel u w h =>
        rcases h with rfl | ⟨hne, rfl⟩
        · exact circleSetoid_left a b u
        · exact (show b u = P.reverseGap C.glue P.count_glue u from if_neg hne) ▸
            circleSetoid_right a b u
      | refl => exact Setoid.refl' _ _
      | symm _ _ _ ih => exact Setoid.symm' _ ih
      | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
    obtain ⟨z, -, huniq⟩ := existsUnique_other_fixed (a := a) (b := b) P.flipGap_flipGap
      (fun z e => C.flip_ne z.1 (congrArg Sigma.fst e)) hg (hfix x hx)
    refine (huniq y ⟨hne, hfix y hy, hle _ _ h⟩).trans
      (huniq _ ⟨fun e => ?_, ?_, hle _ _ hrel⟩).symm
    · exact boundaryMate_ne hx (congrArg Sigma.fst e)
    · exact hfix _ (by rw [fst_mateGap]; exact kind_boundaryMate_ne hx)
  · rintro (rfl | rfl)
    · exact Setoid.refl' _ _
    · exact hrel

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
