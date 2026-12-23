/-
The part of one component of a surface pushed off end lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Parts

/-!
# The part of one component of the pushed surface

For one component of the complement of the curves beside the lakes the part is connected. The class
of the pushed surface is that of the old one or its negative.

## Main results

* `IsEndLakes.isConnected_part_endKeep`, `IsEndLakes.not_isNull_endPush`.
* `IsEndLakes.exists_component`: a component of non-zero class is that of one split.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {K : Finset (Fin C.size)}
  {W : Point P.count → Prop}

namespace IsEndLakes

variable {s : Point P.count → Bool} {b : Bool} (hK : P.IsEndLakes s b K)
  (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps) (hs : P.IsCoorientation s)
include hK hS hcap hs

/-- Old curves that meet at a side are met by the pushed surface at a side. -/
theorem exists_markOwner_gluePoint {a : Point P.count} (hk : C.kind a.1 = .glued)
    (ha : ¬ P.IsEndPoint K a) (hg : ¬ P.IsEndPoint K (P.gluePoint a)) :
    ∃ q, P.markOwner K q = some ⟦a⟧ ∧
      P.markOwner K ((hK.endRun hS hcap hs).gluePoint q) = some ⟦P.gluePoint a⟧ := by
  set h := (hK.isEdgeBand hS hcap hs).isRunMarking
  have hcur : ∀ p : Point P.count,
      (⟦P.flipPoint p⟧ : Quotient (circleSetoid P.arc P.flipPoint)) = ⟦p⟧ := fun p =>
    Quotient.sound (Setoid.symm' _ (circleSetoid_right _ _ p))
  have main : ∀ a : Point P.count, C.kind a.1 = .glued → ¬ P.IsEndPoint K a →
      ¬ P.IsEndPoint K (P.gluePoint a) →
      ((¬ s a = b ∧ ¬ P.IsVerticalPoint K a) ∨ (a.2.1 = 0 ∧ IsEndVertical K a.1)) →
      ∃ q, P.markOwner K q = some ⟦a⟧ ∧
        P.markOwner K ((hK.endRun hS hcap hs).gluePoint q) = some ⟦P.gluePoint a⟧ := by
    intro a hk ha hg hcase
    rcases hcase with ⟨hsa, hv⟩ | ⟨h0, hv⟩
    · have ht : bandEndTail (P.endBand s b K) (cutEquiv P (.seg a.place)) :=
        (hK.bandEndTail_seg_place_iff hs a).2 ⟨hsa, fun e => hv (Or.inr e)⟩
      have hkc : (C.cut P).kind (cutEquiv P (.seg a.place)) = .glued := by
        rw [cut_kind]
        exact hk
      refine ⟨tailPoint ht, ?_, ?_⟩
      · rw [markOwner, markEnd_tailPoint, cutOwner_seg_place]
      · rw [show (hK.endRun hS hcap hs).gluePoint (tailPoint ht) =
          headPoint ((h.head_glue hkc).2 ht) from reversePoint_tailPoint _ _ h.markCount_glue
            (((C.cut P).glue_ne_iff _).2 hkc) ht _, markOwner, markEnd_headPoint, cut_glue,
          cut_flip]
        have e : P.cutFlip (P.cutGlue (.seg a.place)) =
            .seg (P.flipPoint (P.gluePoint a)).place := by
          simp only [cutGlue, if_pos (show C.kind a.place.1 = .glued from hk), cutFlip]
          refine congrArg CutDart.seg (Place.ext_val (by simp [Point.place]) ?_)
          have := a.2.2
          simp only [Point.place, Fin.val_succ, val_flipPoint, fst_gluePoint, P.count_glue,
            P.val_gluePoint hk]
          omega
        rw [e, cutOwner_seg_place, hcur]
    · obtain ⟨v, i⟩ := a
      have a₀ : 0 < P.count v := lt_of_le_of_lt (Nat.zero_le _) i.2
      obtain rfl : i = ⟨0, a₀⟩ := Fin.ext h0
      have hk : C.kind v = .glued := hk
      have hr : ¬ IsEndRim K (C.rot (C.rot v)) := fun hr =>
        (hK.exists_of_isEndRim_glued hS hcap hs hv hk hr a₀).elim ha hg
      have ht := (hK.bandEndTail_rot_iff hS hcap hs hv).2.2 hr
      set u := cutEquiv P (.seg ⟨C.rot (C.rot v), 0⟩) with hu
      have h0' : P.count (C.rot (C.rot v)) + 0 = P.count (C.rot (C.rot v)) := rfl
      have hfu : (C.cut P).flip u = cutEquiv P (.seg ⟨C.flip (C.rot (C.rot v)),
          ⟨P.count (C.rot (C.rot v)), by rw [P.count_flip]; omega⟩⟩) := by
        rw [hu, cut_flip]
        rfl
      have hku : (C.cut P).kind ((C.cut P).flip u) = .glued := by
        rw [hfu, cut_kind]
        show C.kind (C.flip (C.rot (C.rot v))) = _
        rw [kind_flip_rot_rot, hk]
      have hh : bandEndHead (P.endBand s b K) ((C.cut P).flip u) := (h.head_flip u).2 ht
      refine ⟨headPoint hh, ?_, ?_⟩
      · rw [markOwner, markEnd_headPoint, (C.cut P).flip_flip, hu, cutOwner_seg_zero,
          hK.endOwner_eq hS hcap hs hv (.inr (.inr rfl)), firstCurve_of_pos a₀]
      · have a' : 0 < P.count (C.flip (C.glue v)) := by rwa [P.count_flip, P.count_glue]
        rw [show (hK.endRun hS hcap hs).gluePoint (headPoint hh) =
          tailPoint ((h.tail_glue hku).2 hh) from reversePoint_headPoint _ _ h.markCount_glue
            (((C.cut P).glue_ne_iff _).2 hku) hh _, markOwner, markEnd_tailPoint, hfu, cut_glue]
        have e : P.cutGlue (.seg ⟨C.flip (C.rot (C.rot v)),
            ⟨P.count (C.rot (C.rot v)), by rw [P.count_flip]; omega⟩⟩) =
            .seg ⟨C.rot (C.flip (C.glue v)), 0⟩ := by
          simp only [cutGlue, if_pos (show C.kind (C.flip (C.rot (C.rot v))) = .glued by
            rw [kind_flip_rot_rot, hk])]
          exact congrArg CutDart.seg (Place.ext_val (rot_flip_glue_of_glued hk).symm
            (by simp [P.count_flip]))
        rw [e, cutOwner_seg_zero, hK.endOwner_eq hS hcap hs ((isEndVertical_flip_glue hk).2 hv)
          (.inr (.inl rfl)), firstCurve_of_pos a', ← flipPoint_gluePoint_first hk a₀ a', hcur]
  have other : ((¬ s (P.gluePoint a) = b ∧ ¬ P.IsVerticalPoint K (P.gluePoint a)) ∨
      ((P.gluePoint a).2.1 = 0 ∧ IsEndVertical K (P.gluePoint a).1)) →
      ∃ q, P.markOwner K q = some ⟦a⟧ ∧
        P.markOwner K ((hK.endRun hS hcap hs).gluePoint q) = some ⟦P.gluePoint a⟧ := fun hc => by
    obtain ⟨q, h₁, h₂⟩ := main (P.gluePoint a) (by rw [fst_gluePoint, C.kind_glue]; exact hk) hg
      (by rwa [P.gluePoint_gluePoint]) hc
    rw [P.gluePoint_gluePoint] at h₂
    refine ⟨_, h₂, ?_⟩
    have e := (hK.endRun hS hcap hs).gluePoint_gluePoint q
    exact (congrArg (P.markOwner K) e).trans h₁
  by_cases hv : P.IsVerticalPoint K a
  · rcases hv with hv | ⟨hl, hv⟩
    · exact main a hk ha hg (Or.inr hv)
    · refine other (Or.inr ⟨?_, ?_⟩)
      · rw [P.val_gluePoint hk]
        omega
      · rw [fst_gluePoint, ← isEndVertical_flip_glue ((C.kind_glue a.1).trans hk), C.glue_glue]
        exact hv
  · by_cases hsa : s a = b
    · refine other (Or.inl ⟨?_, fun e => hv ((isVerticalPoint_gluePoint a).1 e)⟩)
      rw [hs.glue a hk, hsa]
      simp
    · exact main a hk ha hg (Or.inl ⟨hsa, hv⟩)

/-- Every point of the pushed surface has an old curve that is not beside the lakes. -/
theorem exists_ownerIn (q : Point (hK.endRun hS hcap hs).count) :
    ∃ p, P.markOwner K q = some ⟦p⟧ ∧ ¬ P.IsEndPoint K p := by
  obtain ⟨p, hp, ⟨ht, hm⟩, ho⟩ :=
    hK.exists_isMarkAt hS hcap hs ((hK.isEdgeBand hS hcap hs).isRunMarking.tail_markEnd q)
  refine ⟨p, ho, fun ⟨e, he, a, hA⟩ => ?_⟩
  have hpe : p = ⟨C.rot e, ⟨0, a⟩⟩ := hA.resolve_right fun e' => by
    rw [e', hs.flip, hK.sign_eq e he a] at hp
    cases b <;> cases hp
  have hve : IsEndVertical K (C.rot e) := ⟨e, he, Setoid.refl' _ _⟩
  rcases hm with ⟨hnv, -⟩ | ⟨-, -, d, hd, hd'⟩
  · exact hnv (by rw [hpe]; exact ⟨rfl, hve⟩)
  · rw [hd'] at ht
    have hnew := (hK.bandEndTail_seg_zero_iff hS hcap hs d).1 ht
    rcases hd with rfl | rfl
    · refine hnew.2.2 ?_
      rw [hpe]
      exact ⟨_, hK.flip_rot_rot_mem he, by
        have := circleSetoid_left C.flip C.glue (C.flip (C.rot (C.rot e)))
        rwa [C.flip_flip] at this⟩
    · refine hnew.2.2 ?_
      rw [hpe, C.rot_rot_rot]
      exact ⟨e, he, Setoid.refl' _ _⟩

/-- Points of the pushed surface on curves of one component are joined in it. -/
theorem eqvGen_of_endClass {a c : Point P.count} (hac : P.endClass K a c)
    (ha : ¬ P.IsEndPoint K a) {x y : Point (hK.endRun hS hcap hs).count}
    (hx : P.markOwner K x = some ⟦a⟧) (hy : P.markOwner K y = some ⟦c⟧) :
    Relation.EqvGen (fun p q => q = (hK.endRun hS hcap hs).arc p ∨
      q = (hK.endRun hS hcap hs).flipPoint p ∨ q = (hK.endRun hS hcap hs).gluePoint p) x y := by
  set Q := hK.endRun hS hcap hs
  have hcurve : ∀ {x y : Point Q.count}, P.markOwner K x = P.markOwner K y → Relation.EqvGen
      (fun p q => q = Q.arc p ∨ q = Q.flipPoint p ∨ q = Q.gluePoint p) x y := fun {x y} e =>
    circleSetoid_le (r := Relation.EqvGen.setoid
        fun p q => q = Q.arc p ∨ q = Q.flipPoint p ∨ q = Q.gluePoint p)
      (fun z => Relation.EqvGen.rel _ _ (Or.inl rfl))
      (fun z => Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))
      (hK.sameCurve_of_markOwner_eq hS hcap hs e)
  suffices h : (P.IsEndPoint K a ↔ P.IsEndPoint K c) ∧ (¬ P.IsEndPoint K a →
      ∀ {x y : Point Q.count},
      P.markOwner K x = some ⟦a⟧ → P.markOwner K y = some ⟦c⟧ → Relation.EqvGen
        (fun p q => q = Q.arc p ∨ q = Q.flipPoint p ∨ q = Q.gluePoint p) x y) from h.2 ha hx hy
  clear hx hy ha
  induction hac with
  | rel a c h =>
    obtain ⟨h₁, h₂, h₃⟩ := h
    refine ⟨iff_of_false h₁ h₂, fun _ x y hx hy => ?_⟩
    rcases h₃ with rfl | rfl | rfl
    · refine hcurve (hx.trans (hy.trans (congrArg some (Quotient.sound ?_))).symm)
      exact Setoid.symm' _ (circleSetoid_left _ _ a)
    · refine hcurve (hx.trans (hy.trans (congrArg some (Quotient.sound ?_))).symm)
      exact Setoid.symm' _ (circleSetoid_right _ _ a)
    · by_cases hk : C.kind a.1 = .glued
      · obtain ⟨q, hq, hq'⟩ := hK.exists_markOwner_gluePoint hS hcap hs hk h₁ h₂
        exact .trans _ _ _ (hcurve (hx.trans hq.symm)) (.trans _ _ _ (.rel _ _ (Or.inr (Or.inr
            rfl)))
          (hcurve (hq'.trans hy.symm)))
      · rw [P.gluePoint_eq_self hk] at hy
        exact hcurve (hx.trans hy.symm)
  | refl a => exact ⟨Iff.rfl, fun _ x y hx hy => hcurve (hx.trans hy.symm)⟩
  | symm a c _ ih =>
    exact ⟨ih.1.symm, fun hc x y hx hy => .symm _ _ (ih.2 (fun e => hc (ih.1.1 e)) hy hx)⟩
  | trans a e c _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun ha x y hx hy => ?_⟩
    have he : ¬ P.IsEndPoint K e := fun h => ha (ih.1.2 h)
    obtain ⟨z, hz⟩ := hK.exists_markOwner_eq hS hcap hs he
    exact .trans _ _ _ (ih.2 ha hx hz) (ih'.2 he hz hy)

/-- The part of one component is connected. -/
theorem isConnected_part_endKeep {p : Point P.count} (hp : ¬ P.IsEndPoint K p) :
    (part ((hK.isEndSplit_endClass hp).isPartition_endKeep hK hS hcap hs)).IsConnected := by
  set hQ := hK.isOnSegments_endBand hS hcap hs
  obtain ⟨q₀, hq₀⟩ := hK.exists_markOwner_eq hS hcap hs hp
  refine isConnected_part_of_eqvGen _ (x := liftPoint hQ q₀)
    ⟨p, by rw [Equiv.symm_apply_apply]; exact hq₀, Relation.EqvGen.refl _⟩ fun y hy => ?_
  obtain ⟨y, rfl⟩ := (liftPoint hQ).surjective y
  obtain ⟨c, hc, hpc⟩ := hy
  rw [Equiv.symm_apply_apply] at hc
  have := hK.eqvGen_of_endClass hS hcap hs hpc hp hq₀ hc
  clear hc hq₀
  induction this with
  | rel a c h =>
    refine .rel _ _ ?_
    rcases h with rfl | rfl | rfl
    exacts [Or.inl (lift_arc hQ a).symm, Or.inr (Or.inl (lift_flipPoint hQ a).symm),
      Or.inr (Or.inr (lift_gluePoint hQ a).symm)]
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The side of the pushed surface. -/
theorem isCoorientation_endPush :
    (hK.endPush hS hcap hs).IsCoorientation
      (liftSide (hK.isOnSegments_endBand hS hcap hs) markSide) :=
  IsCoorientation.lift _ (hK.isEdgeBand hS hcap hs).isRunMarking.isCoorientation

open Classical in
/-- **The pushed surface has a class that is not zero when the old one has.** -/
theorem not_isNull_endPush (hn : ¬ C.IsNull (P.signedCount s)) :
    ¬ C.IsNull ((hK.endPush hS hcap hs).signedCount
      (liftSide (hK.isOnSegments_endBand hS hcap hs) markSide)) := by
  let g : Fin C.size → ℤ := fun d => -if IsEndCorner K d then 1 else 0
  intro h
  have hg : C.IsNull fun d => (if IsEndCorner K d then (1 : ℤ) else 0) -
      if IsEndCorner K (C.next d) then 1 else 0 := by
    refine ⟨g, fun d e hde => eq_of_vertexSetoid (fun x => ?_) (fun x hx => ?_) hde, fun d => ?_⟩
    · simp only [g, isEndCorner_rot]
    · simp only [g, hK.isEndCorner_next_glue hS hcap hs hx]
    · simp only [g]
      ring
  have hsum := h.add hg.neg
  rw [show ((hK.endPush hS hcap hs).signedCount
      (liftSide (hK.isOnSegments_endBand hS hcap hs) markSide) + -fun d =>
        (if IsEndCorner K d then (1 : ℤ) else 0) - if IsEndCorner K (C.next d) then 1 else 0) =
      fun d => sideSign (!b) * P.signedCount s d from funext fun d => by
        rw [Pi.add_apply, Pi.neg_apply, hK.signedCount_endPush hS hcap hs d]
        ring] at hsum
  refine hn ?_
  cases b
  · convert hsum using 1
    funext d
    simp [sideSign]
  · convert hsum.neg using 1
    funext d
    simp [sideSign]

/-- **A component of non-zero class is that of one component of the other curves.** -/
theorem exists_component (hn : ¬ C.IsNull (P.signedCount s)) :
    ∃ p, ∃ hp : ¬ P.IsEndPoint K p, ∃ t,
      (part ((hK.isEndSplit_endClass hp).isPartition_endKeep hK hS hcap hs)).IsCoorientation t ∧
        ¬ C.IsNull
          ((part ((hK.isEndSplit_endClass hp).isPartition_endKeep hK hS hcap hs)).signedCount t) :=
              by
  classical
  set hQ := hK.isOnSegments_endBand hS hcap hs
  obtain ⟨k, hk, hconn, hne⟩ :=
    exists_component_not_isNull (hK.not_isNull_endPush hS hcap hs hn)
  obtain ⟨x, hx⟩ : ∃ x, k x := by
    by_contra hno
    refine hne ?_
    convert isNull_zero (C := C) (A := ℤ) using 1
    funext d
    refine (signedCount_part hk _ d).trans ?_
    exact Finset.sum_eq_zero fun i hi => absurd ⟨_, (Finset.mem_filter.1 hi).2⟩ hno
  obtain ⟨p, hp, hA⟩ := hK.exists_ownerIn hS hcap hs ((liftPoint hQ).symm x)
  refine ⟨p, hA, ?_⟩
  set hpart := (hK.isEndSplit_endClass hA).isPartition_endKeep hK hS hcap hs
  have hxk : IsEndSplit.endKeep hK hS hcap hs (P.endClass K p) x :=
    ⟨p, hp, Relation.EqvGen.refl _⟩
  have hreach : ∀ {k' : Point (hK.endPush hS hcap hs).count → Prop}
      (hk' : (hK.endPush hS hcap hs).IsPartition k'), (part hk').IsConnected →
      ∀ a c, k' a → k' c → Relation.EqvGen (fun a c => c = (hK.endPush hS hcap hs).arc a ∨
        c = (hK.endPush hS hcap hs).flipPoint a ∨ c = (hK.endPush hS hcap hs).gluePoint a) a c :=
    fun {k'} hk' hc a c ha hc' => by
      obtain ⟨a, rfl⟩ := exists_oldPoint k' ha
      obtain ⟨c, rfl⟩ := exists_oldPoint k' hc'
      induction hc a c with
      | rel a c h =>
        refine .rel _ _ ?_
        rcases h with rfl | rfl | rfl
        exacts [Or.inl (oldPoint_partArc hk' a), Or.inr (Or.inl (oldPoint_flipPoint hk' a)),
          Or.inr (Or.inr (oldPoint_gluePoint hk' a))]
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ (ih hc' ha)
      | trans a e c _ _ ih ih' =>
        exact .trans _ _ _ (ih ha (keep_oldPoint _ e)) (ih' (keep_oldPoint _ e) hc')
  obtain rfl : k = IsEndSplit.endKeep hK hS hcap hs (P.endClass K p) :=
    funext fun y => propext
      ⟨fun hy => (hpart.iff_of_eqvGen (hreach hk hconn x y hx hy)).1 hxk,
        fun hy => (hk.iff_of_eqvGen (hreach hpart (hK.isConnected_part_endKeep hS hcap hs hA) x y
          hxk hy)).1 hx⟩
  exact ⟨_, (hK.isCoorientation_endPush hS hcap hs).part _, hne⟩

end IsEndLakes

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
