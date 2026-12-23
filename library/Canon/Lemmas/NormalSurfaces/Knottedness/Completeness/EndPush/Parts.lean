/-
The parts of a surface pushed off end lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Competitor
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.RunCurves

/-!
# Parts of the pushed surface

A split keeps the points of the pushed surface on its old curves: a union of components, with the
old points of its inner classes and with one new point for each free edge end at a corner where it
holds the curve.

## Main definitions

* `PatternedComplex.Pattern.endClass`: one component of the other curves.
* `PatternedComplex.Pattern.IsNewIn`, `newCount`: the new points of a split.
* `PatternedComplex.Pattern.endKeep`: the points of a split on the pushed surface.

## Main results

* `IsEndSplit.isPartition_endKeep`, `IsEndSplit.partCount_endKeep`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex}

/-- A union of components holds points that are joined together. -/
theorem IsPartition.iff_of_eqvGen {T : C.Pattern} {keep : Point T.count → Prop}
    (hk : T.IsPartition keep) {a c : Point T.count} (hac : Relation.EqvGen
      (fun a c => c = T.arc a ∨ c = T.flipPoint a ∨ c = T.gluePoint a) a c) : keep a ↔ keep c := by
  induction hac with
  | rel a c hac =>
    rcases hac with rfl | rfl | rfl
    exacts [(hk.arc a).symm, (hk.flip a).symm, (hk.glue a).symm]
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A part whose points are joined in the surface is connected. -/
theorem isConnected_part_of_eqvGen {T : C.Pattern} {keep : Point T.count → Prop}
    (hk : T.IsPartition keep) {x : Point T.count} (hx : keep x)
    (h : ∀ y, keep y → Relation.EqvGen
      (fun a c => c = T.arc a ∨ c = T.flipPoint a ∨ c = T.gluePoint a) x y) :
    (part hk).IsConnected := by
  obtain rfl : keep = fun y => Relation.EqvGen
      (fun a c => c = T.arc a ∨ c = T.flipPoint a ∨ c = T.gluePoint a) x y :=
    funext fun y => propext ⟨h y, fun e => (hk.iff_of_eqvGen e).1 hx⟩
  exact isConnected_component x

variable (P : C.Pattern) (K : Finset (Fin C.size))

/-- One step among the curves that are not beside the lakes. -/
def IsOffEndStep (x y : Point P.count) : Prop :=
  ¬ P.IsEndPoint K x ∧ ¬ P.IsEndPoint K y ∧
    (y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x)

/-- The component of a point among the curves that are not beside the lakes. -/
def endClass (p : Point P.count) : Point P.count → Prop :=
  Relation.EqvGen (P.IsOffEndStep K) p

variable (W : Point P.count → Prop)

/-- The edge end gets a new point on a curve of the set. -/
def IsNewIn (d : Fin C.size) : Prop :=
  IsNewEnd K d ∧ ∃ p, P.endOwner K d = some ⟦p⟧ ∧ W p

open Classical in
/-- The new points of the set on an edge. -/
noncomputable def newCount (d : Fin C.size) : ℕ :=
  (if P.IsNewIn K W d then 1 else 0) + if P.IsNewIn K W (C.flip d) then 1 else 0

/-- The old curve at the dart is in the set. -/
def OwnerIn (u : Fin (C.cut P).size) : Prop :=
  ∃ p, P.cutOwner K u = some ⟦p⟧ ∧ W p

variable {P K W}

namespace IsEndSplit

variable (hW : P.IsEndSplit K W)
include hW

/-- A split holds the points of one curve or none of them. -/
theorem iff_of_curve {p q : Point P.count}
    (h : (⟦p⟧ : Quotient (circleSetoid P.arc P.flipPoint)) = ⟦q⟧) : W p ↔ W q :=
  Iff.of_eq (circleSetoid_le (r := Setoid.ker W) (fun x => (propext (hW.arc x)).symm)
    (fun x => (propext (hW.flip x)).symm) (Quotient.exact h))

/-- The set is told from one point of the curve. -/
theorem ownerIn_iff {u : Fin (C.cut P).size} {q : Point P.count}
    (h : P.cutOwner K u = some ⟦q⟧) : P.OwnerIn K W u ↔ W q :=
  ⟨fun ⟨_, hp, hw⟩ => (hW.iff_of_curve (Option.some_injective _ (hp.symm.trans h))).1 hw,
    fun hw => ⟨q, h, hw⟩⟩

end IsEndSplit

namespace IsEndLakes

variable {s : Point P.count → Bool} {b : Bool} (hK : P.IsEndLakes s b K)
include hK

/-- The curves beside the lakes are whole. -/
theorem isEndPoint_arc_iff (p : Point P.count) :
    P.IsEndPoint K (P.arc p) ↔ P.IsEndPoint K p :=
  ⟨fun h => by simpa [P.arc_arc] using hK.isEndPoint_arc h, hK.isEndPoint_arc⟩

/-- A component of the other curves is a split. -/
theorem isEndSplit_endClass {p : Point P.count} (hp : ¬ P.IsEndPoint K p) :
    P.IsEndSplit K (P.endClass K p) := by
  have hA : ∀ q, P.endClass K p q → ¬ P.IsEndPoint K q := by
    suffices ∀ x y, Relation.EqvGen (P.IsOffEndStep K) x y →
        (P.IsEndPoint K x ↔ P.IsEndPoint K y) from fun q hq h => hp ((this p q hq).2 h)
    intro x y hxy
    induction hxy with
    | rel x y h => exact iff_of_false h.1 h.2.1
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hstep : ∀ x y, P.endClass K p x → ¬ P.IsEndPoint K y →
      (y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) → P.endClass K p y := fun x y hx hy e =>
    .trans _ _ _ hx (.rel _ _ ⟨hA x hx, hy, e⟩)
  refine ⟨fun x => ⟨fun h => ?_, fun h => ?_⟩, fun x => ⟨fun h => ?_, fun h => ?_⟩,
    fun q hq h => hA q h hq, fun x hx hg => by_contra fun h =>
        hg (hstep x _ hx h (.inr (.inr rfl)))⟩
  · have := hA _ h
    rw [hK.isEndPoint_arc_iff] at this
    exact hstep _ _ h this (.inl (P.arc_arc x).symm)
  · exact hstep _ _ h (fun e => hA _ h ((hK.isEndPoint_arc_iff x).1 e)) (.inl rfl)
  · exact hstep _ _ h (fun e => hA _ h (isEndPoint_flipPoint e))
      (.inr (.inl (P.flipPoint_flipPoint x).symm))
  · refine hstep _ _ h (fun e => hA _ h ?_) (.inr (.inl rfl))
    simpa [P.flipPoint_flipPoint] using isEndPoint_flipPoint (K := K) e

variable (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps) (hs : P.IsCoorientation s)
include hS hcap hs

/-- A new edge end is beside the edge leaving the lakes. -/
theorem exists_of_isNewEnd {d : Fin C.size} (h : IsNewEnd K d) :
    ∃ v, IsEndVertical K v ∧ ((d = C.rot v ∧ C.kind (C.flip d) = .lake) ∨
      (d = C.rot (C.rot v) ∧ C.kind d = .lake)) := by
  obtain ⟨hc, hnv, -⟩ := h
  rcases hc with h | h | h
  · exact absurd h hnv
  · refine ⟨_, h, Or.inr ⟨(C.rot_rot_rot d).symm, ?_⟩⟩
    simpa [C.rot_rot_rot] using (hK.of_isEndVertical hS hcap hs h).1.2.2
  · refine ⟨_, h, Or.inl ⟨(C.rot_rot_rot d).symm, ?_⟩⟩
    have := (hK.of_isEndVertical hS hcap hs h).1.2.2
    rwa [kind_rot, C.rot_rot_rot] at this

omit hS hcap in
/-- The old point before a mark is off the edges leaving the lakes. -/
theorem not_isVerticalPoint_of_place (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
    {p : Point P.count}
    (h : bandEndTail (P.endBand s b K) (cutEquiv P (.seg p.place))) : ¬ P.IsVerticalPoint K p := by
  obtain ⟨hp, hlast⟩ := (hK.bandEndTail_seg_place_iff hs p).1 h
  rintro (⟨h0, hv⟩ | hv)
  · exact hp (hK.sign_first hS hcap hs h0 hv)
  · exact hlast hv

end IsEndLakes

namespace IsEndSplit

variable {s : Point P.count → Bool} {b : Bool} (hW : P.IsEndSplit K W)
  (hK : P.IsEndLakes s b K) (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
  (hs : P.IsCoorientation s)
include hW hK hS hcap hs

/-- The marks on the two sides of a glued region are in the split together. -/
theorem ownerIn_flip_glue {t : Fin (C.cut P).size} (ht : bandEndTail (P.endBand s b K) t)
    (hk : (C.cut P).kind t = .glued) :
    P.OwnerIn K W ((C.cut P).flip ((C.cut P).glue t)) ↔ P.OwnerIn K W t := by
  obtain ⟨c, rfl⟩ := (cutEquiv P).surjective t
  rw [cut_kind] at hk
  rcases c with x | q | q
  · have hk' : C.kind x.1 = .glued := hk
    have hfg : P.cutFlip (P.cutGlue (.seg x)) =
        .seg ⟨C.flip (C.glue x.1), ⟨x.2.1, by
          rw [P.count_flip, P.count_glue]; exact x.2.2⟩⟩ := by
      simp only [cutGlue, if_pos hk', cutFlip]
      refine congrArg CutDart.seg (Place.ext_val rfl ?_)
      have := x.2.2
      simp only [P.count_glue]
      omega
    rw [cut_glue, cut_flip, hfg]
    rcases eq_zero_or_exists_place x with hx | ⟨p, rfl⟩
    · obtain ⟨d, i⟩ := x
      obtain rfl : i = 0 := Fin.ext hx
      show P.OwnerIn K W (cutEquiv P (.seg ⟨C.flip (C.glue d), 0⟩)) ↔ _
      have hnew := (hK.bandEndTail_seg_zero_iff hS hcap hs d).1 ht
      obtain ⟨v, hv, ⟨rfl, -⟩ | ⟨rfl, hl⟩⟩ := hK.exists_of_isNewEnd hS hcap hs hnew
      swap
      · rw [show C.kind (C.rot (C.rot v)) = RegionKind.lake from hl] at hk'
        cases hk'
      have hkv : C.kind (C.flip v) = .glued := by rwa [← kind_rot]
      set y := C.glue (C.flip v) with hy
      have hky : C.kind y = .glued := (C.kind_glue _).trans hkv
      have hvy : IsEndVertical K y :=
        (isEndVertical_flip_glue hky).1 (by rwa [hy, C.glue_glue, C.flip_flip])
      have hyy : C.rot (C.rot y) = C.flip (C.glue (C.rot v)) := by
        have h := C.next_glue_next (C.flip v) hkv
        simp only [C.flip_flip] at h
        rw [hy, ← h, C.rot_rot_rot]
      obtain ⟨-, -, a, -⟩ := hK.of_isEndVertical hS hcap hs hv
      have a' : 0 < P.count y := by rwa [hy, P.count_glue, P.count_flip]
      rw [hW.ownerIn_iff (q := ⟨y, ⟨0, a'⟩⟩) (by
          rw [cutOwner_seg_zero, ← hyy, hK.endOwner_eq hS hcap hs hvy (.inr (.inr rfl)),
            firstCurve_of_pos a']),
        hW.ownerIn_iff (q := ⟨v, ⟨0, a⟩⟩) (by
          rw [cutOwner_seg_zero, hK.endOwner_eq hS hcap hs hv (.inr (.inl rfl)),
            firstCurve_of_pos a])]
      have e : P.gluePoint ⟨y, ⟨0, a'⟩⟩ = P.flipPoint ⟨v, ⟨0, a⟩⟩ := by
        rw [← gluePoint_flipPoint_first hkv a a', P.gluePoint_gluePoint]
      by_contra hne
      refine hnew.2.2 ?_
      have := hW.isEndRim_of_not_iff hK hS hcap hs hvy hky a' (by
        rwa [e, hW.flip])
      rwa [hyy, isEndRim_flip, isEndRim_glue] at this
    · have e : (⟨C.flip (C.glue p.place.1), ⟨p.place.2.1, by
          rw [P.count_flip, P.count_glue]; exact p.place.2.2⟩⟩ : Place P.count) =
          (P.flipPoint (P.gluePoint p)).place := by
        refine Place.ext_val (by simp [Point.place]) ?_
        have := p.2.2
        simp only [Point.place, Fin.val_succ, val_flipPoint, fst_gluePoint, P.count_glue,
          P.val_gluePoint (show C.kind p.1 = .glued from hk')]
        omega
      rw [e, hW.ownerIn_iff (cutOwner_seg_place _ _ _), hW.ownerIn_iff (cutOwner_seg_place _ _ _),
        hW.flip]
      exact (hW.iff_of_not_isVerticalPoint (hK.not_isVerticalPoint_of_place hs hS hcap ht)
        (circleSetoid_right _ _ p)).symm
  · exact absurd ht (hK.not_bandEndTail_of_not_seg hS hcap hs q).1
  · exact absurd ht (hK.not_bandEndTail_of_not_seg hS hcap hs q).2

omit hW in
/-- A point of the pushed surface lies on an old curve of the set. -/
def endKeep (W : Point P.count → Prop)
    (x : Point (hK.endPush hS hcap hs).count) : Prop :=
  P.OwnerIn K W (markEnd ((liftPoint (hK.isOnSegments_endBand hS hcap hs)).symm x))

/-- **The points of a split are a union of components.** -/
theorem isPartition_endKeep :
    (hK.endPush hS hcap hs).IsPartition (endKeep hK hS hcap hs W) := by
  set h := (hK.isEdgeBand hS hcap hs).isRunMarking
  set hQ := hK.isOnSegments_endBand hS hcap hs
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
    obtain ⟨q, rfl⟩ := (liftPoint hQ).surjective x
  · show P.OwnerIn K W _ ↔ P.OwnerIn K W _
    rw [show (hK.endPush hS hcap hs).arc (liftPoint hQ q) = liftPoint hQ _ from lift_arc hQ q,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Iff.of_eq (congrArg (fun o => ∃ p, o = some ⟦p⟧ ∧ W p)
      (hK.markOwner_arc hS hcap hs q))
  · show P.OwnerIn K W _ ↔ P.OwnerIn K W _
    rw [show (hK.endPush hS hcap hs).flipPoint (liftPoint hQ q) = liftPoint hQ _ from
      lift_flipPoint hQ q, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Iff.of_eq (congrArg (P.OwnerIn K W) (h.markEnd_flipPoint q))
  · show P.OwnerIn K W _ ↔ P.OwnerIn K W _
    rw [show (hK.endPush hS hcap hs).gluePoint (liftPoint hQ q) = liftPoint hQ _ from
      lift_gluePoint hQ q, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    by_cases hk : (C.cut P).kind q.1 = .glued
    · have hne := ((C.cut P).glue_ne_iff q.1).2 hk
      rcases eq_tailPoint_or_headPoint q with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · rw [show (runPattern h).gluePoint (tailPoint hd) =
            headPoint ((h.head_glue hk).2 hd) from
          reversePoint_tailPoint _ _ h.markCount_glue hne hd _, markEnd_headPoint,
          markEnd_tailPoint]
        exact hW.ownerIn_flip_glue hK hS hcap hs hd hk
      · rw [show (runPattern h).gluePoint (headPoint hd) =
            tailPoint ((h.tail_glue hk).2 hd) from
          reversePoint_headPoint _ _ h.markCount_glue hne hd _, markEnd_headPoint,
          markEnd_tailPoint]
        have := hW.ownerIn_flip_glue hK hS hcap hs ((h.tail_glue hk).2 hd)
          (((C.cut P).kind_glue d).trans hk)
        rw [(C.cut P).glue_glue] at this
        exact this.symm
    · rw [(runPattern h).gluePoint_eq_self hk]

open Classical in
/-- The marks of a split near tails on an edge: the new point and the old points of its inner
classes that cross away from the chosen side. -/
theorem sum_ownerIn_tail (d : Fin C.size) :
    (∑ i, if bandEndTail (P.endBand s b K) (cutEquiv P (.seg ⟨d, i⟩)) ∧
        P.OwnerIn K W (cutEquiv P (.seg ⟨d, i⟩)) then 1 else 0) =
      (if P.IsNewIn K W d then 1 else 0) +
        ∑ i : Fin (P.count d), if ¬ s ⟨d, i⟩ = b ∧ P.IsInner W ⟨d, i⟩ then 1 else 0 := by
  rw [Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) (if_congr ?_ rfl rfl) (Finset.sum_congr rfl fun i _ => ?_)
  · rw [hK.bandEndTail_seg_zero_iff hS hcap hs, OwnerIn, cutOwner_seg_zero]
    exact Iff.rfl
  · rw [show (⟨d, i.succ⟩ : Place P.count) = Point.place ⟨d, i⟩ from rfl]
    refine if_congr ⟨fun ⟨ht, ho⟩ => ?_, fun ⟨hp, hi⟩ => ?_⟩ rfl rfl
    · refine ⟨((hK.bandEndTail_seg_place_iff hs _).1 ht).1, fun q hq => ?_⟩
      exact (hW.iff_of_not_isVerticalPoint (hK.not_isVerticalPoint_of_place hs hS hcap ht) hq).1
        ((hW.ownerIn_iff (cutOwner_seg_place _ _ _)).1 ho)
    · refine ⟨(hK.bandEndTail_seg_place_iff hs _).2 ⟨hp, fun hv => ?_⟩,
        (hW.ownerIn_iff (cutOwner_seg_place _ _ _)).2 (hi _ (Setoid.refl' _ _))⟩
      obtain ⟨r, hr, hA⟩ := hK.exists_isEndPoint (p := ⟨d, i⟩) (Or.inr hv)
      exact hW.not_isEndPoint r hA (hi r hr)

open Classical in
/-- **The points of a split**: the old ones of its inner classes and the new ones. -/
theorem partCount_endKeep (d : Fin C.size) :
    partCount (endKeep hK hS hcap hs W) d = partCount (P.IsInner W) d + P.newCount K W d := by
  set h := (hK.isEdgeBand hS hcap hs).isRunMarking
  set hQ := hK.isOnSegments_endBand hS hcap hs
  set M := P.endBand s b K
  let f : Fin (C.cut P).size → ℕ := fun u => if P.OwnerIn K W u then 1 else 0
  have hseg : ∀ u, (∑ j : Fin (markCount (bandEndTail M) (bandEndHead M) u),
      f (markEnd (⟨u, j⟩ : Point (markCount (bandEndTail M) (bandEndHead M))))) =
      (if bandEndTail M u then f u else 0) +
        if bandEndHead M u then f ((C.cut P).flip u) else 0 := by
    intro u
    by_cases ht : bandEndTail M u <;> by_cases hh : bandEndHead M u
    · have hc : markCount (bandEndTail M) (bandEndHead M) u = 2 := by simp [markCount, ht, hh]
      rw [← (finCongr hc.symm).sum_comp, Fin.sum_univ_two]
      simp [markEnd, ht, hh]
    · have hc : markCount (bandEndTail M) (bandEndHead M) u = 1 := by simp [markCount, ht, hh]
      rw [← (finCongr hc.symm).sum_comp, Fin.sum_univ_one]
      simp [markEnd, ht, hh]
    · have hc : markCount (bandEndTail M) (bandEndHead M) u = 1 := by simp [markCount, ht, hh]
      rw [← (finCongr hc.symm).sum_comp, Fin.sum_univ_one]
      simp [markEnd, ht, hh]
    · have hc : markCount (bandEndTail M) (bandEndHead M) u = 0 := markCount_eq_zero ht hh
      have : IsEmpty (Fin (markCount (bandEndTail M) (bandEndHead M) u)) := by
        rw [hc]; infer_instance
      simp [ht, hh]
  have h₁ := hW.sum_ownerIn_tail hK hS hcap hs d
  have h₂ := hW.sum_ownerIn_tail hK hS hcap hs (C.flip d)
  have hflip : ∀ i, P.IsInner W (P.flipPoint i) ↔ P.IsInner W i := fun i =>
    (isInner_congr (circleSetoid_left P.flipPoint P.gluePoint i)).symm
  have hsplit : (∑ i : Fin (P.count d), if ¬ s ⟨d, i⟩ = b ∧ P.IsInner W ⟨d, i⟩ then 1 else 0) +
      (∑ i : Fin (P.count (C.flip d)),
        if ¬ s ⟨C.flip d, i⟩ = b ∧ P.IsInner W ⟨C.flip d, i⟩ then 1 else 0) =
      partCount (P.IsInner W) d := by
    refine (congrArg₂ (· + ·) rfl (sum_reversePoint C.flip C.flip_flip P.count_flip
      (fun p => if ¬ s p = b ∧ P.IsInner W p then 1 else 0) (C.flip_ne d))).trans ?_
    rw [← Finset.sum_add_distrib, partCount, keptNumbers, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ + (if ¬ s (P.flipPoint ⟨d, i⟩) = b ∧ P.IsInner W (P.flipPoint ⟨d, i⟩)
      then 1 else 0) = _
    rw [hs.flip, hflip]
    by_cases hi : P.IsInner W ⟨d, i⟩ <;> simp [hi]
    cases s ⟨d, i⟩ <;> cases b <;> simp
  calc partCount (endKeep hK hS hcap hs W) d
      = ∑ j : Fin (liftCount (runPattern h) d), f (markEnd ((liftPoint hQ).symm ⟨d, j⟩)) := by
        rw [partCount, keptNumbers, Finset.card_filter]
        rfl
    _ = ∑ i, ∑ j : Fin (markCount (bandEndTail M) (bandEndHead M) (cutEquiv P (.seg ⟨d, i⟩))),
          f (markEnd (⟨cutEquiv P (.seg ⟨d, i⟩), j⟩ :
            Point (markCount (bandEndTail M) (bandEndHead M)))) := by
        refine (Equiv.sum_comp finSigmaFinEquiv fun j : Fin (liftCount (runPattern h) d) =>
          f (markEnd ((liftPoint hQ).symm ⟨d, j⟩))).symm.trans ?_
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          congrArg (fun p => f (markEnd p)) ((Equiv.symm_apply_eq _).2 ?_)
        exact (liftPoint_segPoint hQ ⟨⟨d, i⟩, j⟩).symm
    _ = (∑ i, if bandEndTail M (cutEquiv P (.seg ⟨d, i⟩)) ∧
            P.OwnerIn K W (cutEquiv P (.seg ⟨d, i⟩)) then 1 else 0) +
          ∑ i, if bandEndTail M (cutEquiv P (.seg ⟨C.flip d, i⟩)) ∧
            P.OwnerIn K W (cutEquiv P (.seg ⟨C.flip d, i⟩)) then 1 else 0 := by
        rw [Finset.sum_congr rfl fun i _ => hseg _, Finset.sum_add_distrib]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => (ite_and _ _ _ _).symm)
          ((IsEndLakes.sum_flip_seg (fun u => if bandEndTail M u then f u else 0) d).trans
            (Finset.sum_congr rfl fun i _ => (ite_and _ _ _ _).symm))
    _ = _ := by
        refine (congrArg₂ (· + ·) h₁ h₂).trans ?_
        rw [newCount]
        omega

end IsEndSplit

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
