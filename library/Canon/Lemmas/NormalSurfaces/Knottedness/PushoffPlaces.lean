/-
The places at the corners of regions pushed off.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffKey
import Canon.Lemmas.NormalSurfaces.Knottedness.SubPattern
import Mathlib.Data.Sym.Sym2

/-!
# Places beside pushed regions

Let `L` be pushable, no corner lying in three of its regions.  Every corner of `L` faces a run of
the surface parallel to `L` or a band region, one off `L` with all its edges on `L`.  So a corner
has a place: a polygon of the surface or a band region, and every place lies beside one piece of
`L`, that is one class of regions joined by edges inside.

## Main definitions

* `PatternedComplex.IsBandRegion`: the regions off `L` without a run.
* `PatternedComplex.pieceSetoid`: the pieces of `L`.
* `PatternedComplex.IsPushable.cornerPlace`: the place at a corner of `L`.
* `PatternedComplex.IsPushable.placePiece`: the piece beside a place.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {L : Finset (Fin C.size)}

open Classical in
/-- The first dart at or before a dart along its rim whose edge is off `L`; in a band region a
dart fixed for the region. -/
noncomputable def runStart (L : Finset (Fin C.size)) (n : Fin C.size) : Fin C.size :=
  if hex : ∃ j, C.flip ((C.next⁻¹ ^ j) n) ∉ L then (C.next⁻¹ ^ Nat.find hex) n
  else (Quotient.mk (Perm.SameCycle.setoid C.next) n).out

/-- The start is told by being off the band with the band in between. -/
theorem runStart_eq {n : Fin C.size} {j : ℕ} (hj : C.flip ((C.next⁻¹ ^ j) n) ∉ L)
    (hlt : ∀ i < j, C.flip ((C.next⁻¹ ^ i) n) ∈ L) :
    runStart L n = (C.next⁻¹ ^ j) n := by
  classical
  rw [runStart, dif_pos ⟨j, hj⟩, (Nat.find_eq_iff _).2 ⟨hj, fun i hi => not_not.2 (hlt i hi)⟩]

/-- A dart off the band starts its run. -/
theorem runStart_eq_self {n : Fin C.size} (hn : C.flip n ∉ L) : runStart L n = n :=
  (runStart_eq (j := 0) hn fun i hi => absurd hi (Nat.not_lt_zero i)).trans rfl

/-- Two darts follow each other back along the rim. -/
theorem next_inv_pow_succ_next (n : Fin C.size) (j : ℕ) :
    (C.next⁻¹ ^ (j + 1)) (C.next n) = (C.next⁻¹ ^ j) n := by
  rw [pow_succ, Perm.mul_apply]
  exact congrArg _ (C.next.symm_apply_apply n)

/-- A region off `L` whose edges all lie on `L`: the pushed surface has no run in it. -/
def IsBandRegion (L : Finset (Fin C.size)) (d : Fin C.size) : Prop :=
  d ∉ L ∧ ∀ e, C.SameRegion d e → C.flip e ∈ L

/-- The band regions. -/
def bandSetoid (L : Finset (Fin C.size)) : Setoid {n // IsBandRegion L n} :=
  (Perm.SameCycle.setoid C.next).comap Subtype.val

/-- The band regions, glued partners taken as one. -/
def bandPairSetoid (L : Finset (Fin C.size)) : Setoid {n // IsBandRegion L n} :=
  Relation.EqvGen.setoid fun x y => C.SameRegion x.1 y.1 ∨ y.1 = C.glue x.1

/-- The next dart along a rim is in the same region. -/
theorem sameRegion_next (n : Fin C.size) : C.SameRegion n (C.next n) :=
  ⟨1, zpow_one C.next ▸ rfl⟩

/-- A dart in a region with an edge off `L` is in no band region. -/
theorem not_isBandRegion {n e : Fin C.size} (he : C.SameRegion n e) (hoff : C.flip e ∉ L) :
    ¬ IsBandRegion L n :=
  fun hb => hoff (hb.2 e he)

/-- A band dart has its edge on `L`. -/
theorem IsBandRegion.flip_mem {n : Fin C.size} (hb : IsBandRegion L n) : C.flip n ∈ L :=
  hb.2 n (Perm.SameCycle.refl _ _)

/-- The pieces of `L`: regions joined by the edges inside. -/
def pieceSetoid (L : Finset (Fin C.size)) : Setoid {d // d ∈ L} :=
  Relation.EqvGen.setoid fun x y => y.1 = C.next x.1 ∨ y.1 = C.flip x.1

namespace IsPushable

variable {h : C.IsPushable L}

/-- The predecessor along a rim is off `L` with its dart. -/
theorem next_inv_notMem (h : C.IsPushable L) {d : Fin C.size} (hd : d ∉ L) : C.next⁻¹ d ∉ L := by
  simpa using h.pow_next_inv_notMem hd 1

/-- Band regions are whole. -/
theorem isBandRegion_of_sameRegion (h : C.IsPushable L) {d e : Fin C.size}
    (he : C.SameRegion d e) (hd : IsBandRegion L d) : IsBandRegion L e :=
  ⟨fun hm => hd.1 ((h.mem_iff_of_sameRegion he).1 hm), fun x hx => hd.2 x (he.trans hx)⟩

/-- A glued partner of a band region is one. -/
theorem isBandRegion_glue (h : C.IsPushable L) {n : Fin C.size} (hn : IsBandRegion L n) :
    IsBandRegion L (C.glue n) := by
  by_cases hg : C.kind n = .glued
  swap
  · rwa [C.glue_eq_self hg]
  refine ⟨fun hm => h.not_glued _ hm (by rw [C.kind_glue, hg]), fun e he => ?_⟩
  obtain ⟨j, rfl⟩ := he.inv.exists_nat_pow_eq
  suffices H : ∃ e', C.SameRegion n e' ∧ C.kind e' = .glued ∧
      (C.next⁻¹ ^ j) (C.glue n) = C.glue e' by
    obtain ⟨e', he', -, hj⟩ := H
    exact hj ▸ (h.flip_glue_mem _).2 (hn.2 _ he')
  clear he
  induction j with
  | zero => exact ⟨n, Perm.SameCycle.refl _ _, hg, rfl⟩
  | succ j ih =>
    obtain ⟨e', he', hg', hj⟩ := ih
    exact ⟨C.next e', he'.trans (sameRegion_next e'), by rw [next_apply, C.kind_next, hg'],
      by rw [pow_succ', Perm.mul_apply, hj, next_inv_glue hg']⟩


/-- A run off `L` has a start. -/
theorem exists_off {n : Fin C.size} (hn : n ∉ L) (hr : ¬ IsBandRegion L n) :
    ∃ j, C.flip ((C.next⁻¹ ^ j) n) ∉ L := by
  obtain ⟨e, he, hoff⟩ : ∃ e, C.SameRegion n e ∧ C.flip e ∉ L := by
    by_contra H
    exact hr ⟨hn, fun e he => by_contra fun hoff => H ⟨e, he, hoff⟩⟩
  obtain ⟨j, rfl⟩ := he.inv.exists_nat_pow_eq
  exact ⟨j, hoff⟩

/-- Along the band the start stays. -/
theorem runStart_next {n : Fin C.size} (hn' : C.flip (C.next n) ∈ L) :
    runStart L (C.next n) = runStart L n := by
  classical
  have hnn : C.next⁻¹ (C.next n) = n := C.next.symm_apply_apply n
  by_cases hex : ∃ j, C.flip ((C.next⁻¹ ^ j) n) ∉ L
  · rw [runStart_eq (n := C.next n) (j := Nat.find hex + 1)
      (by rw [next_inv_pow_succ_next]; exact Nat.find_spec hex) fun i hi => ?_,
      next_inv_pow_succ_next, runStart, dif_pos hex]
    rcases i with _ | i
    · simpa using hn'
    · rw [next_inv_pow_succ_next]
      exact not_not.1 (Nat.find_min hex (by omega))
  · have hex' : ¬ ∃ j, C.flip ((C.next⁻¹ ^ j) (C.next n)) ∉ L := by
      rintro ⟨_ | j, hj⟩
      · exact hj (by simpa using hn')
      · exact hex ⟨j, by rwa [next_inv_pow_succ_next] at hj⟩
    rw [runStart, runStart, dif_neg hex, dif_neg hex']
    exact congrArg Quotient.out (Quotient.sound (sameRegion_next n).symm)

/-- The start of a run is a mark near a head. -/
theorem isHeadMark_runStart (h : C.IsPushable L) {n : Fin C.size} (hn : n ∉ L)
    (hr : ¬ IsBandRegion L n) (hfn : C.flip n ∈ L) : IsHeadMark L (runStart L n) := by
  classical
  obtain hex := exists_off hn hr
  rw [runStart, dif_pos hex]
  refine ⟨h.pow_next_inv_notMem hn _, Nat.find_spec hex, ?_⟩
  rcases hj : Nat.find hex with _ | j
  · exact absurd hfn (by simpa [hj] using Nat.find_spec hex)
  · rw [pow_succ', Perm.mul_apply,
      show ∀ z, C.next (C.next⁻¹ z) = z from C.next.apply_symm_apply]
    exact not_not.1 (Nat.find_min hex (by omega))

/-- What stays along the band is the same all along a run. -/
theorem apply_eq_apply_next_runStart (h : C.IsPushable L) {β : Sort*} {F : Fin C.size → β}
    (hF : ∀ x ∉ L, C.flip x ∈ L → C.flip (C.next x) ∈ L → F (C.next x) = F x)
    {n : Fin C.size} (hn : n ∉ L) (hr : ¬ IsBandRegion L n) (hfn : C.flip n ∈ L) :
    F n = F (C.next (runStart L n)) := by
  classical
  obtain hex := exists_off hn hr
  rw [runStart, dif_pos hex]
  have hnn : ∀ z, C.next (C.next⁻¹ z) = z := C.next.apply_symm_apply
  suffices H : ∀ i < Nat.find hex, F ((C.next⁻¹ ^ i) n) = F n by
    rcases hj : Nat.find hex with _ | j
    · exact absurd hfn (by simpa [hj] using Nat.find_spec hex)
    · rw [pow_succ', Perm.mul_apply, hnn, H j (by omega)]
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have := hF ((C.next⁻¹ ^ (i + 1)) n) (h.pow_next_inv_notMem hn _)
      (not_not.1 (Nat.find_min hex hi))
    rw [pow_succ', Perm.mul_apply, hnn] at this
    rw [pow_succ', Perm.mul_apply]
    exact (this (not_not.1 (Nat.find_min hex (by omega)))).symm.trans (ih (by omega))

/-- A run that ends at a tail starts at the other end of the arc there. -/
theorem runStart_next_inv {t : Fin C.size} (ht : IsTailMark L t) :
    runStart L (C.next⁻¹ t) =
      (firstReturn C.next⁻¹ (fun e => C.flip e ∉ L) ⟨t, ht.2.1⟩).1 := by
  set k := returnTime C.next⁻¹ (fun e => C.flip e ∉ L) ⟨t, ht.2.1⟩ with hk
  have hs : ∀ i, (C.next⁻¹ ^ i) (C.next⁻¹ t) = (C.next⁻¹ ^ (i + 1)) t := fun i => by
    rw [pow_succ, Perm.mul_apply]
  rw [runStart_eq (n := C.next⁻¹ t) (j := k) ?_ fun i hi => ?_, hs]
  · rfl
  · rw [hs]
    exact (firstReturn C.next⁻¹ (fun e => C.flip e ∉ L) ⟨t, ht.2.1⟩).2
  · rw [hs]
    exact not_not.1 (not_mem_of_le_returnTime i.succ_pos hi)

open Classical in
/-- The dart of `L` beside a point of the pushed surface. -/
noncomputable def nearDart (h : C.IsPushable L) (p : Point (pushoff h).count) : Fin C.size :=
  if ∃ hd : IsHeadMark L p.1, p = headPoint hd then C.flip (C.next p.1)
  else C.flip (C.next⁻¹ p.1)

/-- The near dart of a head point. -/
theorem nearDart_headPoint {d : Fin C.size} (hd : IsHeadMark L d) :
    h.nearDart (headPoint hd) = C.flip (C.next d) :=
  if_pos ⟨hd, rfl⟩

/-- The near dart of a tail point. -/
theorem nearDart_tailPoint {d : Fin C.size} (hd : IsTailMark L d) :
    h.nearDart (tailPoint hd) = C.flip (C.next⁻¹ d) :=
  if_neg fun ⟨_, he⟩ => tailPoint_ne_headPoint hd _ he

/-- The dart beside a point is in `L`. -/
theorem nearDart_mem (h : C.IsPushable L) (p : Point (pushoff h).count) : h.nearDart p ∈ L := by
  rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · exact (nearDart_tailPoint hd).symm ▸ hd.2.2
  · exact (nearDart_headPoint hd).symm ▸ hd.2.2

/-- The piece beside a point. -/
noncomputable def pointPiece (h : C.IsPushable L) (p : Point (pushoff h).count) :
    Quotient (pieceSetoid L) :=
  ⟦⟨h.nearDart p, h.nearDart_mem p⟩⟧

/-- The arc from a tail ends at the start of its run. -/
theorem arc_tailPoint (h : C.IsPushable L) {t : Fin C.size} (ht : IsTailMark L t) :
    ∃ he : IsHeadMark L (runStart L (C.next⁻¹ t)),
      (pushoff h).arc (tailPoint ht) = headPoint he := by
  have e := runStart_next_inv ht
  refine ⟨by rw [e]; exact h.isHeadMark_firstReturn ht,
    (h.isRunMarking.markArc_tailPoint ht).trans ?_⟩
  exact headPoint_congr e.symm _ _

/-- Crossing the edge at a point near a head gives one near a tail. -/
theorem flipPoint_headPoint (h : C.IsPushable L) {d : Fin C.size} (hd : IsHeadMark L d) :
    (pushoff h).flipPoint (headPoint hd) = tailPoint ((h.isTailMark_flip d).2 hd) :=
  reversePoint_headPoint _ _ _ (C.flip_ne d) hd _

/-- Consecutive darts of `L` are of one piece. -/
theorem piece_next (h : C.IsPushable L) {d : Fin C.size} (hd : d ∈ L) :
    (⟦⟨C.next d, (h.next_mem d).2 hd⟩⟧ : Quotient (pieceSetoid L)) = ⟦⟨d, hd⟩⟧ :=
  Quotient.sound (.symm _ _ (.rel _ _ (.inl rfl)))

/-- The two darts of an edge inside are of one piece. -/
theorem piece_flip {d : Fin C.size} (hd : d ∈ L) (hd' : C.flip d ∈ L) :
    (⟦⟨C.flip d, hd'⟩⟧ : Quotient (pieceSetoid L)) = ⟦⟨d, hd⟩⟧ :=
  Quotient.sound (.symm _ _ (.rel _ _ (.inr rfl)))

/-- Equal darts are of one piece. -/
theorem piece_congr {d e : Fin C.size} (hde : d = e) (hd : d ∈ L) (he : e ∈ L) :
    (⟦⟨d, hd⟩⟧ : Quotient (pieceSetoid L)) = ⟦⟨e, he⟩⟧ := by
  subst hde
  rfl

/-- Consecutive band darts are beside one piece. -/
theorem piece_band (h : C.IsPushable L) {x : Fin C.size} (hfx : C.flip x ∈ L)
    (hfn : C.flip (C.next x) ∈ L) :
    (⟦⟨C.flip (C.next x), hfn⟩⟧ : Quotient (pieceSetoid L)) = ⟦⟨C.flip x, hfx⟩⟧ := by
  have hid : C.flip (C.next⁻¹ (C.flip x)) = C.next (C.flip (C.next x)) := flip_next_inv_flip x
  have hu : C.next⁻¹ (C.flip x) ∈ L := (h.next_mem _).1 (by simpa using hfx)
  have hu' : C.flip (C.next⁻¹ (C.flip x)) ∈ L := hid ▸ (h.next_mem _).2 hfn
  rw [← h.piece_next hfn, piece_congr hid.symm _ hu', piece_flip hu hu', ← h.piece_next hu]
  exact piece_congr (C.next.apply_symm_apply _) _ _

/-- The piece at the start of a run is that beside any of its darts. -/
theorem pointPiece_runStart (h : C.IsPushable L) {n : Fin C.size} (hn : n ∉ L)
    (hr : ¬ IsBandRegion L n) (hfn : C.flip n ∈ L) :
    h.pointPiece (headPoint (h.isHeadMark_runStart hn hr hfn)) = ⟦⟨C.flip n, hfn⟩⟧ := by
  classical
  let F : Fin C.size → Option (Quotient (pieceSetoid L)) := fun x =>
    if hx : C.flip x ∈ L then some ⟦⟨C.flip x, hx⟩⟧ else none
  have hrun := h.apply_eq_apply_next_runStart (F := F)
    (fun x _ hfx hfx' => by
      simp only [F, dif_pos hfx, dif_pos hfx']
      exact congrArg some (h.piece_band hfx hfx')) hn hr hfn
  simp only [F, dif_pos hfn, dif_pos (h.isHeadMark_runStart hn hr hfn).2.2] at hrun
  exact (piece_congr (nearDart_headPoint _) _ _).trans (Option.some.inj hrun).symm

/-- **A polygon lies beside one piece.** -/
theorem pointPiece_eq_of_circle (h : C.IsPushable L) {p q : Point (pushoff h).count}
    (hpq : circleSetoid (pushoff h).arc (pushoff h).flipPoint p q) :
    h.pointPiece p = h.pointPiece q := by
  refine circleSetoid_le (r := Setoid.ker h.pointPiece) (fun x => ?_) (fun x => ?_) hpq
  · have key : ∀ {t} (ht : IsTailMark L t),
        h.pointPiece (tailPoint ht) = h.pointPiece ((pushoff h).arc (tailPoint ht)) := by
      intro t ht
      obtain ⟨he, e⟩ := h.arc_tailPoint ht
      refine Eq.trans ?_ (congrArg h.pointPiece e).symm
      refine ((piece_congr (nearDart_tailPoint ht) _ ht.2.2).trans ?_)
      exact (h.pointPiece_runStart (h.next_inv_notMem ht.1)
        (not_isBandRegion (by
          simpa only [show C.next (C.next⁻¹ t) = t from C.next.apply_symm_apply t]
            using sameRegion_next (C.next⁻¹ t)) ht.2.1) ht.2.2).symm
    rcases eq_tailPoint_or_headPoint x with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · exact key hd
    · have e : (pushoff h).arc (headPoint hd) = tailPoint (h.isTailMark_firstReturn hd) :=
        h.isRunMarking.markArc_headPoint hd
      exact ((congrArg h.pointPiece e).trans ((key _).trans
        (congrArg h.pointPiece ((congrArg (pushoff h).arc e).symm.trans
          ((pushoff h).arc_arc _))))).symm
  · have key : ∀ {d} (hd : IsHeadMark L d), h.pointPiece (headPoint hd) =
        h.pointPiece ((pushoff h).flipPoint (headPoint hd)) := by
      intro d hd
      refine Eq.trans ?_ (congrArg h.pointPiece (h.flipPoint_headPoint hd)).symm
      refine (piece_congr (nearDart_headPoint hd) _ hd.2.2).trans
        ((h.piece_next hd.2.2).symm.trans ?_)
      exact piece_congr ((nearDart_tailPoint _).trans (flip_next_inv_flip d)).symm _ _
    rcases eq_tailPoint_or_headPoint x with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · have e : (pushoff h).flipPoint (headPoint ((h.isHeadMark_flip d).2 hd)) = tailPoint hd :=
        (h.flipPoint_headPoint _).trans (tailPoint_congr (C.flip_flip d) _ _)
      exact (congrArg h.pointPiece e.symm).trans ((key _).symm.trans
        (congrArg h.pointPiece (((pushoff h).flipPoint_flipPoint _).symm.trans
          (congrArg (pushoff h).flipPoint e))))
    · exact key hd

/-- The band dart at the tail of a dart of `L`, seen in the region off `L` there. -/
def bandDart (L : Finset (Fin C.size)) (y : Fin C.size) : Fin C.size :=
  if C.flip y ∈ L then C.flip (C.next (C.flip y)) else C.flip y

variable (hfree : ∀ d ∈ L, C.flip d ∈ L → C.flip (C.next d) ∉ L)

include hfree in
/-- The band dart of a loop is off it and its flip is on it. -/
theorem bandDart_spec (h : C.IsPushable L) {y : Fin C.size} (hy : y ∈ L) :
    bandDart L y ∉ L ∧ C.flip (bandDart L y) ∈ L := by
  by_cases hfy : C.flip y ∈ L
  · rw [bandDart, if_pos hfy, C.flip_flip]
    exact ⟨hfree _ hfy (by rwa [C.flip_flip]), (h.next_mem _).2 hfy⟩
  · rw [bandDart, if_neg hfy, C.flip_flip]
    exact ⟨hfy, hy⟩

/-- The band regions and the polygons: where the corners of `L` go. -/
abbrev Place (h : C.IsPushable L) : Type :=
  Quotient (circleSetoid (pushoff h).arc (pushoff h).flipPoint) ⊕ Quotient (bandSetoid L)

open Classical in
/-- The place of a dart beside `L`: its band region, or the polygon at the start of its run. -/
noncomputable def runPlace (h : C.IsPushable L) (n : Fin C.size) (hn : n ∉ L)
    (hfn : C.flip n ∈ L) : h.Place :=
  if hb : IsBandRegion L n then .inr ⟦⟨n, hb⟩⟧
  else .inl ⟦headPoint (h.isHeadMark_runStart hn hb hfn)⟧

/-- Equal darts have one place. -/
theorem runPlace_congr (h : C.IsPushable L) {n m : Fin C.size} (e : n = m) (hn : n ∉ L)
    (hfn : C.flip n ∈ L) (hm : m ∉ L) (hfm : C.flip m ∈ L) :
    h.runPlace n hn hfn = h.runPlace m hm hfm := by
  subst e
  rfl

/-- The place of a dart in a run is the polygon at its start. -/
theorem runPlace_of_not (h : C.IsPushable L) {n : Fin C.size} (hn : n ∉ L) (hfn : C.flip n ∈ L)
    (hr : ¬ IsBandRegion L n) :
    h.runPlace n hn hfn = .inl ⟦headPoint (h.isHeadMark_runStart hn hr hfn)⟧ :=
  dif_neg hr

/-- Along the band the place stays. -/
theorem runPlace_next (h : C.IsPushable L) {n : Fin C.size} (hn : n ∉ L) (hfn : C.flip n ∈ L)
    (hn' : C.next n ∉ L) (hfn' : C.flip (C.next n) ∈ L) :
    h.runPlace (C.next n) hn' hfn' = h.runPlace n hn hfn := by
  have he := sameRegion_next n
  by_cases hb : IsBandRegion L n
  · rw [runPlace, runPlace, dif_pos hb, dif_pos (h.isBandRegion_of_sameRegion he hb)]
    exact congrArg Sum.inr (Quotient.sound he.symm)
  · have hb' : ¬ IsBandRegion L (C.next n) := fun e => hb (h.isBandRegion_of_sameRegion he.symm e)
    rw [h.runPlace_of_not hn hfn hb, h.runPlace_of_not hn' hfn' hb']
    exact congrArg (Sum.inl ∘ Quotient.mk _) (headPoint_congr (runStart_next hfn') _ _)

/-- The piece beside a place. -/
noncomputable def placePiece (h : C.IsPushable L) : h.Place → Quotient (pieceSetoid L) :=
  Sum.elim (Quotient.lift h.pointPiece fun _ _ e => h.pointPiece_eq_of_circle e)
    (Quotient.lift (fun n => ⟦⟨C.flip n.1, n.2.flip_mem⟩⟧) fun n m e => by
      obtain ⟨n, hn⟩ := n
      obtain ⟨m, hm⟩ := m
      obtain ⟨i, rfl⟩ := (show C.next.SameCycle n m from e).exists_nat_pow_eq
      clear e
      induction i with
      | zero => rfl
      | succ i ih =>
        have e : (C.next ^ (i + 1)) n = C.next ((C.next ^ i) n) := by
          rw [pow_succ', Perm.mul_apply]
        have hi : IsBandRegion L ((C.next ^ i) n) :=
          h.isBandRegion_of_sameRegion (e ▸ (sameRegion_next _).symm) hm
        exact (ih hi).trans ((h.piece_band hi.flip_mem (e ▸ hm.flip_mem)).symm.trans
          (piece_congr (congrArg C.flip e.symm) _ _)))

/-- The piece beside the place of a dart is that across its edge. -/
theorem placePiece_runPlace (h : C.IsPushable L) {n : Fin C.size} (hn : n ∉ L)
    (hfn : C.flip n ∈ L) : h.placePiece (h.runPlace n hn hfn) = ⟦⟨C.flip n, hfn⟩⟧ := by
  by_cases hb : IsBandRegion L n
  · rw [runPlace, dif_pos hb]
    rfl
  · rw [h.runPlace_of_not hn hfn hb]
    exact h.pointPiece_runStart hn hb hfn

/-- The place at the tail of a dart of `L`. -/
noncomputable def cornerPlace (h : C.IsPushable L)
    (hfree : ∀ d ∈ L, C.flip d ∈ L → C.flip (C.next d) ∉ L) (y : {d // d ∈ L}) : h.Place :=
  h.runPlace (bandDart L y) (h.bandDart_spec hfree y.2).1 (h.bandDart_spec hfree y.2).2

/-- The piece beside the place at a corner is that of the corner. -/
theorem placePiece_cornerPlace (h : C.IsPushable L) (y : {d // d ∈ L}) :
    h.placePiece (h.cornerPlace hfree y) = ⟦y⟧ := by
  refine (h.placePiece_runPlace _ _).trans ?_
  obtain ⟨y, hy⟩ := y
  by_cases hfy : C.flip y ∈ L
  · refine (piece_congr ?_ _ ((h.next_mem _).2 hfy)).trans ((h.piece_next hfy).trans
      (piece_flip hy hfy))
    rw [bandDart, if_pos hfy, C.flip_flip]
  · exact piece_congr (by rw [bandDart, if_neg hfy, C.flip_flip]) _ _

/-- Across an edge inside the two tails at a corner have one place. -/
theorem cornerPlace_across (h : C.IsPushable L) (u : {d // d ∈ L}) (hu : C.flip u.1 ∈ L) :
    h.cornerPlace hfree ⟨C.next u, (h.next_mem _).2 u.2⟩ =
      h.cornerPlace hfree ⟨C.flip u, hu⟩ := by
  refine h.runPlace_congr ?_ _ _ _ _
  rw [bandDart, if_neg (hfree _ u.2 hu), bandDart, if_pos (by rw [C.flip_flip]; exact u.2),
    C.flip_flip]

/-- Beside the band the place at a corner is that at the next one. -/
theorem cornerPlace_next (h : C.IsPushable L) (y : {d // d ∈ L}) (hy : C.flip y.1 ∉ L) :
    h.cornerPlace hfree ⟨C.next y, (h.next_mem _).2 y.2⟩ = h.cornerPlace hfree y := by
  obtain ⟨y, hyL⟩ := y
  have hby : bandDart L y = C.flip y := if_neg hy
  have hp : C.next (C.next⁻¹ (C.flip y)) = C.flip y := C.next.apply_symm_apply _
  have hfp : C.flip (C.next (C.next⁻¹ (C.flip y))) ∈ L := by rwa [hp, C.flip_flip]
  have hp' : C.next⁻¹ (C.flip y) ∉ L := h.next_inv_notMem hy
  by_cases hn : C.flip (C.next y) ∈ L
  · -- one run
    have hb : bandDart L (C.next y) = C.next⁻¹ (C.flip y) := by
      rw [bandDart, if_pos hn, ← flip_next_inv_flip, C.flip_flip]
    have hfb : C.flip (C.next⁻¹ (C.flip y)) ∈ L := by
      rw [flip_next_inv_flip]
      exact (h.next_mem _).2 hn
    exact (h.runPlace_congr hb _ _ hp' hfb).trans ((h.runPlace_next hp' hfb
      (by rwa [hp]) hfp).symm.trans (h.runPlace_congr (hp.trans hby.symm) _ _ _ _))
  · -- two runs meeting at a point
    set t := C.next (C.flip (C.next y)) with ht
    have hinv : C.next⁻¹ t = C.flip (C.next y) := C.next.symm_apply_apply _
    have htf : C.flip t = C.next⁻¹ (C.flip y) := by
      rw [ht, ← flip_next_inv_flip, C.flip_flip]
    have htL : t ∉ L := fun e => hn ((h.next_mem _).1 e)
    have htm : IsTailMark L t :=
      ⟨htL, htf ▸ hp', by rw [hinv, C.flip_flip]; exact (h.next_mem y).2 hyL⟩
    have hhm : IsHeadMark L (C.flip t) := (h.isHeadMark_flip t).2 htm
    obtain ⟨he, harc⟩ := h.arc_tailPoint htm
    have hr : ¬ IsBandRegion L (C.next⁻¹ (C.flip y)) :=
      not_isBandRegion (Perm.SameCycle.refl _ _) (by rwa [← htf, C.flip_flip])
    have hr' : ¬ IsBandRegion L (C.flip y) :=
      fun e => hr (h.isBandRegion_of_sameRegion
        (d := C.flip y) (by
          have := (sameRegion_next (C.next⁻¹ (C.flip y))).symm
          rw [hp] at this
          exact this) e)
    have hrn : ¬ IsBandRegion L (C.flip (C.next y)) :=
      not_isBandRegion (sameRegion_next _) (show C.flip t ∉ L from htm.2.1)
    have hfy : C.flip (C.flip y) ∈ L := by rwa [C.flip_flip]
    have hfn : C.flip (C.flip (C.next y)) ∈ L := by
      rw [C.flip_flip]
      exact (h.next_mem y).2 hyL
    refine (h.runPlace_congr (show bandDart L (C.next y) = C.flip (C.next y) from if_neg hn)
      _ _ hn hfn).trans (Eq.trans ?_ (h.runPlace_congr hby _ _ hy hfy).symm)
    rw [h.runPlace_of_not hn hfn hrn, h.runPlace_of_not hy hfy hr']
    have h1 : (headPoint (h.isHeadMark_runStart hn hrn hfn) : Point (pushoff h).count) =
        headPoint he :=
      headPoint_congr (by rw [hinv]) _ _
    have h2 : (headPoint (h.isHeadMark_runStart hy hr' hfy) : Point (pushoff h).count) =
        headPoint hhm := by
      refine headPoint_congr ?_ _ _
      have hs := runStart_next hfp
      rw [hp] at hs
      rw [hs, ← htf, runStart_eq_self (by rw [C.flip_flip]; exact htL)]
    have h3 : (pushoff h).flipPoint (headPoint hhm) = tailPoint htm :=
      (h.flipPoint_headPoint hhm).trans (tailPoint_congr (C.flip_flip t) _ _)
    rw [h1, h2, ← harc]
    exact congrArg Sum.inl (Quotient.sound (Setoid.symm' _ (Setoid.trans' _
      (circleSetoid_right _ _ _)
      (h3.symm ▸ circleSetoid_left (pushoff h).arc (pushoff h).flipPoint (tailPoint htm)))))

/-- Every place is at a corner. -/
theorem cornerPlace_surjective (h : C.IsPushable L) :
    Function.Surjective (h.cornerPlace hfree) := by
  rintro (c | c)
  · induction c using Quotient.ind with
    | _ p =>
      have key : ∀ {d} (hd : IsHeadMark L d), ∃ y,
          h.cornerPlace hfree y = .inl ⟦headPoint hd⟧ := fun {d} hd => by
        have hr : ¬ IsBandRegion L d := not_isBandRegion (Perm.SameCycle.refl _ _) hd.2.1
        have hn : C.next d ∉ L := fun e => hd.1 ((h.next_mem d).1 e)
        have hrn : ¬ IsBandRegion L (C.next d) := fun e =>
          hr (h.isBandRegion_of_sameRegion (sameRegion_next d).symm e)
        refine ⟨⟨_, hd.2.2⟩, (h.runPlace_congr ?_ _ _ hn hd.2.2).trans ?_⟩
        · rw [bandDart, C.flip_flip, if_neg hn]
        · rw [h.runPlace_of_not hn hd.2.2 hrn]
          exact congrArg (Sum.inl ∘ Quotient.mk _) (headPoint_congr
            ((runStart_next hd.2.2).trans (runStart_eq_self hd.2.1)) _ _)
      rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · obtain ⟨he, e⟩ := h.arc_tailPoint hd
        obtain ⟨y, hy⟩ := key he
        refine ⟨y, hy.trans (congrArg Sum.inl (Quotient.sound ?_))⟩
        rw [← e]
        exact Setoid.symm' _ (circleSetoid_left _ _ _)
      · exact key hd
  · induction c using Quotient.ind with
    | _ n =>
      obtain ⟨n, hn⟩ := n
      refine ⟨⟨C.flip n, hn.flip_mem⟩, ?_⟩
      refine (h.runPlace_congr ?_ _ _ hn.1 hn.flip_mem).trans (dif_pos hn)
      rw [bandDart, C.flip_flip, if_neg hn.1]

end IsPushable

end NormalSurfaces.Knottedness.PatternedComplex
