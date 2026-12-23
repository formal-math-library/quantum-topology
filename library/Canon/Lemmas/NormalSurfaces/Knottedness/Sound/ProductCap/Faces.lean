/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ProductCap.Darts

/-!
# The faces of a product part

A face of prisms over a base keeps to one end or to one run of the rim between marks, and the
marks meet in threes exactly at the two ends of each marked vertical.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

namespace PatternedComplex

variable {C : PatternedComplex} {V : Finset (Fin C.size)} {top : Fin C.size → Bool}

/-- What is kept along rims and across edges without mark is kept in a face. -/
private theorem iff_of_faceSetoid {Q : Fin C.size → Prop}
    (hnext : ∀ x, Q x → Q (C.next x))
    (hmate : ∀ x, C.mark x = false → Q x → Q (C.boundaryMate x)) {x y : Fin C.size}
    (h : C.faceSetoid x y) : Q x ↔ Q y := by
  have hpow : ∀ (n : ℕ) x, Q x → Q ((C.next ^ n) x) := fun n => by
    induction n with
    | zero => exact fun _ hx => hx
    | succ n ih => exact fun x hx => by rw [pow_succ', Perm.mul_apply]; exact hnext _ (ih x hx)
  induction h with
  | rel x y e =>
    rcases e.2.2 with rfl | ⟨hu, rfl⟩
    · refine ⟨hnext x, fun hx => ?_⟩
      obtain ⟨n, hn⟩ := (Perm.SameCycle.refl C.next x).apply_left.exists_nat_pow_eq
      exact hn ▸ hpow n _ hx
    · refine ⟨hmate x hu, fun hx => ?_⟩
      have := hmate _ (by rw [mark_boundaryMate, hu]) hx
      rwa [boundaryMate_boundaryMate] at this
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The vertical at the tail of a dart of a product part. -/
private def tailVert (C : PatternedComplex) (V : Finset (Fin C.size)) (x : Fin C.size) :
    Fin C.size :=
  if x ∈ V then x else if C.rot x ∈ V then C.rot x else C.rot (C.rot x)

namespace IsProductPart

variable (h : C.IsProductPart V top)
include h

/-- The verticals at the tails of the three kinds of darts. -/
private theorem tailVert_mem {v : Fin C.size} (hv : v ∈ V) :
    C.tailVert V v = v ∧ C.tailVert V (C.next v) = C.flip v ∧
      C.tailVert V (C.endRim v) = C.opposite v := by
  refine ⟨if_pos hv, ?_, ?_⟩
  · have h₁ : C.rot (C.next v) ∉ V := h.rot_next hv ▸ h.endRim_not_mem _ (h.endNext_mem hv)
    simp only [tailVert, if_neg (h.next_not_mem v hv), if_neg h₁]
    rw [h.rot_next hv, rot_endRim, endNext_apply, h.opposite_opposite _ (h.flip_mem v hv)]
  · simp only [tailVert, if_neg (h.endRim_not_mem v hv)]
    exact if_pos (h.opposite_mem v hv)

variable (htop : ∀ v ∈ V, C.kind v = .glued → top (C.glue v) = !top v)
include htop

/-- The partner of a side of an end is at the same end. -/
private theorem top_endPartner {v : Fin C.size} (hv : v ∈ V) :
    top (C.endPartner v) = top v := by
  rw [endPartner]
  split
  next hg => rw [h.top_opposite _ (h.glue_vert v hv), htop v hv hg, Bool.not_not]
  next => rfl

/-! #### The faces -/

/-- A face keeps to one end. -/
theorem isEndAt_iff_of_faceSetoid {b : Bool} {x y : Fin C.size} (hxy : C.faceSetoid x y) :
    C.IsEndAt V top b x ↔ C.IsEndAt V top b y := by
  refine iff_of_faceSetoid ?_ ?_ hxy
  · rintro _ ⟨v, hv, rfl, e⟩
    exact ⟨_, h.endNext_mem hv, h.next_endRim hv, (h.top_endNext hv).trans e⟩
  · rintro _ hu ⟨v, hv, rfl, e⟩
    have hg : C.kind v = .glued := by
      by_contra hg
      rw [h.mark_endRim hv, h.kind_eq_lake hv hg] at hu
      cases hu
    exact ⟨_, h.endPartner_mem hv, h.boundaryMate_endRim_of_glued hv hg,
      (h.top_endPartner htop hv).trans e⟩

/-- Round the rim of the base the verticals keep pointing the same way. -/
theorem isRimVertical_boundaryNext {c : Bool} {v : Fin C.size}
    (hv : C.IsRimVertical V top c v) : C.IsRimVertical V top c (C.boundaryNext v) := by
  obtain ⟨hv, hk, e⟩ := hv
  obtain ⟨h₁, h₂⟩ := h.boundaryNext_lake hv hk
  refine ⟨h₁, h₂, ?_⟩
  rw [boundaryNext_apply, h.top_opposite _ (h.boundaryMate_mem hv),
    h.top_boundaryMate htop hv hk, Bool.not_not, e]

/-- All verticals on the way round the rim point the same way. -/
theorem isRimVertical_pow {c : Bool} {v : Fin C.size} (hv : C.IsRimVertical V top c v) :
    ∀ n : ℕ, C.IsRimVertical V top c ((C.boundaryNext ^ n) v) := by
  intro n
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact h.isRimVertical_boundaryNext htop ih

/-- A face of sides keeps to one run. -/
theorem isRunAt_iff_of_faceSetoid {c : Bool} {L : Option (Fin C.size)} {x y : Fin C.size}
    (hxy : C.faceSetoid x y) : C.IsRunAt V top c L x ↔ C.IsRunAt V top c L y := by
  refine iff_of_faceSetoid ?_ ?_ hxy
  · rintro x ⟨v, hv, hs, e⟩
    exact ⟨v, hv, hs.apply_right, e⟩
  · rintro x hu ⟨v, ⟨hv, hk, hc⟩, hs, e⟩
    rcases h.sameRegion_cases hv hs with rfl | rfl | rfl | rfl
    · refine ⟨C.boundaryNext x, h.isRimVertical_boundaryNext htop ⟨hv, hk, hc⟩, ?_, ?_⟩
      · refine ⟨2, ?_⟩
        rw [zpow_two, Perm.mul_apply, ← opposite_apply, h.opposite_boundaryNext hv]
      · rw [← e]
        exact firstOnWay_apply (σ := C.boundaryNext) (p := fun x => C.mark x = true) (by simp [hu])
    · rw [h.mark_next v hv, hk] at hu
      cases hu
    · obtain ⟨hm, hmk⟩ := h.boundaryMate_lake (h.opposite_mem v hv) ((C.kind_opposite v).trans hk)
      refine ⟨C.boundaryMate (C.opposite v), ⟨hm, hmk, ?_⟩, Perm.SameCycle.refl _ _, ?_⟩
      · rw [h.top_boundaryMate htop (h.opposite_mem v hv) ((C.kind_opposite v).trans hk),
          h.top_opposite v hv, Bool.not_not, hc]
      · have hb : C.boundaryNext (C.boundaryMate (C.opposite v)) = v := by
          rw [boundaryNext_apply, boundaryMate_boundaryMate]
          exact h.next_next_opposite hv
        have := firstOnWay_apply (σ := C.boundaryNext) (p := fun x => C.mark x = true)
          (x := C.boundaryMate (C.opposite v)) (by simp [mark_boundaryMate, hu])
        rw [hb] at this
        exact this.symm.trans e
    · rw [h.mark_next _ (h.opposite_mem v hv), C.kind_opposite, hk] at hu
      cases hu

omit htop in
/-- Sides with no mark between them are in one face. -/
private theorem faceSetoid_pow {v : Fin C.size} (hv : v ∈ V) (hk : C.kind v = .lake) :
    ∀ n : ℕ, (∀ i < n, ¬ C.mark ((C.boundaryNext ^ i) v) = true) →
      C.faceSetoid v ((C.boundaryNext ^ n) v) := by
  intro n
  induction n with
  | zero => exact fun _ => Setoid.refl' _ _
  | succ n ih =>
    intro hn
    refine Setoid.trans' _ (ih fun i hi => hn i (by omega)) ?_
    set w := (C.boundaryNext ^ n) v with hw
    obtain ⟨hwV, hwk⟩ : w ∈ V ∧ C.kind w = .lake := by
      have := h.zpow_lake hv hk (n : ℤ)
      rwa [zpow_natCast] at this
    rw [pow_succ', Perm.mul_apply, ← hw]
    obtain ⟨-, hmk⟩ := h.boundaryMate_lake hwV hwk
    refine Setoid.trans' _ (faceSetoid_boundaryMate hwk hmk
      (Bool.eq_false_iff.2 (hn n (by omega))))
      (PatternedComplex.faceSetoid_of_sameRegion hmk ⟨2, ?_⟩)
    rw [zpow_two, Perm.mul_apply, boundaryNext_apply]
    rfl

/-- The rim of the base of a disc is one circle. -/
theorem rim_sameCycle {c : Bool} (hall : ∀ u, u ∈ C.productDarts V)
    (hconn : C.IsBaseConnected V) (hone : baseEuler h.toIsProductSet = 1) {v w : Fin C.size}
    (hv : C.IsRimVertical V top c v) (hw : C.IsRimVertical V top c w) :
    C.boundaryNext.SameCycle v w := by
  have hgl : ∀ d ∈ V, C.glue d ∈ V := fun d hd => h.glue_mem d hd (hall _)
  have hB := h.toIsProductSet.isBorderedSurface_base hgl
  set hs := h.toIsProductSet
  have hfix : ∀ p : V, hs.gluePerm p = p ↔ C.kind p.1 = .lake := fun p => by
    rw [IsProductSet.gluePerm_eq_self_iff (h := hs) hgl]
    exact ⟨h.kind_eq_lake p.2, fun e => by simp [e]⟩
  let rep : Fin C.size → Fin C.size := fun x => if top x = c then x else C.opposite x
  have key : ∀ p q : V, Knottedness.boundarySetoid hs.sidePerm hs.endPerm hs.gluePerm p q →
      C.boundaryNext.SameCycle (rep p) (rep q) := by
    intro p q r
    induction r with
    | rel p q e =>
      obtain ⟨hp, hq, rfl | e⟩ := e
      · refine (?_ : rep p = rep (C.opposite p)) ▸ Perm.SameCycle.refl _ _
        simp only [rep, h.top_opposite _ p.2]
        by_cases ht : top p = c
        · simp [ht, h.opposite_opposite _ p.2]
        · simp [show (!top p.1) = c by revert ht; cases top p.1 <;> cases c <;> simp, ht]
      · have hc : circleSetoid C.flip C.glue p.1 q.1 :=
          circleSetoid_le (r := (circleSetoid C.flip C.glue).comap Subtype.val)
            (fun x => circleSetoid_apply_left C.flip C.glue x.1)
            (fun x => by
              rw [Setoid.comap_rel, IsProductSet.coe_gluePerm (h := hs) hgl]
              exact circleSetoid_apply_right C.flip C.glue x.1) e
        have hpk := (hfix p).1 hp
        rcases eq_or_eq_boundaryMate (by simp [hpk]) (by simp [(hfix q).1 hq]) hc with e | e
        · rw [e]
        · rw [e]
          have hm := h.boundaryMate_mem p.2
          simp only [rep, h.top_boundaryMate htop p.2 hpk]
          by_cases ht : top p = c
          · simp only [ht, if_true, Bool.not_eq_eq_eq_not, Bool.eq_not_self, if_false]
            exact ⟨1, by simp [boundaryNext_apply, opposite_apply]⟩
          · simp only [show (!top p.1) = c by revert ht; cases top p.1 <;> cases c <;> simp,
              if_true, if_neg ht]
            refine Perm.SameCycle.symm ⟨1, ?_⟩
            rw [zpow_one, boundaryNext_apply, boundaryMate_boundaryMate, opposite_apply]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have := key ⟨v, hv.1⟩ ⟨w, hw.1⟩ (hB.boundarySetoid_of_eulerChar_eq_one
    (IsProductSet.isConnected_base (h := hs) hgl hconn)
    ((IsProductSet.baseEuler_eq_eulerChar (h := hs)).symm.trans hone)
    ((hfix ⟨v, hv.1⟩).2 hv.2.1) ((hfix ⟨w, hw.1⟩).2 hw.2.1))
  simpa [rep, hv.2.2, hw.2.2] using this

/-- Sides of one run are in one face. -/
theorem faceSetoid_of_runEnd {c : Bool} (hall : ∀ u, u ∈ C.productDarts V)
    (hconn : C.IsBaseConnected V) (hone : baseEuler h.toIsProductSet = 1) {v w : Fin C.size}
    (hv : C.IsRimVertical V top c v) (hw : C.IsRimVertical V top c w)
    (he : C.runEnd v = C.runEnd w) : C.faceSetoid v w := by
  rcases firstOnWay_cases (σ := C.boundaryNext) (p := fun x => C.mark x = true) v with
    ⟨k, ek, -, hk⟩ | ⟨ek, hk⟩
  · rcases firstOnWay_cases (σ := C.boundaryNext) (p := fun x => C.mark x = true) w with
      ⟨j, ej, -, hj⟩ | ⟨ej, -⟩
    · have e := Option.some.inj (ek.symm.trans (he.trans ej))
      exact Setoid.trans' _ (h.faceSetoid_pow hv.1 hv.2.1 k hk)
        (e ▸ Setoid.symm' _ (h.faceSetoid_pow hw.1 hw.2.1 j hj))
    · cases ek.symm.trans (he.trans ej)
  · obtain ⟨n, rfl⟩ := (h.rim_sameCycle htop hall hconn hone hv hw).exists_nat_pow_eq
    exact h.faceSetoid_pow hv.1 hv.2.1 n fun i _ => hk i

/-- Each end is one face. -/
theorem faceSetoid_endRim (hall : ∀ u, u ∈ C.productDarts V) (hsep : C.HasSeparateCaps)
    (hconn : C.IsBaseConnected V) {u w : Fin C.size} (hu : u ∈ V) (hw : w ∈ V)
    (e : top u = top w) : C.faceSetoid (C.endRim u) (C.endRim w) := by
  have hgl : ∀ d ∈ V, C.glue d ∈ V := fun d hd => h.glue_mem d hd (hall _)
  set hs := h.toIsProductSet
  let pick : V → Fin C.size := fun p => C.endRim (if top p.1 = top u then p.1 else C.opposite p.1)
  have hnot : ∀ x, ¬ top x = top u → (!top x) = top u := fun x hx => by
    revert hx; cases top x <;> cases top u <;> simp
  have hside : ∀ v ∈ V, C.faceSetoid (C.endRim v) (C.endRim (C.endNext v)) := fun v hv => by
    rw [← h.next_endRim hv]
    exact faceSetoid_next (h.kind_endRim v hv)
  have hacross : ∀ v ∈ V, C.kind v = .glued →
      C.faceSetoid (C.endRim v) (C.endRim (C.endPartner v)) := fun v hv hg => by
    rw [← h.boundaryMate_endRim_of_glued hv hg]
    refine faceSetoid_boundaryMate (h.kind_endRim v hv) (hsep _ (h.kind_endRim v hv)) ?_
    rw [h.mark_endRim hv, hg]
    rfl
  have hle : flagSetoid hs.sidePerm hs.endPerm hs.gluePerm ≤ C.faceSetoid.comap pick := by
    refine flagSetoid_le (fun p => ?_) (fun p => ?_) fun p => ?_ <;> rw [Setoid.comap_rel]
    · simp only [pick, IsProductSet.coe_sidePerm, ← opposite_apply, h.top_opposite _ p.2]
      by_cases ht : top p.1 = top u
      · simp [ht, h.opposite_opposite _ p.2]
      · simp [ht, hnot _ ht]
    · simp only [pick, IsProductSet.coe_endPerm, h.top_flip _ p.2]
      by_cases ht : top p.1 = top u
      · simpa [ht, ← endNext_apply] using hside _ p.2
      · simp only [if_neg ht, if_pos (hnot _ ht)]
        have := hside _ (h.flip_mem _ p.2)
        rw [endNext_apply, C.flip_flip] at this
        exact Setoid.symm' _ this
    · by_cases hp : hs.gluePerm p = p
      · rw [hp]
      have hg : C.kind p.1 = .glued := by
        by_contra hg
        exact hp ((IsProductSet.gluePerm_eq_self_iff (h := hs) hgl p).2 hg)
      simp only [pick, IsProductSet.coe_gluePerm (h := hs) hgl, htop _ p.2 hg]
      by_cases ht : top p.1 = top u
      · simpa [ht, endPartner, hg] using hacross _ p.2 hg
      · simp only [if_neg ht, if_pos (hnot _ ht)]
        have := hacross _ (h.glue_vert _ p.2) ((C.kind_glue _).trans hg)
        rw [endPartner, if_pos ((C.kind_glue _).trans hg), C.glue_glue] at this
        exact Setoid.symm' _ this
  have := hle (IsProductSet.isConnected_base (h := hs) hgl hconn ⟨u, hu⟩ ⟨w, hw⟩)
  rw [Setoid.comap_rel] at this
  simpa [pick, e] using this

/-! #### The branches -/

/-- A vertex of the complex has one point of the base and one end. -/
private theorem key_eq {x y : Fin C.size} (hall : ∀ u, u ∈ C.productDarts V)
    (hxy : C.vertexSetoid x y) :
    circleSetoid C.flip C.glue (C.tailVert V x) (C.tailVert V y) ∧
      top (C.tailVert V x) = top (C.tailVert V y) := by
  induction hxy with
  | rel x y e =>
    obtain ⟨v, hv, hx⟩ := h.exists_form hall x
    obtain ⟨hv₀, hv₁, hv₂⟩ := h.tailVert_mem hv
    rcases e with rfl | ⟨hg, rfl⟩
    · rcases hx with rfl | rfl | rfl
      · rw [← C.next_flip x, (h.tailVert_mem (h.flip_mem x hv)).2.1, C.flip_flip, hv₀]
        exact ⟨Setoid.refl' _ _, rfl⟩
      · rw [h.rot_next hv, (h.tailVert_mem (h.endNext_mem hv)).2.2, endNext_apply,
          h.opposite_opposite _ (h.flip_mem v hv), hv₁]
        exact ⟨Setoid.refl' _ _, rfl⟩
      · rw [rot_endRim, (h.tailVert_mem (h.opposite_mem v hv)).1, hv₂]
        exact ⟨Setoid.refl' _ _, rfl⟩
    · rcases hx with rfl | rfl | rfl
      · have hy := h.glue_vert x hv
        rw [(h.tailVert_mem hy).2.1, hv₀]
        refine ⟨Setoid.trans' _ (circleSetoid_apply_right C.flip C.glue x)
          (circleSetoid_apply_left C.flip C.glue _), ?_⟩
        rw [h.top_flip _ hy, htop x hv hg, Bool.not_not]
      · have hg' : C.kind v = .glued := (C.kind_next v).symm.trans hg
        rw [show C.next (C.glue (C.next v)) = C.glue v from C.next_glue_next v hg',
          (h.tailVert_mem (h.glue_vert v hv)).1, hv₁]
        refine ⟨Setoid.trans' _ (Setoid.symm' _ (circleSetoid_apply_left C.flip C.glue v))
          (circleSetoid_apply_right C.flip C.glue v), ?_⟩
        rw [h.top_flip _ hv, htop v hv hg']
      · rw [h.kind_endRim v hv] at hg
        cases hg
  | refl => exact ⟨Setoid.refl' _ _, rfl⟩
  | symm _ _ _ ih => exact ⟨Setoid.symm' _ ih.1, ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨Setoid.trans' _ ih.1 ih'.1, ih.2.trans ih'.2⟩

omit htop in
/-- Each mark ends at the vertex of a vertical in the boundary. -/
theorem exists_vertical_of_mark (hall : ∀ u, u ∈ C.productDarts V) {e : Fin C.size}
    (hk : C.kind e = .lake) (hm : C.mark e = true) :
    ∃ v ∈ V, C.kind v = .lake ∧ C.vertexSetoid e v ∧
      (e = v ∨ e = C.endRim (C.opposite v) ∨ e = C.next (C.boundaryMate v)) := by
  obtain ⟨w, hw, rfl | rfl | rfl⟩ := h.exists_form hall e
  · exact ⟨e, hw, hk, Setoid.refl' _ _, .inl rfl⟩
  · have hwk : C.kind w = .lake := (C.kind_next w).symm.trans hk
    obtain ⟨hm₁, hm₂⟩ := h.boundaryMate_lake hw hwk
    refine ⟨_, hm₁, hm₂, ?_, .inr (.inr (by rw [boundaryMate_boundaryMate]))⟩
    have := vertexSetoid_next_boundaryMate (show C.kind (C.boundaryMate w) ≠ .glued by simp [hm₂])
    rw [boundaryMate_boundaryMate] at this
    exact Setoid.symm' _ this
  · have hwk : C.kind w = .lake := by simpa [h.mark_endRim hw] using hm
    exact ⟨_, h.opposite_mem w hw, (C.kind_opposite w).trans hwk,
      Relation.EqvGen.rel _ _ (.inl rfl), .inr (.inl (by rw [h.opposite_opposite w hw]))⟩

/-- The marks at the vertex of a vertical in the boundary. -/
private theorem mem_marks_iff (hall : ∀ u, u ∈ C.productDarts V) {v e : Fin C.size} (hv : v ∈ V)
    (hk : C.kind v = .lake) :
    C.kind e = .lake ∧ C.mark e = true ∧ C.vertexSetoid v e ↔
      e = C.endRim (C.opposite v) ∨ e = C.next (C.boundaryMate v) ∨
        (C.mark v = true ∧ e = v) := by
  obtain ⟨hm₁, hm₂⟩ := h.boundaryMate_lake hv hk
  constructor
  · rintro ⟨hek, hem, hve⟩
    obtain ⟨w, hw, hwk, hew, hform⟩ := h.exists_vertical_of_mark hall hek hem
    obtain ⟨hc, ht⟩ := h.key_eq htop hall (Setoid.trans' _ hve hew)
    rw [(h.tailVert_mem hv).1, (h.tailVert_mem hw).1] at hc ht
    obtain rfl : w = v := (eq_or_eq_boundaryMate (by simp [hk]) (by simp [hwk]) hc).resolve_right
      fun e => by simp [e, h.top_boundaryMate htop hv hk] at ht
    rcases hform with rfl | e | e
    exacts [.inr (.inr ⟨hem, rfl⟩), .inl e, .inr (.inl e)]
  · rintro (rfl | rfl | ⟨hm, rfl⟩)
    · have ho := h.opposite_mem v hv
      refine ⟨h.kind_endRim _ ho, by rw [h.mark_endRim ho, C.kind_opposite, hk]; rfl,
        Setoid.symm' _ (Relation.EqvGen.rel _ _ (.inl ?_))⟩
      rw [rot_endRim, h.opposite_opposite v hv]
    · exact ⟨by rw [next_apply, C.kind_next, hm₂], by rw [h.mark_next _ hm₁, hm₂]; rfl,
        vertexSetoid_next_boundaryMate (by simp [hk])⟩
    · exact ⟨hk, hm, Setoid.refl' _ _⟩

omit htop in
/-- The darts of these marks differ. -/
private theorem three_distinct {v : Fin C.size} (hv : v ∈ V) :
    v ≠ C.endRim (C.opposite v) ∧ v ≠ C.next (C.boundaryMate v) ∧
      C.endRim (C.opposite v) ≠ C.next (C.boundaryMate v) :=
  ⟨fun e => h.endRim_not_mem _ (h.opposite_mem v hv) (e ▸ hv),
    fun e => h.next_not_mem _ (h.boundaryMate_mem hv) (e ▸ hv),
    fun e => h.next_ne_endRim (h.boundaryMate_mem hv) (h.opposite_mem v hv) e.symm⟩

/-- Two rims meet at such a vertex, and the vertical when it is marked. -/
theorem markDegree_eq (hall : ∀ u, u ∈ C.productDarts V) {v d : Fin C.size} (hv : v ∈ V)
    (hk : C.kind v = .lake) (hd : C.vertexSetoid d v) :
    C.markDegree d = if C.mark v then 3 else 2 := by
  classical
  obtain ⟨h₁, h₂, h₃⟩ := h.three_distinct hv
  have hset : {e | C.kind e = .lake ∧ C.mark e = true ∧ C.vertexSetoid d e} =
      if C.mark v then {v, C.endRim (C.opposite v), C.next (C.boundaryMate v)}
      else {C.endRim (C.opposite v), C.next (C.boundaryMate v)} := by
    ext e
    rw [Set.mem_ofPred_eq, show C.vertexSetoid d e ↔ C.vertexSetoid v e from
      ⟨Setoid.trans' _ (Setoid.symm' _ hd), Setoid.trans' _ hd⟩, h.mem_marks_iff htop hall hv hk]
    cases hm : C.mark v <;> simp
    tauto
  rw [markDegree, hset]
  cases C.mark v
  · simp only [Bool.false_eq_true, if_false]
    exact Set.ncard_pair h₃
  · simp only [if_true]
    exact Set.ncard_eq_three.2 ⟨_, _, _, h₁, h₂, h₃, rfl⟩

/-- Each marked vertical gives three darts with branching. -/
theorem branches_eq (hall : ∀ u, u ∈ C.productDarts V) :
    {d | C.kind d = .lake ∧ C.mark d = true ∧ C.markDegree d = 3}.ncard =
      3 * C.verticalMarks V := by
  classical
  let M := V.filter fun d => C.kind d = .lake ∧ C.mark d = true
  let pick : Fin C.size × Fin 3 → Fin C.size := fun p =>
    ![p.1, C.endRim (C.opposite p.1), C.next (C.boundaryMate p.1)] p.2
  have himage : {d | C.kind d = .lake ∧ C.mark d = true ∧ C.markDegree d = 3} =
      ((M ×ˢ (Finset.univ : Finset (Fin 3))).image pick : Set (Fin C.size)) := by
    ext e
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_product, Finset.mem_univ, and_true, Prod.exists, M, Finset.mem_filter, pick]
    constructor
    · rintro ⟨hek, hem, hdeg⟩
      obtain ⟨v, hv, hk, hev, hform⟩ := h.exists_vertical_of_mark hall hek hem
      rw [h.markDegree_eq htop hall hv hk hev] at hdeg
      have hm : C.mark v = true := by
        cases hm : C.mark v
        · simp [hm] at hdeg
        · rfl
      rcases hform with rfl | rfl | rfl
      exacts [⟨e, 0, ⟨hv, hk, hm⟩, rfl⟩, ⟨v, 1, ⟨hv, hk, hm⟩, rfl⟩, ⟨v, 2, ⟨hv, hk, hm⟩, rfl⟩]
    · rintro ⟨v, i, ⟨hv, hk, hm⟩, rfl⟩
      have key : ∀ e, (e = C.endRim (C.opposite v) ∨ e = C.next (C.boundaryMate v) ∨
          (C.mark v = true ∧ e = v)) →
          C.kind e = .lake ∧ C.mark e = true ∧ C.markDegree e = 3 := fun e he => by
        obtain ⟨h₁, h₂, h₃⟩ := (h.mem_marks_iff htop hall hv hk).2 he
        exact ⟨h₁, h₂, by rw [h.markDegree_eq htop hall hv hk (Setoid.symm' _ h₃), if_pos hm]⟩
      fin_cases i
      exacts [key _ (.inr (.inr ⟨hm, rfl⟩)), key _ (.inl rfl), key _ (.inr (.inl rfl))]
  rw [himage, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_product,
    Finset.card_univ, Fintype.card_fin, mul_comm]
  · rfl
  rintro ⟨v, i⟩ hp ⟨w, j⟩ hq e
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter, M] at hp hq
  have hv := hp.1.1
  have hw := hq.1.1
  have hvo := h.opposite_mem v hv
  have hwo := h.opposite_mem w hw
  have hvm := h.boundaryMate_mem hv
  have hwm := h.boundaryMate_mem hw
  fin_cases i <;> fin_cases j <;> simp [pick, -next_apply] at e ⊢
  · exact e
  · exact h.endRim_not_mem _ hwo (e ▸ hv)
  · exact h.next_not_mem _ hwm (e ▸ hv)
  · exact h.endRim_not_mem _ hvo (e ▸ hw)
  · exact e
  · exact h.next_ne_endRim hwm hvo e.symm
  · exact h.next_not_mem _ hvm (e ▸ hw)
  · exact h.next_ne_endRim hvm hwo e
  · exact e

end IsProductPart

end PatternedComplex

end NormalSurfaces.Knottedness
