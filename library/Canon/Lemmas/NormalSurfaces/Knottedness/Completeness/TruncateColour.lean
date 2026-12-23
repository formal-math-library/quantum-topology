/-
Colours of a stage carried to its truncation.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.BandSide
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TruncateDisc

/-!
# Colours after truncation

Every gap of a straight pattern in a truncated stage lies over a gap of the pattern before the
truncation: a gap of a long side over the gap across it, a gap on a short edge over the gap at the
tail of its truncated dart or of the lake dart there. These have one colour in a colouring, as the
bridges of a chain end at one vertex of the boundary, so a colouring gives one after truncation.

## Main definitions

* `PatternedComplex.Pattern.untruncGap`: the gap under a gap.
* `PatternedComplex.Pattern.acrossGap`, `PatternedComplex.Pattern.backGap`: the gaps at the tails
  of a short edge.

## Main results

* `PatternedComplex.IsOpenedStage.apply_bridge_tail`: the two colours at the tail of a bridge.
* `PatternedComplex.IsOpenedStage.isColouring_untruncGap`: the colouring after truncation.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex} {E : Fin C.size → Bool}

namespace Pattern

variable {hE : C.IsTruncatable E} (P : (C.truncateSeamed hE).Pattern)

/-- The gap under a gap after truncation. -/
def untruncGap (x : Place P.count) : Place P.untruncCount :=
  match (truncEquiv E).symm x.1 with
  | .old d => ⟨d, ⟨min x.2.1 (P.untruncCount d), by omega⟩⟩
  | .side e => ⟨e.1, ⟨P.untruncCount e.1 - x.2.1, by omega⟩⟩
  | .across e => ⟨e.1, 0⟩
  | .back e => ⟨C.rot (C.rot e.1), 0⟩

/-- An old gap lies over itself. -/
theorem untruncGap_truncPlace (z : Place P.untruncCount) : P.untruncGap (P.truncPlace z) = z := by
  have h : (truncEquiv E).symm (P.truncPlace z).1 = .old z.1 := symm_apply_apply _ _
  rw [untruncGap, h]
  refine Place.ext_val rfl ?_
  have := z.2.2
  show min z.2.1 _ = z.2.1
  omega

/-- The gap at the tail of the short edge seen from the new lake. -/
def acrossGap (e : {d // E d = true}) : Place P.count :=
  ⟨truncEquiv E (.across e), 0⟩

/-- The gap at the tail of the short edge seen from the old lake. -/
def backGap (e : {d // E d = true}) : Place P.count :=
  ⟨truncEquiv E (.back e), 0⟩

/-- The short edge in the new lake lies over the tail of its truncated dart. -/
theorem untruncGap_acrossGap (e : {d // E d = true}) :
    P.untruncGap (P.acrossGap e) = ⟨e.1, 0⟩ := by
  have h : (truncEquiv E).symm (P.acrossGap e).1 = .across e := symm_apply_apply _ _
  rw [untruncGap, h]

/-- The short edge in the old lake lies over the tail of the lake dart there. -/
theorem untruncGap_backGap (e : {d // E d = true}) :
    P.untruncGap (P.backGap e) = ⟨C.rot (C.rot e.1), 0⟩ := by
  have h : (truncEquiv E).symm (P.backGap e).1 = .back e := symm_apply_apply _ _
  rw [untruncGap, h]

/-- A truncated dart seen across is on its long side. -/
theorem fst_flipGap_truncPlace {z : Place P.untruncCount} (h : E z.1 = true) :
    (P.flipGap (P.truncPlace z)).1 = truncEquiv E (.side ⟨z.1, h⟩) := by
  rw [fst_flipGap]
  refine (truncate_flip hE (.old z.1)).trans ?_
  simp only [truncFlip, dif_pos h]
  rfl

/-- A gap of a long side lies over the gap across it. -/
theorem untruncGap_flipGap {z : Place P.untruncCount} (h : E z.1 = true) :
    P.untruncGap (P.flipGap (P.truncPlace z)) = z := by
  have h' : (truncEquiv E).symm (P.flipGap (P.truncPlace z)).1 = .side ⟨z.1, h⟩ := by
    rw [fst_flipGap_truncPlace P h]; exact symm_apply_apply _ _
  rw [untruncGap, h']
  refine Place.ext_val rfl ?_
  have := z.2.2
  show P.untruncCount z.1 - (P.untruncCount z.1 - z.2.1) = z.2.1
  omega

/-- The flipped short edge. -/
theorem flipGap_acrossGap (hacross : ∀ e, P.count (truncEquiv E (.across e)) = 0)
    (e : {d // E d = true}) : P.flipGap (P.acrossGap e) = P.backGap e := by
  refine Place.ext_val (truncate_flip hE (.across e)) ?_
  show P.count (truncEquiv E (.across e)) - 0 = 0
  rw [hacross]

variable {P}

namespace IsStraight

variable (hs : P.IsStraight hE)
include hs

/-- Old gaps seen across edges that stay. -/
theorem flipGap_truncPlace {z : Place hs.untruncate.count} (h : ¬ E z.1 = true) :
    P.flipGap (P.truncPlace z) = P.truncPlace (hs.untruncate.flipGap z) := by
  refine Place.ext_val ?_ rfl
  rw [fst_flipGap]
  refine (truncate_flip hE (.old z.1)).trans ?_
  simp only [truncFlip, dif_neg h]
  rfl

/-- Old gaps seen from glued regions. -/
theorem glueGap_truncPlace (z : Place hs.untruncate.count) :
    P.glueGap (P.truncPlace z) = P.truncPlace (hs.untruncate.glueGap z) :=
  Place.ext_val (truncate_glue hE (.old z.1)) rfl

/-- Every gap is old, on a long side or on a short edge. -/
theorem place_cases (x : Place P.count) :
    (∃ z, x = P.truncPlace z) ∨ (∃ z, E z.1 = true ∧ x = P.flipGap (P.truncPlace z)) ∨
      (∃ e, x = P.acrossGap e) ∨ ∃ e, x = P.backGap e := by
  obtain ⟨u, hu⟩ := (truncEquiv E).surjective x.1
  have hx := x.2.2.trans_eq (congrArg (fun d => P.count d + 1) hu.symm)
  rcases u with d | e | e | e
  · exact Or.inl ⟨⟨d, ⟨x.2.1, hx⟩⟩, Place.ext_val hu.symm rfl⟩
  · rw [Pattern.count_side e] at hx
    refine Or.inr (Or.inl ⟨⟨e.1, ⟨P.untruncCount e.1 - x.2.1, by omega⟩⟩, e.2, ?_⟩)
    refine Place.ext_val ((fst_flipGap_truncPlace P (z := ⟨e.1, _⟩) e.2).trans hu).symm ?_
    show x.2.1 = P.count (truncEquiv E (.old e.1)) - (P.untruncCount e.1 - x.2.1)
    rw [untruncCount]
    omega
  · rw [hs.count_across] at hx
    exact Or.inr (Or.inr (Or.inl ⟨e, Place.ext_val hu.symm (Nat.lt_one_iff.1 hx)⟩))
  · rw [hs.count_back] at hx
    exact Or.inr (Or.inr (Or.inr ⟨e, Place.ext_val hu.symm (Nat.lt_one_iff.1 hx)⟩))

/-- The short edge in the old lake is flipped to that in the new one. -/
theorem flipGap_backGap (e : {d // E d = true}) : P.flipGap (P.backGap e) = P.acrossGap e := by
  rw [← P.flipGap_acrossGap hs.count_across, flipGap_flipGap]

end IsStraight

end Pattern

namespace IsOpenedStage

variable (hC : C.IsOpenedStage) (hE : C.IsTruncatable C.openBridge)
  (hend : ∀ d, C.openBridge (C.glue d) = true → C.kind (C.flip d) ≠ .glued →
    C.kind (C.rot (C.rot d)) ≠ .glued ∧ C.kind (C.rot (C.next d)) ≠ .glued)
  {R : C.Pattern} {col : Place R.count → Bool} (hcol : R.IsColouring col)
include hC hE hend hcol

/-- **At the tail of an opened bridge both gaps have one colour.** -/
theorem apply_bridge_tail {e : Fin C.size} (he : C.openBridge e = true) :
    col ⟨e, 0⟩ = col ⟨C.rot (C.rot e), 0⟩ := by
  have hflip : ∀ z, col (R.flipGap z) = col z := fun z =>
    (hcol.segment z _ (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm
  have hglue : ∀ z : Place R.count, C.kind z.1 = .glued → col (R.glueGap z) = col z := fun z hz =>
    (hcol.segment z _ (Relation.EqvGen.rel _ _ (Or.inr ⟨(C.glue_ne_iff _).2 hz, rfl⟩))).symm
  have turn : ∀ d, C.kind (C.flip d) = .lake →
      col ⟨d, 0⟩ = col ⟨C.rot d, 0⟩ := fun d hd => by
    rw [← hflip]
    refine Eq.trans ?_ ((hcol.corner (C.flip d) hd).symm.trans
      (congrArg col (Place.ext_val (C.next_flip d) rfl)))
    exact congrArg col (Place.ext_val rfl (by
      simp [Pattern.flipGap, Pattern.reverseGap, R.count_flip]))
  obtain ⟨r, hr⟩ := hE.exists_rank
  induction h : r e using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    set g := C.glue e with hg
    have hek : C.kind e = .glued := hE.kind e he
    have hgk : C.kind g = .glued := (C.kind_glue e).trans hek
    -- both gaps go on to the bridge or lake dart after this one
    have h₁ : col ⟨e, 0⟩ = col ⟨C.flip g, 0⟩ := by
      rw [← hglue ⟨e, 0⟩ hek, ← hflip]
      refine congrArg col (Place.ext_val rfl ?_)
      simp [Pattern.flipGap, Pattern.glueGap, Pattern.reverseGap, R.count_glue, hg]
    have h₂ : col ⟨C.rot (C.rot e), 0⟩ = col ⟨C.rot (C.flip g), 0⟩ := by
      set u := C.flip (C.rot (C.rot e)) with hu
      have hnu : C.next u = e := by rw [hu, C.next_flip, C.rot_rot_rot]
      have huk : C.kind u = .glued := by rw [← C.kind_next u, ← next_apply, hnu, hek]
      have hgu : C.glue u = C.rot (C.flip g) := by
        rw [← C.next_glue_next u huk, ← next_apply, ← next_apply, hnu]
        rfl
      rw [← hflip, ← hglue _ (show C.kind (R.flipGap ⟨C.rot (C.rot e), 0⟩).1 = .glued from huk)]
      refine congrArg col (Place.ext_val hgu ?_)
      simp [Pattern.flipGap, Pattern.glueGap, Pattern.reverseGap, R.count_flip, R.count_glue]
    rw [h₁, h₂]
    rcases hC.openBridge_glue_or hE he with hb | hb
    · have hσ : C.openBridge (C.flip g) = true := (hE.flip _).trans hb
      rw [ih _ (h ▸ hr e he hb) hσ rfl]
      refine (turn _ ?_).symm
      rw [← kind_rot]
      exact hC.kind_third _ hσ
    · obtain ⟨-, hx₂⟩ := hend g (by rwa [hg, C.glue_glue]) (by rw [hb]; decide)
      rw [next_apply] at hx₂
      set x := C.flip g
      have hl : C.kind (C.rot (C.rot x)) = .lake := by
        cases hk : C.kind (C.rot (C.rot x)) with
        | glued => exact absurd hk hx₂
        | lake => rfl
        | cap =>
          have hw : C.kind (C.flip (C.rot (C.rot x))) = .lake := by
            rw [← kind_rot, C.rot_rot_rot]; exact hb
          have := hC.separateSeams _ hw
          rw [C.flip_flip] at this
          exact absurd hk this
      rw [turn (C.rot x) (by rw [← kind_rot]; exact hl),
        turn (C.rot (C.rot x)) (by rw [← kind_rot, C.rot_rot_rot]; exact hb), C.rot_rot_rot]

omit hend in
/-- The colour changes at the points of opened bridges. -/
theorem apply_point_of_openBridge {p : Point R.count} (hp : C.openBridge p.1 = true) :
    col p.place = !col (R.gapBefore p) := by
  let good : Point R.count → Prop := fun q => col q.place = !col (R.gapBefore q)
  obtain ⟨x, hx, hk⟩ := hC.exists_lake_of_openBridge hE hp
  obtain ⟨q, hq, hpq⟩ := R.exists_point_of_edge hx p rfl
  have hflip : ∀ z, col (R.flipGap z) = col z := fun z =>
    (hcol.segment z _ (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm
  have hglue : ∀ z : Place R.count, C.kind z.1 = .glued → col (R.glueGap z) = col z := fun z hz =>
    (hcol.segment z _ (Relation.EqvGen.rel _ _ (Or.inr ⟨(C.glue_ne_iff _).2 hz, rfl⟩))).symm
  have swap : ∀ {a b : Bool}, (a = !b) = (b = !a) := fun {a b} =>
    propext (by cases a <;> cases b <;> simp)
  have hinv : circleSetoid R.flipPoint R.gluePoint ≤ Setoid.ker good := by
    refine circleSetoid_le (fun q => ?_) fun q => ?_
    · show good q = good (R.flipPoint q)
      have e := R.flipGap_gapBefore (R.flipPoint q)
      rw [R.flipPoint_flipPoint] at e
      simp only [good]
      rw [← R.flipGap_gapBefore q, hflip, ← hflip (R.gapBefore (R.flipPoint q)), e]
      exact swap
    · show good q = good (R.gluePoint q)
      by_cases hk : C.kind q.1 = .glued
      · have hk' : C.kind (R.gluePoint q).1 = .glued := by
          rw [Pattern.fst_gluePoint, C.kind_glue, hk]
        have e := R.glueGap_gapBefore hk'
        rw [R.gluePoint_gluePoint] at e
        simp only [good]
        rw [← R.glueGap_gapBefore hk, hglue _ hk, ← e, hglue _ hk']
        exact swap
      · rw [R.gluePoint_eq_self hk]
  exact (show good p = good q from hinv hpq).mpr (hcol.point q (hq ▸ hk))

end IsOpenedStage

namespace IsOpenedStage

variable (hC : C.IsOpenedStage) {hE : C.IsTruncatable C.openBridge}
  (hend : ∀ d, C.openBridge (C.glue d) = true → C.kind (C.flip d) ≠ .glued →
    C.kind (C.rot (C.rot d)) ≠ .glued ∧ C.kind (C.rot (C.next d)) ≠ .glued)
  {P : (C.truncateSeamed hE).Pattern} (hs : P.IsStraight hE)
  {col : Place hs.untruncate.count → Bool} (hcol : hs.untruncate.IsColouring col)
include hC hend hcol

/-- **A colouring gives one after truncation.** -/
theorem isColouring_untruncGap : P.IsColouring fun x => col (P.untruncGap x) := by
  have hflip : ∀ z, col (hs.untruncate.flipGap z) = col z := fun z =>
    (hcol.segment z _ (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm
  have hk : ∀ u, (C.truncateSeamed hE).kind (truncEquiv C.openBridge u) = truncKind u :=
    fun u => truncate_kind hE u
  have hne : ∀ d, C.kind d ≠ .glued → ¬ C.openBridge d = true := fun d hd h => hd (hE.kind d h)
  refine Pattern.isColouring_of_steps (fun x y h => ?_) (fun d hd => ?_) fun p hp => ?_
  · refine (Setoid.eqvGen_le (s := Setoid.ker fun x => col (P.untruncGap x)) (fun x y hxy => ?_)
      h :)
    show col (P.untruncGap x) = col (P.untruncGap y)
    rcases hxy with rfl | ⟨hg, rfl⟩
    · show _ = col (P.untruncGap (P.flipGap x))
      rcases hs.place_cases x with ⟨z, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
      · by_cases hz : C.openBridge z.1 = true
        · rw [P.untruncGap_flipGap hz, P.untruncGap_truncPlace]
        · rw [hs.flipGap_truncPlace hz, P.untruncGap_truncPlace, P.untruncGap_truncPlace, hflip]
      · rw [P.untruncGap_flipGap hz, P.flipGap_flipGap, P.untruncGap_truncPlace]
      · rw [P.flipGap_acrossGap hs.count_across, P.untruncGap_acrossGap, P.untruncGap_backGap]
        exact hC.apply_bridge_tail hE hend hcol e.2
      · rw [hs.flipGap_backGap, P.untruncGap_acrossGap, P.untruncGap_backGap]
        exact (hC.apply_bridge_tail hE hend hcol e.2).symm
    · show _ = col (P.untruncGap (P.glueGap x))
      have hkx := ((C.truncateSeamed hE).glue_ne_iff x.1).1 hg
      rcases hs.place_cases x with ⟨z, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
      · rw [hs.glueGap_truncPlace, P.untruncGap_truncPlace, P.untruncGap_truncPlace]
        exact hcol.segment _ _ (Relation.EqvGen.rel _ _ (Or.inr
          ⟨(C.glue_ne_iff _).2 ((hk (.old z.1)).symm.trans hkx), rfl⟩))
      · rw [P.fst_flipGap_truncPlace hz, hk] at hkx
        simp [truncKind] at hkx
      · rw [Pattern.acrossGap, hk] at hkx
        simp [truncKind] at hkx
      · rw [Pattern.backGap, hk] at hkx
        simp [truncKind, hE.third e.1 e.2] at hkx
  · obtain ⟨u, rfl⟩ := (truncEquiv C.openBridge).surjective d
    rw [hk] at hd
    have hn : (C.truncateSeamed hE).next (truncEquiv C.openBridge u) =
        truncEquiv C.openBridge (truncNext hE u) := truncate_next hE u
    rcases u with x | e | e | e
    · have hlast : (⟨truncEquiv C.openBridge (.old x), Fin.last _⟩ : Place P.count) =
          P.truncPlace ⟨x, Fin.last _⟩ := rfl
      rw [hlast, P.untruncGap_truncPlace, ← hcol.corner x hd]
      by_cases h : C.openBridge (C.rot (C.next x)) = true
      · rw [show (⟨(C.truncateSeamed hE).next (truncEquiv _ (.old x)), 0⟩ : Place P.count) =
          P.backGap ⟨_, h⟩ from Place.ext_val (by rw [hn, truncNext, dif_pos h]; rfl) rfl,
          P.untruncGap_backGap]
        exact congrArg col (Place.ext_val (C.rot_rot_rot _) rfl)
      · rw [show (⟨(C.truncateSeamed hE).next (truncEquiv _ (.old x)), 0⟩ : Place P.count) =
          P.truncPlace ⟨C.next x, 0⟩ from Place.ext_val (by rw [hn, truncNext, dif_neg h]; rfl) rfl,
          P.untruncGap_truncPlace]
    · rw [show (⟨(C.truncateSeamed hE).next (truncEquiv _ (.side e)), 0⟩ : Place P.count) =
        P.acrossGap e from Place.ext_val hn rfl, P.untruncGap_acrossGap,
        show (⟨truncEquiv C.openBridge (.side e), Fin.last _⟩ : Place P.count) =
          P.flipGap (P.truncPlace ⟨e.1, 0⟩) from
          Place.ext_val (P.fst_flipGap_truncPlace (z := ⟨e.1, 0⟩) e.2).symm
            (Pattern.count_side e), P.untruncGap_flipGap (z := ⟨e.1, 0⟩) e.2]
    · have hz : C.openBridge (C.flip e.1) = true := (hE.flip _).trans e.2
      rw [show (⟨(C.truncateSeamed hE).next (truncEquiv _ (.across e)), 0⟩ : Place P.count) =
        P.flipGap (P.truncPlace ⟨C.flip e.1, Fin.last _⟩) from
          Place.ext_val (hn.trans (P.fst_flipGap_truncPlace (z := ⟨C.flip e.1, _⟩) hz).symm)
            (Nat.sub_self _).symm,
        show (⟨truncEquiv C.openBridge (.across e), Fin.last _⟩ : Place P.count) =
          P.acrossGap e from Place.ext_val rfl (hs.count_across e),
        P.untruncGap_flipGap (z := ⟨C.flip e.1, _⟩) hz, P.untruncGap_acrossGap, ← hflip]
      exact congrArg col (Place.ext_val (C.flip_flip _) (Nat.sub_self _))
    · rw [show (⟨(C.truncateSeamed hE).next (truncEquiv _ (.back e)), 0⟩ : Place P.count) =
        P.truncPlace ⟨C.rot (C.rot e.1), 0⟩ from Place.ext_val hn rfl,
        show (⟨truncEquiv C.openBridge (.back e), Fin.last _⟩ : Place P.count) =
          P.backGap e from Place.ext_val rfl (hs.count_back e),
        P.untruncGap_truncPlace, P.untruncGap_backGap]
  · obtain ⟨q, rfl | ⟨hq, rfl⟩⟩ := hs.exists_truncPoint p
    · rw [show P.gapBefore (P.truncPoint q) = P.truncPlace (hs.untruncate.gapBefore q) from rfl,
        P.place_truncPoint, P.untruncGap_truncPlace, P.untruncGap_truncPlace]
      exact hcol.point q ((hk (.old q.1)).symm.trans hp)
    · have e₁ : (P.flipPoint (P.truncPoint q)).place =
          P.flipGap (P.truncPlace (hs.untruncate.gapBefore q)) :=
        (P.flipGap_gapBefore (P.truncPoint q)).symm
      have e₂ : P.gapBefore (P.flipPoint (P.truncPoint q)) = P.flipGap (P.truncPlace q.place) := by
        have h := P.flipGap_gapBefore (P.flipPoint (P.truncPoint q))
        rw [P.flipPoint_flipPoint] at h
        rw [← P.place_truncPoint, ← h, P.flipGap_flipGap]
      rw [e₁, e₂, P.untruncGap_flipGap (z := hs.untruncate.gapBefore q) hq,
        P.untruncGap_flipGap (z := q.place) hq,
        hC.apply_point_of_openBridge hE hcol hq, Bool.not_not]

end IsOpenedStage

end NormalSurfaces.Knottedness.PatternedComplex
