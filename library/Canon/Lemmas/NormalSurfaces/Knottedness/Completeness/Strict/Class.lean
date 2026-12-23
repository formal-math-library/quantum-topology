/-
A cut that keeps the measure is along a surface of zero class.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.Children
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.Height
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.Offsets
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.PieceRank
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariants

/-!
# Surfaces that keep the measure have zero class

When a cut keeps the potential, core bridge darts on one edge of the cut complex come from such
darts of the complex, and from different ones.  When no pair of them is lost either, the height of
the child of each core cell extends over the plates: round a bridge of a plate the two receiving
cells have their children at one place.  When the other prisms with two counted regions have main
children that are glued through these regions, the heights of the children extend further over the
prisms with fewer, and account for the jumps of the level, so the class of the surface is zero.

## Main definitions

* `PatternedComplex.Pattern.childHeight`, `PatternedComplex.Pattern.receivedHeight`,
  `PatternedComplex.Pattern.HasMainChildren`.

## Main results

* `PatternedComplex.Pattern.KeepsPotential.bridgePairs_cut_le`.
* `PatternedComplex.Pattern.KeepsPotential.isNull_signedCount`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

variable {C : PatternedComplex}

namespace Pattern

variable (P : C.Pattern) (t : Point P.count → Bool) (h : Fin C.size → ℤ)

/-- The height of the child in the core of the cell of a dart. -/
noncomputable def childHeight (d : Fin C.size) : ℤ :=
  if hd : ∃ u, P.IsCoreChild d u then P.cutHeight t h hd.choose else 0

/-- The height that a glued dart of a plate receives from the child beyond it. -/
noncomputable def receivedHeight (d : Fin C.size) : ℤ :=
  C.levelJump h d - P.childHeight t h (C.glue d)

/-- The cells in `A` have main children: in the core those there, and between two cells of `A`
the main children are glued through each glued region. -/
structure HasMainChildren (A : Fin C.size → Prop) (main : Fin C.size → P.CutDart) : Prop where
  /-- Each core cell is among them. -/
  core : ∀ d, C.IsCore d → A d
  /-- The main child of a core cell is its child there. -/
  isCore_main : ∀ d, C.IsCore d → (C.cut P).IsCore (cutEquiv P (main d))
  /-- The set consists of cells. -/
  congr : ∀ d e, C.cellSetoid d e → A d → A e
  /-- The main child is a child. -/
  origin : ∀ d, A d → C.cellSetoid d (P.origin (main d))
  /-- A cell has one main child. -/
  sameCutCell : ∀ d e, A d → C.cellSetoid d e → P.SameCutCell (main d) (main e)
  /-- The main children are glued through each glued region between them. -/
  glued : ∀ x, C.kind x = .glued → A x → A (C.glue x) → ¬ (C.IsCore x ∧ C.IsCore (C.glue x)) →
    ∃ w, P.SameCutCell (main x) w ∧ P.cutKind w = .glued ∧ C.SameRegion (P.origin w) x ∧
      P.SameCutCell (main (C.glue x)) (P.cutGlue w)

variable {P t h}

/-- A bridge of the cut complex is a segment of a bridge. -/
theorem exists_seg_of_isBridge {e : Fin (C.cut P).size} (he : (C.cut P).IsBridge e) :
    ∃ x : Place P.count, e = cutEquiv P (.seg x) ∧ C.IsBridge x.1 := by
  obtain ⟨w, rfl⟩ := (cutEquiv P).surjective e
  obtain ⟨h₁, h₂⟩ := he
  rw [cut_kind] at h₁
  rw [cut_flip, cut_kind] at h₂
  rcases w with x | q | q
  · exact ⟨x, rfl, h₁, h₂⟩
  · cases h₂
  · cases h₁

/-- Segments of one edge of the cut complex are on one edge of the complex. -/
theorem circleSetoid_of_seg {x y : Place P.count}
    (hxy : circleSetoid (C.cut P).flip (C.cut P).glue (cutEquiv P (.seg x)) (cutEquiv P (.seg y))) :
    circleSetoid C.flip C.glue x.1 y.1 := by
  let f : P.CutDart → Option (Quotient (circleSetoid C.flip C.glue)) := fun w =>
    match w with
    | .seg x => some (Quotient.mk _ x.1)
    | _ => none
  have := circleSetoid_le (r := Setoid.ker fun e => f ((cutEquiv P).symm e)) (fun e => ?_)
    (fun e => ?_) hxy
  · simp only [Setoid.ker_def, Equiv.symm_apply_apply, f, Option.some.injEq] at this
    exact Quotient.exact this
  all_goals
    obtain ⟨w, rfl⟩ := (cutEquiv P).surjective e
    rw [Setoid.ker_def]
    simp only [cut_flip, cut_glue, Equiv.symm_apply_apply]
  · rcases w with x | q | q
    · exact congrArg some (Quotient.sound (circleSetoid_left C.flip C.glue x.1))
    · rfl
    · rfl
  · rcases w with x | q | q
    · simp only [cutGlue]
      split_ifs
      · exact congrArg some (Quotient.sound (circleSetoid_right C.flip C.glue x.1))
      · rfl
    · simp only [cutGlue]
      split_ifs <;> rfl
    · rfl

/-- **Segments of one dart on one edge of the cut complex have one height.** -/
theorem IsCoorientation.signedHeight_eq_of_seg (ht : P.IsCoorientation t) (hh : C.IsLevel h)
    (hn : ∀ d, h (C.next d) = h d + P.signedCount t d) {x y : Place P.count} (hd : x.1 = y.1)
    (hxy : circleSetoid (C.cut P).flip (C.cut P).glue (cutEquiv P (.seg x)) (cutEquiv P (.seg y))) :
    P.signedHeight t h x = P.signedHeight t h y := by
  -- twice the height above the tail less the height of the edge is kept along the edge
  let f : P.CutDart → Option ℤ := fun w =>
    match w with
    | .seg x => some (2 * (P.signedHeight t h x - h x.1) - P.signedCount t x.1)
    | _ => none
  have := circleSetoid_le (r := Setoid.ker fun e => f ((cutEquiv P).symm e)) (fun e => ?_)
    (fun e => ?_) hxy
  · simp only [Setoid.ker_def, Equiv.symm_apply_apply, f, Option.some.injEq, hd] at this
    omega
  all_goals
    obtain ⟨w, rfl⟩ := (cutEquiv P).surjective e
    rw [Setoid.ker_def]
    simp only [cut_flip, cut_glue, Equiv.symm_apply_apply]
  · rcases w with x | q | q
    · simp only [f, cutFlip]
      rw [ht.signedHeight_flip hh hn (x := x)
        (y := ⟨C.flip x.1, ⟨P.count x.1 - x.2.1, by rw [P.count_flip]; omega⟩⟩) rfl rfl,
        hh.apply_flip, hn, ht.signedCount_flip]
      exact congrArg some (by ring)
    · rfl
    · rfl
  · rcases w with x | q | q
    · simp only [f, cutGlue]
      split_ifs with hk
      · simp only
        rw [ht.signedHeight_glue hn (x := x)
          (y := ⟨C.glue x.1, ⟨P.count x.1 - x.2.1, by rw [P.count_glue]; omega⟩⟩) hk rfl rfl,
          ht.isCocycle.glue _ hk]
        have := hn (C.glue x.1)
        rw [ht.isCocycle.glue _ hk] at this
        rw [levelJump_of_glued hk, this]
        exact congrArg some (by ring)
      · rfl
    · simp only [f, cutGlue]
      split_ifs <;> rfl
    · rfl

namespace KeepsPotential

variable (hP : P.KeepsPotential)
include hP

/-- A core bridge of the cut complex tells its old dart. -/
theorem eq_of_origin_eq {e e' : Fin (C.cut P).size} (he : e ∈ (C.cut P).coreBridges)
    (he' : e' ∈ (C.cut P).coreBridges)
    (h : P.origin ((cutEquiv P).symm e) = P.origin ((cutEquiv P).symm e')) : e = e' := by
  obtain ⟨hc, hb⟩ := mem_coreBridges.1 he
  obtain ⟨hc', hb'⟩ := mem_coreBridges.1 he'
  obtain ⟨x, rfl, -⟩ := exists_seg_of_isBridge hb
  obtain ⟨y, rfl, -⟩ := exists_seg_of_isBridge hb'
  simp only [Equiv.symm_apply_apply] at h
  exact congrArg (fun z => cutEquiv P (CutDart.seg z)) (hP.normal.eq_of_sameCutCell_seg hP.spherical
    (hP.sameCutCell_of_isCoreChild (d := x.1) ⟨hc, Setoid.refl' _ _⟩
      ⟨hc', h ▸ Setoid.refl' _ _⟩) h)

/-- A pair of the cut complex comes from a pair. -/
theorem map_mem_edgePairs {p : Fin (C.cut P).size × Fin (C.cut P).size}
    (hp : p ∈ (C.cut P).edgePairs) :
    (P.origin ((cutEquiv P).symm p.1), P.origin ((cutEquiv P).symm p.2)) ∈ C.edgePairs := by
  obtain ⟨⟨hc, hb⟩, ⟨hc', hb'⟩, hxy⟩ := mem_edgePairs.1 hp
  obtain ⟨x, hx, hxb⟩ := exists_seg_of_isBridge hb
  obtain ⟨y, hy, hyb⟩ := exists_seg_of_isBridge hb'
  rw [hx] at hc hxy
  rw [hy] at hc' hxy
  simp only [hx, hy, Equiv.symm_apply_apply]
  exact mem_edgePairs.2 ⟨⟨hP.normal.isCore_origin hP.spherical hP.capped hP.bridgeless hc, hxb⟩,
    ⟨hP.normal.isCore_origin hP.spherical hP.capped hP.bridgeless hc', hyb⟩,
    circleSetoid_of_seg hxy⟩

/-- Different pairs of the cut complex come from different pairs. -/
theorem injOn_edgePairs : Set.InjOn
    (fun p : Fin (C.cut P).size × Fin (C.cut P).size =>
      (P.origin ((cutEquiv P).symm p.1), P.origin ((cutEquiv P).symm p.2)))
    ↑(C.cut P).edgePairs := fun p hp p' hp' e => by
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hp).1
  obtain ⟨hp₁', hp₂'⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hp').1
  simp only [Prod.mk.injEq] at e
  exact Prod.ext (hP.eq_of_origin_eq hp₁ hp₁' e.1) (hP.eq_of_origin_eq hp₂ hp₂' e.2)

/-- **Cutting that keeps the potential makes no more pairs.** -/
theorem bridgePairs_cut_le : (C.cut P).bridgePairs ≤ C.bridgePairs :=
  Finset.card_le_card_of_injOn _ (fun _ hp => hP.map_mem_edgePairs hp) hP.injOn_edgePairs

variable (ht : P.IsCoorientation t) (hh : C.IsLevel h)
  (hn : ∀ d, h (C.next d) = h d + P.signedCount t d)
include ht hh hn

/-- The child height is that of any child. -/
theorem childHeight_eq {d : Fin C.size} {u : P.CutDart} (hu : P.IsCoreChild d u) :
    P.childHeight t h d = P.cutHeight t h u := by
  have hex : ∃ u, P.IsCoreChild d u := ⟨u, hu⟩
  rw [childHeight, dif_pos hex]
  exact ht.cutHeight_eq_of_sameCutCell hh hn (hP.sameCutCell_of_isCoreChild hex.choose_spec hu)

/-- The child height belongs to the cell. -/
theorem childHeight_congr {d e : Fin C.size} (hde : C.cellSetoid d e) (hd : C.IsCore d) :
    P.childHeight t h e = P.childHeight t h d := by
  obtain ⟨u, hu, -⟩ := hP.exists_child hd
  rw [hP.childHeight_eq ht hh hn hu,
    hP.childHeight_eq ht hh hn (d := e) ⟨hu.1, Setoid.trans' _ (Setoid.symm' _ hde) hu.2⟩]

variable (hsteady : C.HasSteadyBridges) (hpairs : (C.cut P).bridgePairs = C.bridgePairs)

include hsteady hpairs in
/-- **Round a bridge of a plate the receiving children are at one place.** -/
theorem receivedHeight_flip {v : Fin C.size} (hv : C.IsPlatedCell v) (hk : C.kind v = .glued)
    (hk' : C.kind (C.flip v) = .glued) :
    P.receivedHeight t h (C.flip v) = P.receivedHeight t h v := by
  have hbridge : ∀ w, C.kind w = .glued → C.kind (C.flip w) = .glued → C.IsBridge (C.glue w) :=
    fun w hw hw' => ⟨(C.kind_glue w).trans hw, (hsteady w hw).trans hw'⟩
  have hab : (C.glue v, C.glue (C.flip v)) ∈ C.edgePairs := mem_edgePairs.2
    ⟨⟨hv.glue_core v (Setoid.refl' _ v) hk, hbridge v hk hk'⟩,
      ⟨hv.glue_core _ (circleSetoid_right C.rot C.flip v) hk',
        hbridge _ hk' (by rwa [C.flip_flip])⟩,
      Setoid.trans' _ (Setoid.symm' _ (circleSetoid_right C.flip C.glue v))
        (Setoid.trans' _ (circleSetoid_left C.flip C.glue v) (circleSetoid_right _ _ _))⟩
  obtain ⟨⟨e, e'⟩, hp, heq⟩ := Finset.surj_on_of_inj_on_of_card_le
    (fun p (_ : p ∈ (C.cut P).edgePairs) =>
      (P.origin ((cutEquiv P).symm p.1), P.origin ((cutEquiv P).symm p.2)))
    (fun _ hp => hP.map_mem_edgePairs hp) (fun a b ha hb => hP.injOn_edgePairs ha hb)
    hpairs.ge _ hab
  obtain ⟨⟨hc, hb⟩, ⟨hc', hb'⟩, hxy⟩ := mem_edgePairs.1 hp
  obtain ⟨x, rfl, -⟩ := exists_seg_of_isBridge hb
  obtain ⟨y, rfl, -⟩ := exists_seg_of_isBridge hb'
  simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at heq
  obtain ⟨hx : C.glue v = x.1, hy : C.glue (C.flip v) = y.1⟩ := heq
  -- the segments in the plate and their places on the dart
  have hcx : P.count x.1 = P.count v := by rw [← hx, P.count_glue]
  have hcy : P.count y.1 = P.count v := by rw [← hy, P.count_glue, P.count_flip]
  let x' : Place P.count := ⟨v, ⟨P.count v - x.2.1, by omega⟩⟩
  let y₁ : Place P.count := ⟨C.flip v, ⟨P.count v - y.2.1, by rw [P.count_flip]; omega⟩⟩
  let y' : Place P.count := ⟨v, ⟨P.count v - y₁.2.1, by omega⟩⟩
  have hgx : P.cutGlue (.seg x) = .seg x' := by
    rw [cutGlue, if_pos (by rw [← hx, C.kind_glue, hk])]
    exact congrArg CutDart.seg (Place.ext_val (by simp [x', ← hx, C.glue_glue])
      (by simp [x', hcx]))
  have hgy : P.cutGlue (.seg y) = .seg y₁ := by
    rw [cutGlue, if_pos (by rw [← hy, C.kind_glue, hk'])]
    exact congrArg CutDart.seg (Place.ext_val (by simp [y₁, ← hy, C.glue_glue])
      (by simp [y₁, hcy]))
  have hfy : P.cutFlip (.seg y₁) = .seg y' :=
    congrArg CutDart.seg (Place.ext_val (by simp [y', y₁, C.flip_flip])
      (by simp [y', y₁, P.count_flip]))
  have hclass : circleSetoid (C.cut P).flip (C.cut P).glue (cutEquiv P (.seg x'))
      (cutEquiv P (.seg y')) := by
    rw [← hgx, ← hfy, ← hgy, ← cut_glue, ← cut_flip, ← cut_glue]
    exact Setoid.trans' _ (Setoid.symm' _ (circleSetoid_right _ _ _))
      (Setoid.trans' _ hxy (Setoid.trans' _ (circleSetoid_right _ _ _) (circleSetoid_left _ _ _)))
  have hpos := ht.signedHeight_eq_of_seg hh hn (x := x') (y := y') rfl hclass
  have hflip := ht.signedHeight_flip hh hn (x := y₁) (y := y')
    (by simp [y', y₁, C.flip_flip]) (by simp [y', y₁, P.count_flip])
  have h₁ := ht.signedHeight_glue hn (x := x') (y := x) hk hx.symm
    (by simp only [x']; omega)
  have h₂ := ht.signedHeight_glue hn (x := y₁) (y := y) hk' hy.symm
    (by simp only [y₁, P.count_flip]; omega)
  have hH₁ := hP.childHeight_eq ht hh hn (d := C.glue v) (u := .seg x) ⟨hc, hx ▸ Setoid.refl' _ _⟩
  have hH₂ := hP.childHeight_eq ht hh hn (d := C.glue (C.flip v)) (u := .seg y)
    ⟨hc', hy ▸ Setoid.refl' _ _⟩
  simp only [receivedHeight, hH₁, hH₂, cutHeight, h₁, h₂]
  rw [hpos, hflip]
  ring

include hsteady hpairs in
/-- Along the glued sides of a plate the received height is one. -/
theorem receivedHeight_eq {d e : Fin C.size} (hd : C.IsPlatedCell d) (hkd : C.kind d = .glued)
    (hke : C.kind e = .glued) (hde : C.cellSetoid d e) :
    P.receivedHeight t h e = P.receivedHeight t h d := by
  suffices key : ∀ a b, Relation.EqvGen C.GluedStep a b → C.cellSetoid a b ∧
      (C.IsPlatedCell a → P.receivedHeight t h b = P.receivedHeight t h a) from
    (key d e (hd.linked d e (Setoid.refl' _ d) hde hkd hke)).2 hd
  intro a b hab
  induction hab with
  | rel a b hab =>
    obtain ⟨hka, hkb, rfl | rfl⟩ := hab
    · refine ⟨cellSetoid_of_sameRegion (Perm.SameCycle.refl C.next a).apply_right, fun ha => ?_⟩
      simp only [receivedHeight, hh.jump_next a hka]
      rw [hP.childHeight_congr ht hh hn
        (cellSetoid_glue_of_sameRegion hka (Perm.SameCycle.refl C.next a).apply_right)
        (ha.glue_core a (Setoid.refl' _ a) hka)]
    · exact ⟨circleSetoid_right C.rot C.flip a, fun ha =>
        hP.receivedHeight_flip ht hh hn hsteady hpairs ha hka hkb⟩
  | refl a => exact ⟨Setoid.refl' _ _, fun _ => rfl⟩
  | symm a b _ ih =>
    exact ⟨Setoid.symm' _ ih.1, fun hb => (ih.2 (hb.congr (Setoid.symm' _ ih.1))).symm⟩
  | trans a b c _ _ ih ih' =>
    exact ⟨Setoid.trans' _ ih.1 ih'.1, fun ha => (ih'.2 (ha.congr ih.1)).trans (ih.2 ha)⟩

variable {A : Fin C.size → Prop} {main : Fin C.size → P.CutDart}

include hsteady hpairs in
/-- **The heights of main children extend over the plates** as values that account for the jumps
of the level. -/
theorem exists_isPartialPotential (hM : P.HasMainChildren A main) :
    ∃ φ, IsPartialPotential h (fun d => A d ∨ C.IsPlatedCell d) φ := by
  let φ : Fin C.size → ℤ := fun d =>
    if A d then P.cutHeight t h (main d)
    else if hd : ∃ y, C.cellSetoid d y ∧ C.kind y = .glued then -P.receivedHeight t h hd.choose
    else 0
  -- on glued darts of plates the value is the received height
  have hrec : ∀ d, ¬ A d → C.IsPlatedCell d → C.kind d = .glued →
      φ d = -P.receivedHeight t h d := fun d hA hd hk => by
    have hex : ∃ y, C.cellSetoid d y ∧ C.kind y = .glued := ⟨d, Setoid.refl' _ d, hk⟩
    simp only [φ, if_neg hA, dif_pos hex,
      hP.receivedHeight_eq ht hh hn hsteady hpairs hd hk hex.choose_spec.2 hex.choose_spec.1]
  have hmainc : ∀ d, C.IsCore d → P.childHeight t h d = φ d := fun d hd => by
    have hA := hM.core d hd
    simp only [φ, if_pos hA]
    exact hP.childHeight_eq ht hh hn ⟨hM.isCore_main d hd, hM.origin d hA⟩
  refine ⟨φ, fun d e hde hd => ?_, fun x hk hx hg => ?_⟩
  · by_cases hA : A d
    · simp only [φ, if_pos hA, if_pos (hM.congr d e hde hA)]
      exact (ht.cutHeight_eq_of_sameCutCell hh hn (hM.sameCutCell d e hA hde)).symm
    · have hA' : ¬ A e := fun he => hA (hM.congr e d (Setoid.symm' _ hde) he)
      have hd' := hd.resolve_left hA
      by_cases hex : ∃ y, C.cellSetoid d y ∧ C.kind y = .glued
      · have hex' : ∃ y, C.cellSetoid e y ∧ C.kind y = .glued :=
          hex.imp fun y hy => ⟨Setoid.trans' _ (Setoid.symm' _ hde) hy.1, hy.2⟩
        obtain ⟨h₁, h₁'⟩ := hex.choose_spec
        obtain ⟨h₂, h₂'⟩ := hex'.choose_spec
        simp only [φ, if_neg hA, if_neg hA', dif_pos hex, dif_pos hex']
        rw [hP.receivedHeight_eq ht hh hn hsteady hpairs (hd'.congr h₁) h₁' h₂'
          (Setoid.trans' _ (Setoid.symm' _ h₁) (Setoid.trans' _ hde h₂))]
      · have hex' : ¬ ∃ y, C.cellSetoid e y ∧ C.kind y = .glued :=
          fun hex' => hex (hex'.imp fun y hy => ⟨Setoid.trans' _ hde hy.1, hy.2⟩)
        simp only [φ, if_neg hA, if_neg hA', dif_neg hex, dif_neg hex']
  · have hk' : C.kind (C.glue x) = .glued := (C.kind_glue x).trans hk
    by_cases hA : A x
    · by_cases hA' : A (C.glue x)
      · obtain ⟨w, hw, hwk, hwx, hw'⟩ :
            ∃ w, P.SameCutCell (main x) w ∧ P.cutKind w = .glued ∧
              C.SameRegion (P.origin w) x ∧
              P.SameCutCell (main (C.glue x)) (P.cutGlue w) := by
          by_cases hc : C.IsCore x ∧ C.IsCore (C.glue x)
          · exact hP.exists_glued_children hk ⟨hM.isCore_main x hc.1, hM.origin x hA⟩
              ⟨hM.isCore_main _ hc.2, hM.origin _ hA'⟩
          · exact hM.glued x hk hA hA' hc
        simp only [φ, if_pos hA, if_pos hA']
        rw [ht.cutHeight_eq_of_sameCutCell hh hn hw', ht.cutHeight_cutGlue hh hn hwk,
          ← ht.cutHeight_eq_of_sameCutCell hh hn hw,
          levelJump_eq_of_sameRegion hh hk (Perm.SameCycle.symm hwx)]
      · have hg' := hg.resolve_left hA'
        have hc : C.IsCore x := by
          have := hg'.glue_core _ (Setoid.refl' _ _) hk'
          rwa [C.glue_glue] at this
        rw [hrec _ hA' hg' hk', receivedHeight, hh.levelJump_glue, C.glue_glue, hmainc x hc]
        ring
    · have hx' := hx.resolve_left hA
      rw [hrec x hA hx' hk, receivedHeight, hmainc _ (hx'.glue_core x (Setoid.refl' _ x) hk)]
      ring

omit hh hn in
include hsteady hpairs in
/-- **A surface that keeps potential and pairs has zero class** when the prisms beside plates
have main children or at most one counted region. -/
theorem isNull_signedCount (hM : P.HasMainChildren A main)
    (htwo : ∀ d, A d → C.IsCore d ∨ C.HasTwoGluedRegions d)
    (hrest : ∀ d, A d ∨ C.IsPlatedCell d ∨ ∀ a b, C.cellSetoid d a → C.cellSetoid d b →
      C.IsCounted a → C.IsCounted b → C.SameRegion a b) : C.IsNull (P.signedCount t) := by
  obtain ⟨h, hh, hn⟩ := ht.exists_level hP.spherical
  obtain ⟨φ, hφ⟩ := hP.exists_isPartialPotential ht hh hn hsteady hpairs hM
  let T : Fin C.size → Prop := fun d => (A d ∨ C.IsPlatedCell d) ∨ C.HasTwoGluedRegions d
  obtain ⟨ψ, hψ⟩ := hφ.exists_extend hh
    (fun d e hde => Or.imp (hM.congr d e hde) fun hd => hd.congr hde) (T := T)
    (fun d e hde => Or.imp (Or.imp (hM.congr d e hde) fun hd => hd.congr hde)
      fun hd => hd.congr hde)
    fun d e hde hd hTd hkd hke hgd hge => by
      obtain ⟨hA, hp⟩ := not_or.1 hd
      have hcnt : ∀ y, C.cellSetoid d y → C.kind y = .glued → T (C.glue y) → C.IsCounted y := by
        rintro y hy hky ((hg | hg) | hg)
        · exact ⟨hky, htwo _ hg⟩
        · have := hg.glue_core _ (Setoid.refl' _ _) ((C.kind_glue y).trans hky)
          rw [C.glue_glue] at this
          exact absurd (hM.congr y d (Setoid.symm' _ hy) (hM.core y this)) hA
        · exact ⟨hky, Or.inr hg⟩
      exact ((hrest d).resolve_left hA).resolve_left hp d e (Setoid.refl' _ d) hde
        (hcnt d (Setoid.refl' _ d) hkd hgd) (hcnt e hde hke hge)
  obtain ⟨χ, hχ⟩ := hψ.exists_extend hh
    (fun d e hde => Or.imp (Or.imp (hM.congr d e hde) fun hd => hd.congr hde)
      fun hd => hd.congr hde) (T := fun _ => True) (fun _ _ _ _ => trivial)
    fun d e hde hd _ hkd hke _ _ => by
      by_contra hne
      exact hd (Or.inr ⟨d, e, Setoid.refl' _ d, hde, hkd, hke, hne⟩)
  have := (hasZeroClass_iff_isNull hh).1 (hχ.hasZeroClass fun _ => trivial)
  convert this using 1
  funext d
  rw [hn]
  ring

end KeepsPotential

/-- **Halving keeps zero class.** -/
theorem _root_.NormalSurfaces.Knottedness.PatternedComplex.IsNull.of_two_mul
    {w : Fin C.size → ℤ} (hw : C.IsNull fun d => 2 * w d) : C.IsNull w := by
  obtain ⟨g, hg, hgw⟩ := hw
  refine ⟨fun d => g d / 2, fun d e hde => congrArg (· / 2) (hg d e hde), fun d => ?_⟩
  show g (C.next d) / 2 = g d / 2 + w d
  have : g (C.next d) = g d + 2 * w d := hgw d
  omega

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
