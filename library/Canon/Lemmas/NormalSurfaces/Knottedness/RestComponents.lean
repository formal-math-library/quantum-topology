/-
The components of the bundle that are left by a purge.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.RestClasses

/-!
# Product parts of the bundle that are left by a purge

A component of the bundle that is left makes, with the plates glued into it, a product part of the
plated and unglued complex, and its ends are always full. Without plates it has the Euler
characteristic of the component, so the test of its base then reads the Euler characteristic and
the marked verticals only.

## Main results

* `Pattern.mark_unglue_next_seg`: the ends are full at the bundle verticals that are left.
* `Pattern.exists_isProductSet_restComponent`: it is a product part with full ends.
* `Pattern.baseEuler_restComponent`: its Euler characteristic without plates.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Finset StateCircles

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern} {D : (C.cut P).PlateData}
variable (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include hedge
variable (hR : P.HasBundlePlates D)
include hR
variable {W : Finset (Fin ((C.cut P).plated D).size)} (hW : ((C.cut P).plated D).IsUngluable W)
  (hWspec : ∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
    ¬ (d ∈ ((C.cut P).plated D).productDarts
          ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
            (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding) ↔
        ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
          ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
            (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)))
include hWspec

omit hedge hR hWspec in
/-- A lake across the next edge stays one across it after the ungluing. -/
theorem kind_flip_next_eq_lake {w : D.PlateDart}
    (hk : ((C.cut P).plated D).kind (D.dartNumber (D.plateFlip (D.plateNext w))) = .lake) :
    (((C.cut P).plated D).unglue hW).kind ((((C.cut P).plated D).unglue hW).flip
      ((((C.cut P).plated D).unglue hW).next (D.dartNumber w))) = .lake := by
  rw [show (((C.cut P).plated D).unglue hW).next (D.dartNumber w) = _ from
      PlateData.plated_next_apply w,
    show (((C.cut P).plated D).unglue hW).flip (D.dartNumber (D.plateNext w)) = _ from
      PlateData.plated_flip_apply _]
  refine (kind_unglue_of_not_mem hW fun hw => ?_).trans hk
  rw [hW.kind _ hw] at hk
  cases hk

/-- **At a vertical of a plate glued into a component the ends are full.** -/
theorem mark_unglue_next_side {x : Place P.count} (hx : P.IsParallelGap x) {i : Fin D.sides}
    (hi : P.IsPlateInto D x i) {j : Fin 4} (hj : j = 1 ∨ j = 3) :
    (((C.cut P).plated D).unglue hW).mark ((((C.cut P).plated D).unglue hW).next
        (D.dartNumber (.side (i, j)))) =
      decide ((((C.cut P).plated D).unglue hW).kind (D.dartNumber (.side (i, j))) = .lake) := by
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  have hnotW := side_notMem_of_isPlateInto hedge hR hWspec hx hi
  rw [show (((C.cut P).plated D).unglue hW).next (D.dartNumber (.side (i, j))) =
      D.dartNumber (.side (i, j - 1)) from PlateData.plated_next_apply _,
    kind_unglue_of_not_mem hW (hnotW j), PlateData.plated_kind_apply]
  have hcov : ∃ f, D.plateFlip (.side (i, j - 1)) = .cover i f := by
    rcases hj with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  have hmark : D.plateMark (.side (i, j - 1)) = (D.side i).isNone := by
    rcases hj with rfl | rfl <;> rfl
  rcases D.exists_isCorner_or_none (i, j - 1) with ⟨c, hc⟩ | hn
  swap
  · simp only at hn
    rw [mark_unglue_of_mark hW (by rw [PlateData.plated_mark_apply, hmark, hn]; rfl)]
    simp [PlateData.plateKind, hn]
  obtain ⟨e, he, hec⟩ := id hc
  simp only at he
  rw [show decide (D.plateKind (.side (i, j)) = RegionKind.lake) = false by
    simp [PlateData.plateKind, he]]
  refine hW.mark_unglue_eq_false (hnotW _) ?_ ?_ ?_
  · rw [PlateData.plated_mark_apply, hmark, he]
    rfl
  · obtain ⟨f, hf⟩ := hcov
    rw [PlateData.plated_flip_apply, hf, PlateData.plated_kind_apply]
    rfl
  · rw [PlateData.plated_glue_apply, D.plateGlue_side hc, PlateData.plated_flip_apply,
      PlateData.plated_kind_apply]
    show (C.cut P).kind ((C.cut P).flip c) = .lake
    have h1 := hR.next_mem he (plateSetoid_of_side hR hx hi he).2
    subst hec
    rcases hj with rfl | rfl
    · have h3 := hV.kind_end _ (hV.next_next_mem _ h1)
      rwa [D.rim i e he] at h3
    · exact hV.kind_end _ h1

omit hWspec in
/-- **At a bundle vertical that is left the ends are full.** -/
theorem mark_unglue_next_seg {y : Place P.count} (hy : P.IsParallelGap y)
    (hyk : cutEquiv P (.seg y) ∈ D.kept) :
    (((C.cut P).plated D).unglue hW).mark ((((C.cut P).plated D).unglue hW).next
        (D.dartNumber (.old ⟨_, hyk⟩))) =
      decide ((((C.cut P).plated D).unglue hW).kind (D.dartNumber (.old ⟨_, hyk⟩)) = .lake) := by
  classical
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  obtain ⟨q, hq, hnext, -⟩ := hy.isStrip.cutNext_cutNext
  have hn : (C.cut P).next (cutEquiv P (.seg y)) = cutEquiv P (.along q) := by
    rw [cut_next, hnext]
  have hak := D.next_mem hyk
  rw [hn] at hak
  set a := D.dartNumber (.old ⟨_, hak⟩) with ha
  have ha' : (((C.cut P).plated D).unglue hW).next (D.dartNumber (.old ⟨_, hyk⟩)) = a :=
    (PlateData.plated_next_apply _).trans (PlateData.dartNumber_old_congr _ _ hn)
  have hiff : a ∈ W ↔ D.dartNumber (.old ⟨_, hyk⟩) ∈ W :=
    (iff_of_eq (congrArg (· ∈ W) ha'.symm)).trans (hW.next_mem_iff _)
  rw [ha']
  have hflip : ∀ (z : Fin (C.cut P).size) (hz : z ∈ D.kept),
      ((C.cut P).plated D).flip (D.dartNumber (.old ⟨z, hz⟩)) =
        D.dartNumber (.old ⟨(C.cut P).flip z, D.flip_mem _ hz⟩) :=
    fun z hz => PlateData.plated_flip_apply _
  have hlake : ∀ (r : Point P.count) (hr : cutEquiv P (.along r) ∈ D.kept),
      ((C.cut P).plated D).kind (((C.cut P).plated D).flip (D.dartNumber (.old ⟨_, hr⟩))) =
        .lake := fun r hr => by
    rw [hflip, PlateData.plated_kind_apply]
    show (C.cut P).kind ((C.cut P).flip (cutEquiv P (.along r))) = .lake
    rw [cut_flip, cut_kind]
    rfl
  have hq₁ : q.1 = y.1 := (P.gapBefore_eq_iff.1 hq).1
  by_cases hw : D.dartNumber (.old ⟨_, hyk⟩) ∈ W
  · rw [decide_eq_true (kind_unglue_of_mem hW hw)]
    refine (mark_unglue hW a).2 (.inr ⟨a, ((C.cut P).plated D).flip a, Setoid.refl' _ _,
      circleSetoid_left _ _ a, hiff.2 hw, fun h => ?_, hlake q hak⟩)
    have := hW.kind _ h
    rw [hlake q hak] at this
    cases this
  have haW : a ∉ W := fun h => hw (hiff.1 h)
  have hkind : (((C.cut P).plated D).unglue hW).kind (D.dartNumber (.old ⟨_, hyk⟩)) =
      C.kind y.1 := by
    rw [kind_unglue_of_not_mem hW hw, PlateData.plated_kind_apply]
    exact cut_kind P _
  have hold : ((C.cut P).plated D).mark a = decide (C.kind y.1 = .lake) := by
    rw [ha, PlateData.plated_mark_apply]
    show (C.cut P).mark (cutEquiv P (.along q)) = _
    rw [cut_mark]
    exact congrArg (fun d => decide (C.kind d = .lake)) hq₁
  by_cases hl : C.kind y.1 = .lake
  · rw [decide_eq_true (hkind.trans hl)]
    exact mark_unglue_of_mark hW (hold.trans (decide_eq_true hl))
  rw [decide_eq_false (fun h => hl (hkind.symm.trans h))]
  refine hW.mark_unglue_eq_false haW (hold.trans (decide_eq_false hl)) (hlake q hak) ?_
  by_cases hk : ((C.cut P).plated D).kind a = .glued
  swap
  · rw [((C.cut P).plated D).glue_eq_self hk]
    exact hlake q hak
  have haV : cutEquiv P (.along q) ∈
      (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
    rw [← hn, hV.next_mem_productDarts_iff]
    exact PatternedComplex.mem_productDarts_iff.2
      (.inl (mem_bundleVerticals.2 ⟨y, mem_parallelGaps.2 hy, rfl⟩))
  by_cases hc : ∃ c, D.IsCorner c (cutEquiv P (.along q))
  · obtain ⟨⟨i, j⟩, hc⟩ := hc
    rw [ha, PlateData.plated_glue_apply, D.plateGlue_corner hc, PlateData.plated_flip_apply,
      PlateData.plated_kind_apply]
    have hpar := (mem_bundleVerticals_iff_of_isCorner hedge hR hc haV).not.1
      (hn ▸ hV.next_not_mem _ (mem_bundleVerticals.2 ⟨y, mem_parallelGaps.2 hy, rfl⟩))
    fin_cases j
    exacts [rfl, absurd (.inl rfl) hpar, rfl, absurd (.inr rfl) hpar]
  · have hkq : C.kind q.1 = .glued := by
      rw [ha, PlateData.plated_kind_apply] at hk
      exact (cut_kind P _).symm.trans hk
    have e : (C.cut P).glue (cutEquiv P (.along q)) =
        cutEquiv P (.along (P.gluePoint (P.arc q))) := by
      rw [cut_glue, cutGlue, if_pos hkq]
    have hgk := e ▸ D.glue_mem _ hak fun i d j he hj => hc ⟨(i, j), d, he, hj⟩
    rw [ha, PlateData.plated_glue_apply, D.plateGlue_old hak hc,
      PlateData.dartNumber_old_congr _ hgk e]
    exact hlake _ hgk

open scoped Classical in
/-- **A component of the bundle that is left makes with its plates a product part with full
ends.** -/
theorem exists_isProductSet_restComponent {x : Place P.count} (hx : P.IsParallelGap x)
    (hxk : cutEquiv P (.seg x) ∈ D.kept) :
    ∃ _ : (((C.cut P).plated D).unglue hW).IsProductSet (baseComponent
          (C := ((C.cut P).plated D).unglue hW)
          ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
            (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
          (D.dartNumber (.old ⟨_, hxk⟩))),
      (((C.cut P).plated D).unglue hW).HasFullEnds (baseComponent
          (C := ((C.cut P).plated D).unglue hW)
          ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
            (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
          (D.dartNumber (.old ⟨_, hxk⟩))) := by
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  obtain ⟨hkept, hmem⟩ := exists_restComponent hedge hR hW hWspec hx hxk
  revert hmem
  generalize baseComponent (C := ((C.cut P).plated D).unglue hW)
    ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
      (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
    (D.dartNumber (.old ⟨_, hxk⟩)) = K
  intro hmem
  have hflipU : ∀ w, (((C.cut P).plated D).unglue hW).flip (D.dartNumber w) =
      D.dartNumber (D.plateFlip w) := fun w =>
    PlateData.plated_flip_apply w
  have hnextU : ∀ w, (((C.cut P).plated D).unglue hW).next (D.dartNumber w) =
      D.dartNumber (D.plateNext w) := fun w =>
    PlateData.plated_next_apply w
  set s := univ.filter fun y => P.plateSetoid D x y with hs
  have hmem_s : ∀ y, y ∈ s ↔ P.plateSetoid D x y := fun y => by simp [hs]
  have hclosed : P.IsBundleClosed s := isBundleClosed_plateClass hx
  have hseg : ∀ y, P.plateSetoid D x y → ∀ hy,
      D.dartNumber (.old ⟨cutEquiv P (.seg y), hy⟩) ∈ K := fun y h hy =>
    (hmem _).2 (.inl ⟨y, h, hy, rfl⟩)
  have hsd : ∀ i j, P.IsPlateInto D x i → (j = 1 ∨ j = 3) → D.dartNumber (.side (i, j)) ∈ K :=
    fun i j hi hj => (hmem _).2 (.inr ⟨i, j, hi, hj, rfl⟩)
  have hsegV : ∀ y, P.plateSetoid D x y →
      cutEquiv P (.seg y) ∈ P.bundleVerticals P.parallelGaps := fun y h =>
    mem_bundleVerticals.2
      ⟨y, mem_parallelGaps.2 (isParallelGap_of_plateSetoid hx h), rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> intro u hu <;>
    obtain ⟨y, hxy, hy, rfl⟩ | ⟨i, j, hi, hj, rfl⟩ := (hmem u).1 hu
  · rw [hflipU]
    refine (congrArg (· ∈ K) (PlateData.dartNumber_old_congr _ ?_ (cut_flip_seg y))).mpr
      (hseg _ ((hmem_s _).1 ((hclosed.mem_flipGap_iff y).1 ((hmem_s y).2 hxy))) ?_) <;>
      exact hkept _ ((hmem_s _).1 ((hclosed.mem_flipGap_iff y).1 ((hmem_s y).2 hxy)))
  · rw [hflipU]
    rcases hj with rfl | rfl
    exacts [hsd _ 3 (hi.congr (Equiv.Perm.SameCycle.refl _ _).apply_right) (.inr rfl),
      hsd _ 1 (hi.congr (Equiv.Perm.SameCycle.refl _ _).symm_apply_right) (.inl rfl)]
  · rw [hnextU, hnextU, hnextU, hnextU]
    exact PlateData.dartNumber_old_congr _ _ (hV.rim _ (hsegV y hxy))
  · rw [hnextU, hnextU, hnextU, hnextU]
    rcases hj with rfl | rfl <;> rfl
  · rw [hnextU, hnextU]
    have hm := (hmem_s _).1 ((hclosed.mem_mateIn_iff y).1 ((hmem_s y).2 hxy))
    refine (congrArg (· ∈ K) (PlateData.dartNumber_old_congr _ (hkept _ hm) ?_)).mpr
      (hseg _ hm _)
    rw [hclosed.next_next_seg ((hmem_s y).2 hxy), mateIn,
      if_pos (isParallelGap_of_plateSetoid hx hxy)]
  · rw [hnextU, hnextU]
    rcases hj with rfl | rfl
    exacts [hsd i 3 hi (.inr rfl), hsd i 1 hi (.inl rfl)]
  · rw [hnextU, hnextU]
    exact fun e => hV.next_next_ne _ (hsegV y hxy)
      (congrArg Subtype.val (PlateData.PlateDart.old.inj (D.dartNumber.injective e)))
  · rw [hnextU, hnextU]
    refine fun e => ?_
    have e' := D.dartNumber.injective e
    revert e'
    rcases hj with rfl | rfl
    · simp [PlateData.plateNext]; decide
    · simp [PlateData.plateNext]
  · rw [hnextU]
    intro hn
    obtain ⟨z, hxz, hz, e⟩ | ⟨i, j, -, -, e⟩ := (hmem _).1 hn <;>
      have e' := D.dartNumber.injective e
    · simp only [PlateData.plateNext, PlateData.PlateDart.old.injEq, Subtype.mk.injEq] at e'
      exact hV.next_not_mem _ (hsegV y hxy) (e' ▸ hsegV z hxz)
    · cases e'
  · rw [hnextU]
    intro hn
    obtain ⟨z, hxz, hz, e⟩ | ⟨i', j', -, hj', e⟩ := (hmem _).1 hn <;>
      have e' := D.dartNumber.injective e
    · cases e'
    · simp only [PlateData.plateNext, PlateData.PlateDart.side.injEq, Prod.mk.injEq] at e'
      obtain ⟨-, rfl⟩ := e'
      rcases hj with rfl | rfl <;> revert hj' <;> decide
  · exact kind_flip_next_eq_lake hW
      ((PlateData.plated_kind_apply _).trans (hV.kind_end _ (hsegV y hxy)))
  · exact kind_flip_next_eq_lake hW (by
      rw [PlateData.plated_kind_apply]
      rcases hj with rfl | rfl <;> rfl)
  · intro _
    have hyp := isParallelGap_of_plateSetoid hx hxy
    by_cases hc : ∃ c, D.IsCorner c (cutEquiv P (.seg y))
    · obtain ⟨⟨i, j⟩, hc⟩ := hc
      obtain ⟨-, hj, hi, e⟩ := glue_unglue_seg_of_isCorner hedge hR hW hWspec hyp hy hc
      exact e.symm ▸ hsd i j (hi.mono hxy) hj
    · obtain ⟨hk, e⟩ := glue_unglue_seg hedge hW hWspec hyp hy hc
      exact e.symm ▸ hseg _ ((hmem_s _).1 ((hclosed.mem_glueIn_iff y).1 ((hmem_s y).2 hxy))) hk
  · intro _
    rcases glue_unglue_side hedge hR hW hWspec hx hi hj with ⟨-, e⟩ | ⟨y, hxy, hy, -, e⟩
    · exact e.symm ▸ hsd i j hi hj
    · exact e.symm ▸ hseg y hxy hy
  · exact mark_unglue_next_seg hedge hR hW (isParallelGap_of_plateSetoid hx hxy) hy
  · exact mark_unglue_next_side hedge hR hW hWspec hx hi hj

open scoped Classical in
/-- **Without plates the base of a component has the Euler characteristic of the component.** -/
theorem baseEuler_restComponent {x : Place P.count} (hx : P.IsParallelGap x)
    (hxk : cutEquiv P (.seg x) ∈ D.kept) (hno : ∀ i, ¬ P.IsPlateInto D x i)
    (hK : (((C.cut P).plated D).unglue hW).IsProductSet (baseComponent
          (C := ((C.cut P).plated D).unglue hW)
          ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
            (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
          (D.dartNumber (.old ⟨_, hxk⟩)))) :
    PatternedComplex.baseEuler hK = P.baseEuler (univ.filter fun y => P.bundleSetoid x y) := by
  simp only [← plateSetoid_iff_of_not_isPlateInto hno]
  obtain ⟨hkept, hmem⟩ := exists_restComponent hedge hR hW hWspec hx hxk
  revert hK hmem
  generalize baseComponent (C := ((C.cut P).plated D).unglue hW)
    ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
      (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
    (D.dartNumber (.old ⟨_, hxk⟩)) = K
  intro hK hmem
  set s := univ.filter fun y => P.plateSetoid D x y with hs
  have hmem_s : ∀ y, y ∈ s ↔ P.plateSetoid D x y := fun y => by simp [hs]
  have hclosed : P.IsBundleClosed s := isBundleClosed_plateClass hx
  have hsk : ∀ y ∈ s, cutEquiv P (.seg y) ∈ D.kept := fun y hy => hkept y ((hmem_s y).1 hy)
  let Φ : {y // y ∈ s} ≃ K := Equiv.ofBijective
    (fun y => ⟨D.dartNumber (.old ⟨_, hsk y.1 y.2⟩),
      (hmem _).2 (.inl ⟨y.1, (hmem_s y.1).1 y.2, hsk y.1 y.2, rfl⟩)⟩)
    ⟨fun y z e => Subtype.ext (by
        have e' := D.dartNumber.injective (congrArg Subtype.val e)
        simpa using e'), fun u => by
      obtain ⟨y, hy, hk, e⟩ | ⟨i, j, hi, -⟩ := (hmem u.1).1 u.2
      exacts [⟨⟨y, (hmem_s y).2 hy⟩, Subtype.ext e.symm⟩, absurd hi (hno i)]⟩
  have hmate : ∀ y (hy : y ∈ s), (((C.cut P).plated D).unglue hW).next
      ((((C.cut P).plated D).unglue hW).next (Φ ⟨y, hy⟩ : K)) =
        (Φ ⟨P.mateIn y, (hclosed.mem_mateIn_iff y).1 hy⟩ : K) := fun y hy => by
    refine ((congrArg _ (PlateData.plated_next_apply _)).trans
      (PlateData.plated_next_apply _)).trans (PlateData.dartNumber_old_congr _ _ ?_)
    show _ = cutEquiv P (.seg (P.mateIn y))
    rw [hclosed.next_next_seg hy, mateIn, if_pos (hclosed.parallel y hy)]
  have hend : ∀ y (hy : y ∈ s), (((C.cut P).plated D).unglue hW).flip (Φ ⟨y, hy⟩ : K) =
      (Φ ⟨P.flipGap y, (hclosed.mem_flipGap_iff y).1 hy⟩ : K) := fun y hy =>
    (PlateData.plated_flip_apply _).trans (PlateData.dartNumber_old_congr _ _ (cut_flip_seg y))
  have hglue : ∀ y (hy : y ∈ s), (((C.cut P).plated D).unglue hW).glue (Φ ⟨y, hy⟩ : K) =
      (Φ ⟨P.glueIn y, (hclosed.mem_glueIn_iff y).1 hy⟩ : K) := fun y hy =>
    (glue_unglue_seg hedge hW hWspec (hclosed.parallel y hy) (hsk y hy) fun ⟨c, hc⟩ =>
      hno c.1 (((isPlateInto_of_isCorner hedge hc
        (by simpa [dartGap] using hclosed.parallel y hy))).mono
          (by simpa [dartGap] using (hmem_s y).1 hy))).snd
  have hgl : ∀ z : {y // y ∈ s}, hK.gluePerm (Φ z) =
      Φ ⟨P.glueIn z.1, (hclosed.mem_glueIn_iff z.1).1 z.2⟩ := fun ⟨y, hy⟩ => by
    refine Subtype.ext ?_
    show (if hd : (((C.cut P).plated D).unglue hW).glue (Φ ⟨y, hy⟩ : K) ∈ K then
      (⟨_, hd⟩ : K) else Φ ⟨y, hy⟩).1 = _
    rw [dif_pos (by rw [hglue y hy]; exact (Φ _).2)]
    exact hglue y hy
  rw [PatternedComplex.baseEuler, Pattern.baseEuler,
    ← card_quotient_comap_eq_numCircles hclosed.mem_flipGap_iff hclosed.mem_glueIn_iff Φ
      (fun z => Subtype.ext (hend z.1 z.2)) hgl,
    ← card_quotient_comap_eq_numCircles hclosed.mem_mateIn_iff hclosed.mem_glueIn_iff Φ
      (fun z => Subtype.ext (hmate z.1 z.2)) hgl,
    ← card_quotient_comap_eq_numCircles hclosed.mem_flipGap_iff hclosed.mem_mateIn_iff Φ
      (fun z => Subtype.ext (hend z.1 z.2)) (fun z => Subtype.ext (hmate z.1 z.2))]

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
