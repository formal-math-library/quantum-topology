/-
The classes of a double at inward gaps are leaves.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.KComponent
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.DoubleBandDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.DoubleRecord
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.IncoherentLeaf
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeProduct

/-!
# Leaves of a double

A class of the bundle of a double outside the copies is the image of a class of the surface: its
base is the same and so are its marks with the frontier unglued. When the copies face alike, an
inward gap outside the copies is over an inward gap of the surface, so its class is a leaf.

## Main results

* `Pattern.IsDouble.filter_bundleSetoid_outerGap`, `baseEuler_image_outerGap`,
  `verticalMarks_image_outerGap`: the classes correspond.
* `Pattern.IsBestSurface.leafTest_of_isInwardGap`: inward classes are leaves.
* `Pattern.IsDouble.leafTest_outerGap`, `leafTest_of_isInwardGap`: and so in the double.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

/-- An injective map that commutes with two pairs of involutions keeps and reflects circles. -/
private theorem circleSetoid_apply_iff {α β : Type*} {e : α → β} (he : Function.Injective e)
    {a b : α → α} {a' b' : β → β} (ha' : Function.Involutive a') (hb' : Function.Involutive b')
    (ha : ∀ x, a' (e x) = e (a x)) (hb : ∀ x, b' (e x) = e (b x)) {x y : α} :
    circleSetoid a' b' (e x) (e y) ↔ circleSetoid a b x y := by
  refine ⟨fun h => ?_, circleSetoid_map e (fun x => (ha x).symm) fun x => (hb x).symm⟩
  have key : ∀ u v, circleSetoid a' b' u v → ((∃ z, e z = u) ↔ ∃ z, e z = v) ∧
      ∀ z w, e z = u → e w = v → circleSetoid a b z w := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · refine ⟨⟨?_, ?_⟩, fun z w hz hw => ?_⟩
        · rintro ⟨z, rfl⟩
          exact ⟨a z, (ha z).symm⟩
        · rintro ⟨z, hz⟩
          exact ⟨a z, by rw [← ha, hz, ha']⟩
        · rw [← hz, ha] at hw
          rw [he hw]
          exact circleSetoid_left a b z
      · refine ⟨⟨?_, ?_⟩, fun z w hz hw => ?_⟩
        · rintro ⟨z, rfl⟩
          exact ⟨b z, (hb z).symm⟩
        · rintro ⟨z, hz⟩
          exact ⟨b z, by rw [← hb, hz, hb']⟩
        · rw [← hz, hb] at hw
          rw [he hw]
          exact circleSetoid_right a b z
    | refl u => exact ⟨Iff.rfl, fun z w hz hw => he (hz.trans hw.symm) ▸ Setoid.refl' _ _⟩
    | symm u v _ ih => exact ⟨ih.1.symm, fun z w hz hw => Setoid.symm' _ (ih.2 w z hw hz)⟩
    | trans u v w _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun z t hz ht => ?_⟩
      obtain ⟨m, hm⟩ := ih.1.1 ⟨z, hz⟩
      exact Setoid.trans' _ (ih.2 z m hz hm) (ih'.2 m t hm ht)
  exact (key _ _ h).2 x y rfl rfl

namespace PatternedComplex.Pattern

open Finset

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

open scoped Classical in
/-- **The classes of inward gaps of a best surface are leaves.** -/
theorem IsBestSurface.leafTest_of_isInwardGap (h : P.IsBestSurface s) (hG : C.IsGoodStage)
    {t : Point P.count → Bool} (ht : P.IsCoorientation t) {x : Place P.count}
    (hx : P.IsParallelGap x) (hin : P.IsInwardGap t x)
    (hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)) :
    P.baseEuler (univ.filter fun z => P.bundleSetoid x z) = 1 ∧
      ((C.cut P).unglue hV.isUngluable_frontier).verticalMarks
        (P.bundleVerticals (univ.filter fun z => P.bundleSetoid x z)) < 8 := by
  have hconn := h.isLeast.isConnected
  have hb : P.IsBestSurface t := by
    rcases h.coorientation.eq_or_eq_not ht hconn with rfl | rfl
    exacts [h, h.not]
  have hA := h.isNormal.isArcSystem
  have hK := hb.lt_gapEuler hG ht hin
  have hfix := exists_not_isStrip_of_not_isNull ht hin hA hconn hb.not_isNull
  exact ⟨(baseEuler_eq_one_of_isInwardGap ht hin hx hA hconn hK hfix).1,
    verticalMarks_lt_of_isInwardGap ht hin hx hA hconn hK hfix hG.steady
      (fun d hd => (hG.marksOnSeams d hd).1) hV⟩

namespace IsDouble

variable {Q : C.Pattern} (h : Q.IsDouble P)
include h

open scoped Classical in
/-- **The classes outside the copies are the images of those of the surface.** -/
theorem filter_bundleSetoid_outerGap (x : Place P.count) :
    (univ.filter fun y => Q.bundleSetoid (h.outerGap x) y) =
      (univ.filter fun y => P.bundleSetoid x y).image h.outerGap := by
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_image]
  refine ⟨fun hy => ?_, ?_⟩
  · rcases h.eq_outerGap_or_innerGap y with ⟨z, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨z, (h.bundleSetoid_outerGap_iff x z).1 hy, rfl⟩
    · exfalso
      have key : ∀ u v, Q.bundleSetoid u v → (u ∈ h.innerGaps ↔ v ∈ h.innerGaps) := by
        intro u v huv
        induction huv with
        | rel u v huv =>
          refine ⟨fun hu => h.isBundleClosed_innerGaps.step u hu v huv, fun hv =>
            h.isBundleClosed_innerGaps.step v hv u ?_⟩
          obtain ⟨hu, hv, rfl | rfl | ⟨hk, rfl⟩⟩ := huv
          · exact ⟨hv, hu, .inl (Q.flipGap_flipGap u).symm⟩
          · exact ⟨hv, hu, .inr (.inl hu.isStrip.stripMate.2.symm)⟩
          · exact ⟨hv, hu, .inr (.inr ⟨(C.kind_glue u.1).trans hk, (Q.glueGap_glueGap u).symm⟩)⟩
        | refl => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      obtain ⟨q, hq⟩ := h.mem_innerGaps.1 ((key _ _ hy).2 (h.mem_innerGaps.2 ⟨p, rfl⟩))
      exact h.outerGap_ne_innerGap x q hq.symm
  · rintro ⟨z, hz, rfl⟩
    exact (h.bundleSetoid_outerGap_iff x z).2 hz

/-- Gluing within the bundle keeps the gaps outside the copies. -/
theorem glueIn_outerGap (x : Place P.count) :
    Q.glueIn (h.outerGap x) = h.outerGap (P.glueIn x) := by
  by_cases hg : P.IsParallelGap x ∧ C.kind x.1 = .glued ∧ P.IsParallelGap (P.glueGap x)
  · rw [glueIn, glueIn, if_pos hg, if_pos, h.glueGap_outerGap]
    exact ⟨(h.isParallelGap_outerGap_iff x).2 hg.1, hg.2.1,
      h.glueGap_outerGap x ▸ (h.isParallelGap_outerGap_iff _).2 hg.2.2⟩
  · rw [glueIn, glueIn, if_neg hg, if_neg]
    rintro ⟨h₁, h₂, h₃⟩
    rw [h.glueGap_outerGap, h.isParallelGap_outerGap_iff] at h₃
    exact hg ⟨(h.isParallelGap_outerGap_iff x).1 h₁, h₂, h₃⟩

/-- Crossing a strip within the bundle keeps the gaps outside the copies. -/
theorem mateIn_outerGap (x : Place P.count) :
    Q.mateIn (h.outerGap x) = h.outerGap (P.mateIn x) := by
  by_cases hx : P.IsParallelGap x
  · rw [mateIn, mateIn, if_pos hx, if_pos ((h.isParallelGap_outerGap_iff x).2 hx),
      h.stripMate_outerGap hx.isStrip]
  · rw [mateIn, mateIn, if_neg hx, if_neg (mt (h.isParallelGap_outerGap_iff x).1 hx)]

open scoped Classical in
/-- **The bases correspond.** -/
theorem baseEuler_image_outerGap (c : Finset (Place P.count)) :
    Q.baseEuler (c.image h.outerGap) = P.baseEuler c := by
  let e : {x // x ∈ c} → {y // y ∈ c.image h.outerGap} := fun x =>
    ⟨h.outerGap x.1, mem_image_of_mem _ x.2⟩
  have he : Function.Bijective e :=
    ⟨fun x y hxy => Subtype.ext (h.outerGap_injective (congrArg Subtype.val hxy)), fun y => by
      obtain ⟨x, hx, hxy⟩ := mem_image.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have key : ∀ {a b : Place P.count → Place P.count} {a' b' : Place Q.count → Place Q.count},
      Function.Involutive a' → Function.Involutive b' →
      (∀ x, a' (h.outerGap x) = h.outerGap (a x)) → (∀ x, b' (h.outerGap x) = h.outerGap (b x)) →
      Nat.card (Quotient ((circleSetoid a' b').comap
        (Subtype.val : {y // y ∈ c.image h.outerGap} → Place Q.count))) =
      Nat.card (Quotient ((circleSetoid a b).comap
        (Subtype.val : {x // x ∈ c} → Place P.count))) := fun ha' hb' ha hb =>
    (Nat.card_congr (Quotient.congr (Equiv.ofBijective e he) fun x y =>
      (circleSetoid_apply_iff h.outerGap_injective ha' hb' ha hb).symm)).symm
  rw [baseEuler, baseEuler, key Q.flipGap_flipGap Q.glueIn_glueIn h.flipGap_outerGap
    h.glueIn_outerGap, key Q.mateIn_mateIn Q.glueIn_glueIn h.mateIn_outerGap h.glueIn_outerGap,
    key Q.flipGap_flipGap Q.mateIn_mateIn h.flipGap_outerGap h.mateIn_outerGap]

open scoped Classical in
/-- **The marks correspond.** -/
theorem verticalMarks_image_outerGap (hsteady : C.HasSteadyBridges)
    (hP : (C.cut P).IsUngluable ((C.cut P).frontier (P.bundleVerticals P.parallelGaps)))
    (hQ : (C.cut Q).IsUngluable ((C.cut Q).frontier (Q.bundleVerticals Q.parallelGaps)))
    (c : Finset (Place P.count)) :
    ((C.cut Q).unglue hQ).verticalMarks (Q.bundleVerticals (c.image h.outerGap)) =
      ((C.cut P).unglue hP).verticalMarks (P.bundleVerticals c) := by
  have hm := h.isPartMap_dartMap
  have himage : Q.bundleVerticals (c.image h.outerGap) =
      (P.bundleVerticals c).image h.dartMap := by
    ext d
    simp only [mem_bundleVerticals, mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, h.dartMap_cutEquiv (.seg x)⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, (h.dartMap_cutEquiv (.seg x)).symm⟩
  have hW : ∀ d, h.dartMap d ∈ (C.cut Q).frontier (Q.bundleVerticals Q.parallelGaps) ↔
      d ∈ (C.cut P).frontier (P.bundleVerticals P.parallelGaps) := fun d => by
    rw [mem_frontier, mem_frontier, hm.glue, hm.kind, h.dartMap_mem_productDarts_iff,
      h.dartMap_mem_productDarts_iff]
  have hkind : ∀ d, ((C.cut Q).unglue hQ).kind (h.dartMap d) = .lake ↔
      ((C.cut P).unglue hP).kind d = .lake := fun d => by
    by_cases hd : d ∈ (C.cut P).frontier (P.bundleVerticals P.parallelGaps)
    · simp [kind_unglue_of_mem hP hd, kind_unglue_of_mem hQ ((hW d).2 hd)]
    · rw [kind_unglue_of_not_mem hP hd, kind_unglue_of_not_mem hQ (mt (hW d).1 hd), hm.kind]
  have hmark : ∀ d, ((C.cut Q).unglue hQ).mark (h.dartMap d) = true ↔
      ((C.cut P).unglue hP).mark d = true := fun d => by
    rw [mark_unglue, mark_unglue, hQ.isUnglueMarked_iff (hsteady.cut Q),
      hP.isUnglueMarked_iff (hsteady.cut P), hm.flip, hm.mark, hm.kind, hm.kind, hW, hW]
  unfold verticalMarks
  rw [himage]
  refine (congrArg Finset.card (Finset.ext fun d => ?_)).trans
    (card_image_of_injective ((P.bundleVerticals c).filter fun d =>
      ((C.cut P).unglue hP).kind d = .lake ∧ ((C.cut P).unglue hP).mark d = true) hm.injective)
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · obtain ⟨hd, hk⟩ := mem_filter.1 hd
    obtain ⟨e, he, rfl⟩ := mem_image.1 hd
    exact mem_image.2 ⟨e, mem_filter.2 ⟨he, ((hkind e).1 hk.1), (hmark e).1 hk.2⟩, rfl⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hd
    obtain ⟨he, hk⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨mem_image_of_mem _ he, (hkind e).2 hk.1, (hmark e).2 hk.2⟩

/-- Copies that face alike show a coorientation of the surface. -/
theorem isCoorientation_lower {u : Point Q.count → Bool} (hu : Q.IsCoorientation u)
    (halike : ∀ p, u (h.upper p) = u (h.lower p)) :
    P.IsCoorientation fun p => u (h.lower p) where
  flip p := by
    show u (h.lower (P.flipPoint p)) = _
    rw [← halike, ← h.flipPoint_lower, hu.flip]
  arc p := by
    show u (h.lower (P.arc p)) = _
    rw [← halike, ← h.arc_lower, hu.arc]
  glue p hp := by
    show u (h.lower (P.gluePoint p)) = _
    rw [← h.gluePoint_upper hp, hu.glue _ hp, halike]

open scoped Classical in
/-- A leaf of the surface is one in the double. -/
theorem leafTest_outerGap (hsteady : C.HasSteadyBridges) {x : Place P.count}
    (hVP : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps))
    (hVQ : (C.cut Q).IsProductSet (Q.bundleVerticals Q.parallelGaps))
    (hx : P.baseEuler (univ.filter fun z => P.bundleSetoid x z) = 1 ∧
      ((C.cut P).unglue hVP.isUngluable_frontier).verticalMarks
        (P.bundleVerticals (univ.filter fun z => P.bundleSetoid x z)) < 8) :
    Q.baseEuler (univ.filter fun z => Q.bundleSetoid (h.outerGap x) z) = 1 ∧
      ((C.cut Q).unglue hVQ.isUngluable_frontier).verticalMarks
        (Q.bundleVerticals (univ.filter fun z => Q.bundleSetoid (h.outerGap x) z)) < 8 := by
  rwa [h.filter_bundleSetoid_outerGap, h.baseEuler_image_outerGap,
    h.verticalMarks_image_outerGap hsteady hVP.isUngluable_frontier hVQ.isUngluable_frontier]

open scoped Classical in
/-- **An inward class of the double outside the copies is a leaf**, the copies facing alike. -/
theorem leafTest_of_isInwardGap {s : Point P.count → Bool} (hbest : P.IsBestSurface s)
    (hG : C.IsGoodStage) (hVQ : (C.cut Q).IsProductSet (Q.bundleVerticals Q.parallelGaps))
    {u : Point Q.count → Bool} (hu : Q.IsCoorientation u)
    (halike : ∀ p, u (h.upper p) = u (h.lower p)) {x : Place P.count}
    (hx : Q.IsParallelGap (h.outerGap x)) (hin : Q.IsInwardGap u (h.outerGap x)) :
    Q.baseEuler (univ.filter fun y => Q.bundleSetoid (h.outerGap x) y) = 1 ∧
      ((C.cut Q).unglue hVQ.isUngluable_frontier).verticalMarks
        (Q.bundleVerticals (univ.filter fun y => Q.bundleSetoid (h.outerGap x) y)) < 8 := by
  have hVP := (isBundleClosed_parallelGaps (P := P)).isProductSet hbest.isNormal.edge_once
  refine h.leafTest_outerGap hG.steady hVP hVQ (hbest.leafTest_of_isInwardGap hG
    (h.isCoorientation_lower hu halike) ((h.isParallelGap_outerGap_iff x).1 hx) ?_ hVP)
  obtain ⟨a, b, ha, hb, hua, hub⟩ := hin
  obtain ⟨p, rfl | rfl⟩ := h.eq_lower_or_upper a
  · exact absurd ha.symm (h.place_lower p ▸ h.outerGap_ne_innerGap x p)
  obtain ⟨q, rfl | rfl⟩ := h.eq_lower_or_upper b
  swap
  · exact absurd hb.symm (h.gapBefore_upper q ▸ h.outerGap_ne_innerGap x q)
  rw [h.place_upper] at ha
  rw [h.gapBefore_lower] at hb
  exact ⟨p, q, h.outerGap_injective ha, h.outerGap_injective hb, (halike p).symm.trans hua, hub⟩

end IsDouble

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
