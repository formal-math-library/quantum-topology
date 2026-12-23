/-
The points of the parallel of a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Marks

/-!
# The points of the parallel of a band disc

The parallel of a band disc has one point beside each point of the disc with a side kept, in the
old region of that side. It follows the arcs and the gluing of the disc, and off the rim the
flips. At the rim its flip is a point in a new lake, from which the parallel runs beside frontier
sides to the next side kept.

## Main definitions

* `PatternedComplex.Pattern.parallelDart`, `IsCutBandDisc.parallelPoint`: the point beside a
  point.
* `PatternedComplex.Pattern.turnStep`: the next point round a curve.

## Main results

* `IsCutBandDisc.arc_parallelPoint`, `flipPoint_parallelPoint`, `gluePoint_parallelPoint`.
* `IsCutBandDisc.exists_parallelPoint`: these and their flips are all points of the parallel.
* `IsCutBandDisc.arc_lake_parallelPoint`: the arcs in the new lakes.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- The arc from a head ends at the first tail that a run of the band reaches. -/
theorem IsRunMarking.markArc_headPoint_eq {band tail head : Fin C.size → Prop}
    (h : C.IsRunMarking band tail head) {d e : Fin C.size} (hd : head d) (he : tail e) {n : ℕ}
    (hn : (C.next ^ (n + 1)) d = e) (hb : ∀ j < n, band ((C.next ^ (j + 1)) d)) :
    h.markArc (headPoint hd) = tailPoint he := by
  rw [h.markArc_headPoint]
  refine tailPoint_congr ?_ _ he
  have hK : returnTime C.next (fun e => ¬ band e) ⟨d, h.not_band_of_head hd⟩ = n :=
    returnTime_eq (by rw [hn]; exact h.not_band_of_tail he) fun j hj hne => hne (hb j hj)
  show (C.next ^ (_ + 1)) d = e
  rw [hK, hn]

namespace Pattern

variable {P : C.Pattern} {s : Point P.count → Bool} {A I : Point P.count → Prop}

variable (P s A I) in
open Classical in
/-- The dart in an old region with the point of the parallel beside a point of the disc. -/
noncomputable def parallelDart (p : Point P.count) : Fin (C.cut P).size :=
  if P.IsCutRim A I p then
    if s p then (C.cut P).next (cutEquiv P (.seg (P.upperGap s p)))
    else (C.cut P).next⁻¹ (cutEquiv P (.seg (P.upperGap s p)))
  else cutEquiv P (.seg (P.upperGap s p))

variable (P) in
/-- The next point round a curve. -/
def turnStep (p : Point P.count) : Point P.count :=
  P.flipPoint (P.arc p)

/-- Off the rim the dart is the segment on the upper side. -/
theorem parallelDart_of_not_rim {p : Point P.count} (hp : ¬ P.IsCutRim A I p) :
    P.parallelDart s A I p = cutEquiv P (.seg (P.upperGap s p)) :=
  if_neg hp

/-- On the rim, upwards, the dart leaves the point above. -/
theorem parallelDart_up {p q : Point P.count} (hp : P.IsCutRim A I p) (hu : s p = true)
    (hq : p.place = P.gapBefore q) : P.parallelDart s A I p = cutEquiv P (.along q) := by
  rw [parallelDart, if_pos hp, if_pos hu, cut_next, upperGap_of_up hu,
    P.cutNext_seg_eq_along ((P.gapBefore_eq_iff).1 hq.symm).1 ((P.gapBefore_eq_iff).1 hq.symm).2]

/-- On the rim, downwards, the dart ends at the point below. -/
theorem parallelDart_down {p r : Point P.count} (hp : P.IsCutRim A I p) (hd : s p = false)
    (hr : P.gapBefore p = (P.arc r).place) :
    P.parallelDart s A I p = cutEquiv P (.along r) := by
  rw [parallelDart, if_pos hp, if_neg (by simp [hd]), Perm.inv_eq_iff_eq, cut_next,
    upperGap_of_down hd, hr]
  rfl

/-- The dart has the kind of the point. -/
theorem kind_parallelDart (p : Point P.count) :
    (C.cut P).kind (P.parallelDart s A I p) = C.kind p.1 := by
  have h0 : (C.cut P).kind (cutEquiv P (.seg (P.upperGap s p))) = C.kind p.1 := by
    rw [cut_kind]
    exact congrArg C.kind (fst_upperGap p)
  rw [parallelDart]
  split_ifs
  · rw [← h0, next_apply, (C.cut P).kind_next]
  · rw [← h0]
    conv_rhs => rw [← (C.cut P).next.apply_symm_apply (cutEquiv P (.seg (P.upperGap s p)))]
    rw [Perm.inv_def]
    rw [next_apply, (C.cut P).kind_next]
  · exact h0

namespace IsCutBandDisc

variable (h : P.IsCutBandDisc s A I) (hs : P.IsCoorientation s)
include h hs

/-- A rim point that the dart crosses downwards has a sheet point before it. -/
theorem exists_below {p : Point P.count} (hp : P.IsCutRim A I p) (hd : s p = false) :
    ∃ r, P.gapBefore p = (P.arc r).place := by
  have hg := (h.upperGap_inner hs hp).1
  rw [upperGap_of_down hd] at hg
  have hlt := p.2.2
  refine ⟨P.arc ⟨p.1, ⟨p.2.1 - 1, by omega⟩⟩, ?_⟩
  rw [P.arc_arc]
  refine Place.ext_val rfl ?_
  simp only [gapBefore, Point.place, Fin.val_castSucc, Fin.val_succ] at hg ⊢
  omega

/-- On the rim the dart runs along an arc of the sheet above. -/
theorem exists_parallelDart_eq_along {p : Point P.count} (hp : P.IsCutRim A I p) :
    ∃ r, P.parallelDart s A I p = cutEquiv P (.along r) ∧ C.kind r.1 = C.kind p.1 := by
  cases hd : s p
  · obtain ⟨r, hr⟩ := h.exists_below hs hp hd
    refine ⟨r, parallelDart_down hp hd hr, ?_⟩
    rw [← P.kind_arc r]
    exact congrArg C.kind (congrArg (fun x : Place P.count => x.1) hr).symm
  · obtain ⟨q, hq⟩ := h.exists_above hs hp hd
    exact ⟨q, parallelDart_up hp hd hq,
      congrArg C.kind (congrArg (fun x : Place P.count => x.1) hq).symm⟩

/-- Upwards the dart has a point near its tail. -/
theorem tail_parallelDart {p : Point P.count} (hp : A p ∧ I p) (hu : s p = true) :
    P.discTailMark s A I (P.parallelDart s A I p) := by
  unfold discTailMark
  by_cases hr : P.IsCutRim A I p
  · obtain ⟨q, hq⟩ := h.exists_above hs hr hu
    rw [parallelDart_up hr hu hq, Equiv.symm_apply_apply]
    exact ⟨p, hp.1, hr, hp.2, hu, hq⟩
  · rw [parallelDart_of_not_rim hr, Equiv.symm_apply_apply]
    exact ⟨p, hp.1, hr, hu, (upperGap_of_up hu).symm⟩

/-- Downwards the dart has a point near its head. -/
theorem head_parallelDart {p : Point P.count} (hp : A p ∧ I p) (hd : s p = false) :
    P.discHeadMark s A I (P.parallelDart s A I p) := by
  unfold discHeadMark
  by_cases hr : P.IsCutRim A I p
  · obtain ⟨r, hq⟩ := h.exists_below hs hr hd
    rw [parallelDart_down hr hd hq, Equiv.symm_apply_apply]
    exact ⟨p, hp.1, hr, hp.2, hd, hq⟩
  · rw [parallelDart_of_not_rim hr, Equiv.symm_apply_apply]
    refine ⟨P.flipPoint p, (h.flip p).2 hp.1,
      fun e => hr ((isCutRim_congr (circleSetoid_left _ _ p)).2 e), by rw [hs.flip, hd]; rfl, ?_⟩
    show _ = P.flipGap (P.upperGap s p)
    rw [← upperGap_flipPoint hs, upperGap_of_up (by rw [hs.flip, hd]; rfl)]

open Classical in
/-- The point of the parallel beside a point of the disc, on the side of its kept side. -/
noncomputable def parallelPoint {p : Point P.count} (hp : A p ∧ I p) :
    Point (runPattern (h.isRunMarking hs)).count :=
  if hu : s p = true then tailPoint (h.tail_parallelDart hs hp hu)
  else headPoint (h.head_parallelDart hs hp (Bool.eq_false_iff.2 hu))

/-- The point beside a point crossed upwards. -/
theorem parallelPoint_of_up {p : Point P.count} (hp : A p ∧ I p) (hu : s p = true) :
    h.parallelPoint hs hp = tailPoint (h.tail_parallelDart hs hp hu) :=
  dif_pos hu

/-- The point beside a point crossed downwards. -/
theorem parallelPoint_of_down {p : Point P.count} (hp : A p ∧ I p) (hd : s p = false) :
    h.parallelPoint hs hp = headPoint (h.head_parallelDart hs hp hd) :=
  dif_neg (by simp [hd])

/-- The dart of the point beside a point. -/
theorem fst_parallelPoint {p : Point P.count} (hp : A p ∧ I p) :
    (h.parallelPoint hs hp).1 = P.parallelDart s A I p := by
  cases hu : s p
  · rw [h.parallelPoint_of_down hs hp hu]
    rfl
  · rw [h.parallelPoint_of_up hs hp hu]
    rfl

/-- Equal points have equal points beside them. -/
theorem parallelPoint_congr {p q : Point P.count} (e : p = q) (hp : A p ∧ I p)
    (hq : A q ∧ I q) : h.parallelPoint hs hp = h.parallelPoint hs hq := by
  subst e
  rfl

/-- Different points have different points beside them. -/
theorem parallelPoint_inj {p q : Point P.count} {hp : A p ∧ I p} {hq : A q ∧ I q}
    (e : h.parallelPoint hs hp = h.parallelPoint hs hq) : p = q := by
  have hd : P.parallelDart s A I p = P.parallelDart s A I q := by
    rw [← h.fst_parallelPoint hs hp, ← h.fst_parallelPoint hs hq, e]
  have hsd : s p = s q := by
    cases h1 : s p <;> cases h2 : s q <;> try rfl
    · rw [h.parallelPoint_of_down hs hp h1, h.parallelPoint_of_up hs hq h2] at e
      exact absurd e.symm (tailPoint_ne_headPoint _ _)
    · rw [h.parallelPoint_of_up hs hp h1, h.parallelPoint_of_down hs hq h2] at e
      exact absurd e (tailPoint_ne_headPoint _ _)
  refine eq_of_upperGap (s := s) ?_ hsd
  by_cases hrp : P.IsCutRim A I p <;> by_cases hrq : P.IsCutRim A I q
  · simp only [parallelDart, if_pos hrp, if_pos hrq, hsd] at hd
    split_ifs at hd
    · injection (cutEquiv P).injective ((C.cut P).next.injective hd)
    · injection (cutEquiv P).injective ((C.cut P).next⁻¹.injective hd)
  · obtain ⟨r, hr, -⟩ := h.exists_parallelDart_eq_along hs hrp
    rw [hr, parallelDart_of_not_rim hrq] at hd
    simp at hd
  · obtain ⟨r, hr, -⟩ := h.exists_parallelDart_eq_along hs hrq
    rw [hr, parallelDart_of_not_rim hrp] at hd
    simp at hd
  · simpa [parallelDart_of_not_rim hrp, parallelDart_of_not_rim hrq] using hd

/-- The flip of a head is a tail. -/
theorem flipPoint_headPoint {d : Fin (C.cut P).size} (hd : P.discHeadMark s A I d)
    (hd' : P.discTailMark s A I ((C.cut P).flip d)) :
    (runPattern (h.isRunMarking hs)).flipPoint (headPoint hd) = tailPoint hd' :=
  reversePoint_headPoint _ _ _ ((C.cut P).flip_ne d) hd hd'

/-- Off the rim the parallel follows the flips. -/
theorem flipPoint_parallelPoint {p : Point P.count} (hr : ¬ P.IsCutRim A I p) (hp : A p ∧ I p)
    (hq : A (P.flipPoint p) ∧ I (P.flipPoint p)) :
    (runPattern (h.isRunMarking hs)).flipPoint (h.parallelPoint hs hp) = h.parallelPoint hs hq := by
  suffices key : ∀ {a b : Point P.count}, b = P.flipPoint a → ¬ P.IsCutRim A I a →
      s a = false →
      ∀ (ha : A a ∧ I a) (hb : A b ∧ I b), (runPattern (h.isRunMarking hs)).flipPoint
        (h.parallelPoint hs ha) = h.parallelPoint hs hb by
    cases hd : s p
    · exact key rfl hr hd hp hq
    · rw [← key (P.flipPoint_flipPoint p).symm
        (fun e => hr ((isCutRim_congr (circleSetoid_left _ _ p)).2 e)) (by rw [hs.flip, hd]; rfl)
        hq hp, flipPoint_flipPoint]
  rintro a b rfl hra hd ha hb
  have hu : s (P.flipPoint a) = true := by rw [hs.flip, hd]; rfl
  have e : (C.cut P).flip (P.parallelDart s A I a) = P.parallelDart s A I (P.flipPoint a) := by
    rw [parallelDart_of_not_rim hra,
      parallelDart_of_not_rim fun e => hra ((isCutRim_congr (circleSetoid_left _ _ a)).2 e),
      cut_flip, upperGap_flipPoint hs]
    rfl
  rw [h.parallelPoint_of_down hs ha hd, h.parallelPoint_of_up hs hb hu,
    h.flipPoint_headPoint hs _ (e ▸ h.tail_parallelDart hs hb hu)]
  exact tailPoint_congr e _ _

/-- The parallel follows the gluing. -/
theorem gluePoint_parallelPoint {p : Point P.count} (hp : A p ∧ I p)
    (hq : A (P.gluePoint p) ∧ I (P.gluePoint p)) :
    (runPattern (h.isRunMarking hs)).gluePoint (h.parallelPoint hs hp) =
      h.parallelPoint hs hq := by
  by_cases hk : C.kind p.1 = .glued
  swap
  · rw [Pattern.gluePoint_eq_self _
      (by rw [h.fst_parallelPoint hs hp, kind_parallelDart]; exact hk)]
    exact h.parallelPoint_congr hs (P.gluePoint_eq_self hk).symm hp hq
  suffices key : ∀ {a b : Point P.count}, b = P.gluePoint a → C.kind a.1 = .glued →
      s a = false →
      ∀ (ha : A a ∧ I a) (hb : A b ∧ I b), (runPattern (h.isRunMarking hs)).gluePoint
        (h.parallelPoint hs ha) = h.parallelPoint hs hb by
    cases hd : s p
    · exact key rfl hk hd hp hq
    · rw [← key (P.gluePoint_gluePoint p).symm (by rw [fst_gluePoint, C.kind_glue, hk])
        (by rw [hs.glue p hk, hd]; rfl) hq hp, gluePoint_gluePoint]
  rintro a b rfl hka hd ha hb
  have hu : s (P.gluePoint a) = true := by rw [hs.glue a hka, hd]; rfl
  have hx : (C.cut P).glue (cutEquiv P (.seg (P.upperGap s a))) =
      cutEquiv P (.seg (P.upperGap s (P.gluePoint a))) := by
    rw [cut_glue, upperGap_gluePoint hs hka, cutGlue,
      if_pos ((congrArg C.kind (fst_upperGap a)).trans hka)]
    rfl
  have hkd : (C.cut P).kind (P.parallelDart s A I a) = .glued := (kind_parallelDart a).trans hka
  have e : (C.cut P).glue (P.parallelDart s A I a) = P.parallelDart s A I (P.gluePoint a) := by
    by_cases hr : P.IsCutRim A I a
    · have hr' := (isCutRim_congr (circleSetoid_right _ _ a)).1 hr
      rw [parallelDart, if_pos hr, if_neg (by simp [hd])] at hkd ⊢
      rw [parallelDart, if_pos hr', if_pos hu, ← hx]
      have hnext := (C.cut P).next_glue_next _ hkd
      rw [← next_apply, ← next_apply, Perm.inv_def, Equiv.apply_symm_apply] at hnext
      exact hnext.symm
    · rw [parallelDart_of_not_rim hr,
        parallelDart_of_not_rim fun e => hr ((isCutRim_congr (circleSetoid_right _ _ a)).2 e), hx]
  rw [h.parallelPoint_of_down hs ha hd, h.parallelPoint_of_up hs hb hu]
  refine (reversePoint_headPoint _ _ _ (((C.cut P).glue_ne_iff _).2 hkd) _
    (e ▸ h.tail_parallelDart hs hb hu)).trans (tailPoint_congr e _ _)

/-- The parallel follows the arcs. -/
theorem arc_parallelPoint {p : Point P.count} (hp : A p ∧ I p)
    (hq : A (P.arc p) ∧ I (P.arc p)) :
    (runPattern (h.isRunMarking hs)).arc (h.parallelPoint hs hp) = h.parallelPoint hs hq := by
  suffices key : ∀ {a b : Point P.count}, b = P.arc a → s a = false →
      ∀ (ha : A a ∧ I a) (hb : A b ∧ I b), (runPattern (h.isRunMarking hs)).arc
        (h.parallelPoint hs ha) = h.parallelPoint hs hb by
    cases hd : s p
    · exact key rfl hd hp hq
    · rw [← key (P.arc_arc p).symm (by rw [hs.arc, hd]; rfl) hq hp, Pattern.arc_arc]
  rintro a b rfl hd ha hb
  have hu : s (P.arc a) = true := by rw [hs.arc, hd]; rfl
  rw [h.parallelPoint_of_down hs ha hd, h.parallelPoint_of_up hs hb hu]
  show (h.isRunMarking hs).markArc _ = _
  let R : P.CutDart → P.CutDart → Prop := fun u v => P.discBand s A I u ∧ v = P.cutNext u
  have h2 : Relation.ReflTransGen R (.along a)
      ((cutEquiv P).symm (P.parallelDart s A I (P.arc a))) := by
    refine .head ⟨Or.inl ⟨hd, Or.inl ha.1⟩, rfl⟩ ?_
    show Relation.ReflTransGen R (.seg (P.arc a).place) _
    by_cases hr : P.IsCutRim A I (P.arc a)
    · obtain ⟨q, hq⟩ := h.exists_above hs hr hu
      refine .head ⟨⟨_, hr, upperGap_of_up hu⟩, rfl⟩ ?_
      rw [parallelDart_up hr hu hq, Equiv.symm_apply_apply,
        P.cutNext_seg_eq_along ((P.gapBefore_eq_iff).1 hq.symm).1
          ((P.gapBefore_eq_iff).1 hq.symm).2]
    · rw [parallelDart_of_not_rim hr, upperGap_of_up hu, Equiv.symm_apply_apply]
  have h1 : Relation.ReflTransGen R (P.cutNext ((cutEquiv P).symm (P.parallelDart s A I a)))
      ((cutEquiv P).symm (P.parallelDart s A I (P.arc a))) := by
    by_cases hr : P.IsCutRim A I a
    · obtain ⟨r, hq⟩ := h.exists_below hs hr hd
      rw [parallelDart_down hr hd hq, Equiv.symm_apply_apply]
      show Relation.ReflTransGen R (.seg (P.arc r).place) _
      refine .head ⟨⟨a, hr, (upperGap_of_down hd).trans hq⟩, rfl⟩ ?_
      rwa [P.cutNext_seg_eq_along ((P.gapBefore_eq_iff).1 hq).1 ((P.gapBefore_eq_iff).1 hq).2]
    · rwa [parallelDart_of_not_rim hr, upperGap_of_down hd, Equiv.symm_apply_apply,
        P.cutNext_seg_eq_along rfl rfl]
  obtain ⟨n, hn, hb'⟩ : ∃ n, P.cutNext^[n + 1] ((cutEquiv P).symm (P.parallelDart s A I a)) =
      (cutEquiv P).symm (P.parallelDart s A I (P.arc a)) ∧ ∀ j < n,
      P.discBand s A I (P.cutNext^[j + 1] ((cutEquiv P).symm (P.parallelDart s A I a))) := by
    have key : ∀ u v, Relation.ReflTransGen R u v →
        ∃ n, P.cutNext^[n] u = v ∧ ∀ j < n, P.discBand s A I (P.cutNext^[j] u) := by
      intro u v huv
      induction huv using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨0, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      | head huw _ ih =>
        obtain ⟨hu', rfl⟩ := huw
        obtain ⟨n, hn, hb'⟩ := ih
        refine ⟨n + 1, hn, fun j hj => ?_⟩
        cases j with
        | zero => exact hu'
        | succ j => exact hb' j (Nat.lt_of_succ_lt_succ hj)
    exact key _ _ h1
  have hnext : ∀ k, ((C.cut P).next ^ k) (P.parallelDart s A I a) =
      cutEquiv P (P.cutNext^[k] ((cutEquiv P).symm (P.parallelDart s A I a))) := fun k => by
    rw [Perm.coe_pow, ← iterate_cut_next, Equiv.apply_symm_apply]
  refine IsRunMarking.markArc_headPoint_eq _ _ _ (n := n) ?_ fun j hj => ?_
  · rw [hnext, hn, Equiv.apply_symm_apply]
  · rw [hnext, discBandMark, Equiv.symm_apply_apply]
    exact hb' j hj

/-- On the rim the flip of the point is in a new lake. -/
theorem exists_flip_eq_beside {p : Point P.count} (hr : P.IsCutRim A I p) (hp : A p ∧ I p) :
    ∃ r, ((runPattern (h.isRunMarking hs)).flipPoint (h.parallelPoint hs hp)).1 =
      cutEquiv P (.beside r) ∧ C.kind r.1 = C.kind p.1 := by
  obtain ⟨r, he, hk⟩ := h.exists_parallelDart_eq_along hs hr
  exact ⟨r, by rw [fst_flipPoint, h.fst_parallelPoint hs hp, he, cut_flip]; rfl, hk⟩

/-- A flip that is again a point beside the disc is off the rim. -/
theorem not_isCutRim_of_flip_eq {p q : Point P.count} {hp : A p ∧ I p} {hq : A q ∧ I q}
    (e : (runPattern (h.isRunMarking hs)).flipPoint (h.parallelPoint hs hp) =
      h.parallelPoint hs hq) : ¬ P.IsCutRim A I p := fun hr => by
  obtain ⟨r, he, -⟩ := h.exists_flip_eq_beside hs hr hp
  rw [e, h.fst_parallelPoint hs hq] at he
  by_cases hrq : P.IsCutRim A I q
  · obtain ⟨r', hr', -⟩ := h.exists_parallelDart_eq_along hs hrq
    simp [hr'] at he
  · simp [parallelDart_of_not_rim hrq] at he

/-- **All points of the parallel** are beside points of the disc, or are flips of these. -/
theorem exists_parallelPoint (z : Point (runPattern (h.isRunMarking hs)).count) :
    ∃ p, ∃ hp : A p ∧ I p, z = h.parallelPoint hs hp ∨
      (z = (runPattern (h.isRunMarking hs)).flipPoint (h.parallelPoint hs hp) ∧
        P.IsCutRim A I p) := by
  have key : ∀ (d : Fin (C.cut P).size) (hd : P.discTailMark s A I d),
      ∃ p, ∃ hp : A p ∧ I p, tailPoint hd = h.parallelPoint hs hp ∨
        (tailPoint hd = (runPattern (h.isRunMarking hs)).flipPoint (h.parallelPoint hs hp) ∧
          P.IsCutRim A I p) := by
    intro d hd
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    have hu : P.discTail s A I u := by simpa [discTailMark] using hd
    rcases u with x | q | r
    · obtain ⟨p, hA, hr, hup, rfl⟩ := hu
      have hp : A p ∧ I p := ⟨hA, h.side_of_not_isCutRim hA hr (Setoid.refl' _ p)⟩
      refine ⟨p, hp, Or.inl ?_⟩
      rw [h.parallelPoint_of_up hs hp hup]
      exact tailPoint_congr (by rw [parallelDart_of_not_rim hr, upperGap_of_up hup]) _ _
    · obtain ⟨p, hA, hr, hI, hup, hpq⟩ := hu
      refine ⟨p, ⟨hA, hI⟩, Or.inl ?_⟩
      rw [h.parallelPoint_of_up hs ⟨hA, hI⟩ hup]
      exact tailPoint_congr (parallelDart_up hr hup hpq).symm _ _
    · obtain ⟨p, hA, hr, hI, hd', hpr⟩ := hu
      refine ⟨p, ⟨hA, hI⟩, Or.inr ⟨?_, hr⟩⟩
      have e : (C.cut P).flip (P.parallelDart s A I p) = cutEquiv P (.beside r) := by
        rw [parallelDart_down hr hd' hpr, cut_flip]
        rfl
      rw [h.parallelPoint_of_down hs ⟨hA, hI⟩ hd', h.flipPoint_headPoint hs _ (e ▸ hd)]
      exact tailPoint_congr e.symm _ _
  rcases eq_tailPoint_or_headPoint z with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · exact key d hd
  · have ht : P.discTailMark s A I ((C.cut P).flip d) := ((h.isRunMarking hs).tail_flip d).2 hd
    have e : headPoint hd = (runPattern (h.isRunMarking hs)).flipPoint (tailPoint ht) :=
      ((runPattern (h.isRunMarking hs)).flipPoint_flipPoint (headPoint hd)).symm.trans
        (congrArg _ (h.flipPoint_headPoint hs hd ht))
    obtain ⟨p, hp, hz | ⟨hz, -⟩⟩ := key _ ht
    · by_cases hr : P.IsCutRim A I p
      · exact ⟨p, hp, Or.inr ⟨e.trans (by rw [hz]), hr⟩⟩
      · have hq : A (P.flipPoint p) ∧ I (P.flipPoint p) :=
          ⟨(h.flip p).2 hp.1, h.side_of_not_isCutRim hp.1 hr (circleSetoid_left _ _ p)⟩
        exact ⟨_, hq, Or.inl (e.trans (by rw [hz, h.flipPoint_parallelPoint hs hr hp hq]))⟩
    · exact ⟨p, hp, Or.inl (e.trans (by rw [hz, flipPoint_flipPoint]))⟩

/-- A frontier side seen from the new lake: the lake runs on beside it. -/
theorem lake_step {a r : Point P.count} (hA : A a) (hI : ¬ I a) (hd : s a = false)
    (har : P.gapBefore a = (P.arc r).place) :
    P.discBand s A I (.beside r) ∧
      P.gapBefore (P.turnStep a) = (P.arc (P.arc (P.flipPoint r))).place := by
  obtain ⟨p, q, hp, hq, h1, h2⟩ := upperGap_of_down hd ▸ h.strip a hA hI
  obtain rfl := eq_of_gapBefore_eq hq
  obtain rfl := Pattern.place_injective (hp.trans har)
  rw [P.arc_arc] at h1 h2
  have hw : (P.arc q).place = P.gapBefore r := ((P.gapBefore_eq_iff).2
    ⟨h1.symm, by simp only [Point.place, Fin.val_succ]; omega⟩).symm
  refine ⟨⟨P.arc q, by rw [hs.arc, hd]; rfl, hw, Or.inl (h.frontier_arc ⟨hA, hI⟩)⟩, ?_⟩
  rw [turnStep, ← flipGap_place, hw, P.arc_arc, ← P.flipGap_flipGap (P.flipPoint r).place,
    flipGap_place, P.flipPoint_flipPoint]

/-- **The arc in a new lake** from the flip of a rim point crossed upwards runs beside frontier
sides to the flip of the next point with a side kept. -/
theorem arc_lake_parallelPoint {p : Point P.count} (hr : P.IsCutRim A I p) (hp : A p ∧ I p)
    (hu : s p = true) :
    ∃ k, ∃ hk : A (P.turnStep^[k] (P.flipPoint p)) ∧ I (P.turnStep^[k] (P.flipPoint p)),
      (∀ j < k, ¬ I (P.turnStep^[j] (P.flipPoint p))) ∧
      P.IsCutRim A I (P.turnStep^[k] (P.flipPoint p)) ∧
      (runPattern (h.isRunMarking hs)).arc
          ((runPattern (h.isRunMarking hs)).flipPoint (h.parallelPoint hs hp)) =
        (runPattern (h.isRunMarking hs)).flipPoint (h.parallelPoint hs hk) := by
  obtain ⟨q, hq⟩ := h.exists_above hs hr hu
  have hhead : P.discHead s A I (.beside q) := ⟨p, hp.1, hr, hp.2, hu, hq⟩
  have hhead' : P.discHeadMark s A I (cutEquiv P (.beside q)) := by
    simpa [discHeadMark] using hhead
  have hflip : (runPattern (h.isRunMarking hs)).flipPoint (h.parallelPoint hs hp) =
      headPoint hhead' := by
    have e : (C.cut P).flip (cutEquiv P (.beside q)) = P.parallelDart s A I p := by
      rw [parallelDart_up hr hu hq, cut_flip]
      rfl
    have := h.flipPoint_headPoint hs hhead' (e ▸ h.tail_parallelDart hs hp hu)
    rw [tailPoint_congr e _ (h.tail_parallelDart hs hp hu), ← h.parallelPoint_of_up hs hp hu]
      at this
    rw [← this]
    exact (runPattern (h.isRunMarking hs)).flipPoint_flipPoint (headPoint hhead')
  have lake : ∀ n a r, A a → P.IsCutRim A I a → s a = false →
      P.gapBefore a = (P.arc r).place →
      (∀ j < n, P.discBand s A I (P.cutNext^[j] (.beside r))) →
      ¬ P.discBand s A I (P.cutNext^[n] (.beside r)) →
      ∃ k r', A (P.turnStep^[k] a) ∧ I (P.turnStep^[k] a) ∧
        (∀ j < k, ¬ I (P.turnStep^[j] a)) ∧ P.IsCutRim A I (P.turnStep^[k] a) ∧
        s (P.turnStep^[k] a) = false ∧ P.gapBefore (P.turnStep^[k] a) = (P.arc r').place ∧
        P.cutNext^[n] (.beside r) = .beside r' := by
    intro n
    induction n with
    | zero =>
      intro a r hA hra hd har _ hn
      exact ⟨0, r, hA, not_not.1 fun hI => hn (h.lake_step hs hA hI hd har).1,
        fun j hj => absurd hj (Nat.not_lt_zero j), hra, hd, har, rfl⟩
    | succ n ih =>
      intro a r hA hra hd har hb hn
      by_cases hI : I a
      · exact absurd (hb 0 n.succ_pos)
          (h.not_band_of_tail hs (u := .beside r) ⟨a, hA, hra, hI, hd, har⟩)
      · obtain ⟨-, hgap⟩ := h.lake_step hs hA hI hd har
        have hf := h.frontier_arc ⟨hA, hI⟩
        obtain ⟨k, r', h1, h2, h3, h4, h5, h6, h7⟩ := ih (P.turnStep a) (P.arc (P.flipPoint r))
          ((h.flip _).2 hf.1)
          ((isCutRim_congr (circleSetoid_left _ _ (P.arc a))).1 ⟨_, Setoid.refl' _ _, hf⟩)
          (by rw [turnStep, hs.flip, hs.arc, hd]; rfl) hgap
          (fun j hj => hb (j + 1) (Nat.succ_lt_succ hj)) hn
        refine ⟨k + 1, r', h1, h2, fun j hj => ?_, h4, h5, h6, h7⟩
        cases j with
        | zero => exact hI
        | succ j => exact h3 j (Nat.lt_of_succ_lt_succ hj)
  set K := returnTime (C.cut P).next (fun e => ¬ P.discBandMark s A I e)
    ⟨cutEquiv P (.beside q), (h.isRunMarking hs).not_band_of_head hhead'⟩ with hK
  have hnext : ∀ n, ((C.cut P).next ^ n) (cutEquiv P (.beside q)) =
      cutEquiv P (P.cutNext^[n] (.beside q)) := fun n => by
    rw [Perm.coe_pow, iterate_cut_next]
  have hbelow : ∀ j < K, P.discBand s A I (P.cutNext^[j + 1] (.beside q)) := fun j hj =>
    not_not.1 fun hn => not_mem_of_le_returnTime (π := (C.cut P).next)
      (P := fun e => ¬ P.discBandMark s A I e)
      (a := ⟨cutEquiv P (.beside q), (h.isRunMarking hs).not_band_of_head hhead'⟩)
      (Nat.succ_pos j) hj (by rwa [hnext, discBandMark, Equiv.symm_apply_apply])
  have hlast : ¬ P.discBand s A I (P.cutNext^[K + 1] (.beside q)) := by
    have := (firstReturn (C.cut P).next (fun e => ¬ P.discBandMark s A I e)
      ⟨cutEquiv P (.beside q), (h.isRunMarking hs).not_band_of_head hhead'⟩).2
    simp only [firstReturn, hnext, discBandMark, Equiv.symm_apply_apply] at this
    exact this
  have hgap : P.gapBefore (P.flipPoint p) = (P.arc (P.arc (P.flipPoint q))).place := by
    rw [← flipGap_place, hq, P.arc_arc, ← P.flipGap_flipGap (P.flipPoint q).place,
      flipGap_place,
      P.flipPoint_flipPoint]
  obtain ⟨k, r', h1, h2, h3, h4, h5, h6, h7⟩ := lake K (P.flipPoint p) (P.arc (P.flipPoint q))
    ((h.flip p).2 hp.1) ((isCutRim_congr (circleSetoid_left _ _ p)).1 hr)
    (by rw [hs.flip, hu]; rfl) hgap hbelow hlast
  refine ⟨k, ⟨h1, h2⟩, h3, h4, ?_⟩
  have e : (C.cut P).flip (P.parallelDart s A I (P.turnStep^[k] (P.flipPoint p))) =
      cutEquiv P (.beside r') := by
    rw [parallelDart_down h4 h5 h6, cut_flip]
    rfl
  have ht : P.discTailMark s A I (cutEquiv P (.beside r')) := by
    rw [discTailMark, Equiv.symm_apply_apply]
    exact ⟨P.turnStep^[k] (P.flipPoint p), h1, h4, h2, h5, h6⟩
  rw [hflip, h.parallelPoint_of_down hs ⟨h1, h2⟩ h5, h.flipPoint_headPoint hs _ (e ▸ ht)]
  refine ((h.isRunMarking hs).markArc_headPoint_eq hhead' ht (n := K) ?_ fun j hj => ?_).trans
    (tailPoint_congr e.symm _ _)
  · rw [hnext, ← h7]
    rfl
  · rw [hnext, discBandMark, Equiv.symm_apply_apply]
    exact hbelow j hj

end IsCutBandDisc

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
