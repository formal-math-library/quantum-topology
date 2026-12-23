/-
The gaps above the rest of the surface beside a band disc, in the double.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.DoubleRecord
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LayerCorners
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LayerRecord
import Canon.Lemmas.NormalSurfaces.Knottedness.RestComponents
import Canon.Lemmas.NormalSurfaces.Knottedness.RestJunctions

/-!
# The gaps above the rest of the surface

Outside a band disc let the surface run parallel above, with the same orientation. In the cut along
the double the segments at the gaps above these points follow the points: the flip, the other end
of the arc and the gluing correspond. When a plate is glued to the receivers of the group over the
disc alone, each point beside the disc is at a corner of the plate, and the gaps joined by the
plate to one receiver are exactly the gaps above the rest of the surface.

## Main results

* `PatternedComplex.Pattern.IsDouble.exists_isCorner`: points beside the disc are at corners.
* `PatternedComplex.Pattern.IsDouble.exists_isCorner_succ`: those with one corner follow.
* `PatternedComplex.Pattern.IsDouble.plateSetoid_iff_exists`: the gaps that are joined.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles Finset

variable {C : PatternedComplex} {P Q : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

namespace IsBallRim

variable (hA : P.IsBallRim s A)
  (hlayer : ∀ p, ¬ A p → P.HasParallelAbove s p ∧ s (P.upperMate s p) = s p)
include hA hlayer

/-- Outside the disc the gaps above are parallel. -/
theorem isParallelGap_of_notMem (hN : P.IsNormal) {p : Point P.count} (hp : ¬ A p) :
    P.IsParallelGap (P.upperGap s p) := by
  refine hN.isParallelGap_upperGap hA.coorient fun q hq => (hlayer q fun hq' => hp ?_).1
  exact (Iff.of_eq (circleSetoid_le (r := Setoid.ker A) (fun r => propext (hA.disc.arc r).symm)
    (fun r => propext (hA.disc.flip r).symm) hq)).2 hq'

omit hA in
/-- Outside the disc a point is told by the gap above it. -/
theorem eq_of_upperGap_eq_of_notMem {p q : Point P.count} (hp : ¬ A p)
    (e : P.upperGap s p = P.upperGap s q) : q = p :=
  eq_of_upperGap_eq (fun hi => by
    have := (upperMate_spec hi).2.1
    rw [(hlayer p hp).2] at this
    simp at this) e

end IsBallRim

namespace IsDouble

variable (h : Q.IsDouble P) (hs : P.IsCoorientation s)
include h hs

/-- The segment above a point flips to the one above the flipped point. -/
theorem flip_seg_upperGap (p : Point P.count) :
    (C.cut Q).flip (cutEquiv Q (.seg (h.outerGap (P.upperGap s p)))) =
      cutEquiv Q (.seg (h.outerGap (P.upperGap s (P.flipPoint p)))) := by
  rw [show cutEquiv Q (.seg (h.outerGap (P.upperGap s p))) = h.dartMap (cutEquiv P
    (.seg (P.upperGap s p))) from (h.dartMap_cutEquiv (.seg (P.upperGap s p))).symm,
    h.isPartMap_dartMap.flip,
    cut_flip_seg, ← upperGap_flipPoint hs, h.dartMap_cutEquiv]
  rfl

/-- The segment above a point is glued to the one above the glued point. -/
theorem glue_seg_upperGap (p : Point P.count) :
    (C.cut Q).glue (cutEquiv Q (.seg (h.outerGap (P.upperGap s p)))) =
      cutEquiv Q (.seg (h.outerGap (P.upperGap s (P.gluePoint p)))) := by
  rw [show cutEquiv Q (.seg (h.outerGap (P.upperGap s p))) = h.dartMap (cutEquiv P
    (.seg (P.upperGap s p))) from (h.dartMap_cutEquiv (.seg (P.upperGap s p))).symm,
    h.isPartMap_dartMap.glue, cut_glue]
  by_cases hk : C.kind p.1 = .glued
  · rw [upperGap_gluePoint hs hk, cutGlue, if_pos (by rw [kind_upperGap, hk]), h.dartMap_cutEquiv]
    rfl
  · rw [P.gluePoint_eq_self hk, cutGlue, if_neg (by rwa [kind_upperGap]), h.dartMap_cutEquiv]
    rfl

/-- Across a strip the segment above a point meets the one above the other end of the arc. -/
theorem next_next_seg_upperGap {p : Point P.count} (hp : P.IsParallelGap (P.upperGap s p)) :
    (C.cut Q).next ((C.cut Q).next (cutEquiv Q (.seg (h.outerGap (P.upperGap s p))))) =
      cutEquiv Q (.seg (h.outerGap (P.upperGap s (P.arc p)))) := by
  rw [show cutEquiv Q (.seg (h.outerGap (P.upperGap s p))) = h.dartMap (cutEquiv P
    (.seg (P.upperGap s p))) from (h.dartMap_cutEquiv (.seg (P.upperGap s p))).symm,
    h.isPartMap_dartMap.next,
    h.isPartMap_dartMap.next, isBundleClosed_parallelGaps.next_next_seg (mem_parallelGaps.2 hp),
    ← upperGap_arc hs hp.isStrip, h.dartMap_cutEquiv]
  rfl

/-- A receiver goes on to the segment above the point beside the frontier. -/
theorem next_glue_along {f : Point P.count} (hf : P.IsFrontier A f) (hd : s f = false) :
    (C.cut Q).next ((C.cut Q).glue (h.dartMap (cutEquiv P (.along f)))) =
      cutEquiv Q (.seg (h.outerGap (P.upperGap s (P.gluePoint f)))) := by
  rw [h.isPartMap_dartMap.glue, cut_glue, cutGlue, if_pos hf.kind_eq, h.isPartMap_dartMap.next,
    cut_next, h.dartMap_cutEquiv]
  show cutEquiv Q (.seg (h.outerGap (P.arc (P.gluePoint (P.arc f))).place)) = _
  rw [P.arc_gluePoint, P.arc_arc,
    upperGap_of_up (s := s) (p := P.gluePoint f) (by rw [hs.glue f hf.kind_eq, hd]; rfl)]

omit hs

variable (hA : P.IsBallRim s A)
  (hlayer : ∀ p, ¬ A p → P.HasParallelAbove s p ∧ s (P.upperMate s p) = s p)
  (hN : P.IsNormal)
include hA hlayer hN

/-- The gaps above the rest of the surface are parallel in the double. -/
theorem isParallelGap_of_notMem {p : Point P.count} (hp : ¬ A p) :
    Q.IsParallelGap (h.outerGap (P.upperGap s p)) :=
  (h.isParallelGap_outerGap_iff _).2 (hA.isParallelGap_of_notMem hlayer hN hp)

open scoped Classical in
/-- The segments at these gaps are in the product part of the double. -/
theorem seg_mem_productDarts {p : Point P.count} (hp : ¬ A p) :
    cutEquiv Q (.seg (h.outerGap (P.upperGap s p))) ∈
      (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) := by
  rw [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps, Equiv.symm_apply_apply]
  exact h.isParallelGap_of_notMem hA hlayer hN hp

variable {r : (C.cut P).CapRecord} (hr : P.IsRimRecord s A r) {D : (C.cut Q).PlateData}
  {e : Fin ((r.mapDarts h.dartMap).out.length + ((r.mapDarts h.dartMap).lakes : ℕ)) →
    Fin D.sides} (hnum : D.IsNumbering (r.mapDarts h.dartMap) e)
include hr hnum

omit hA hlayer hN in
/-- Each frontier side gives a receiver of a numbered side. -/
theorem exists_side_eq {f : Point P.count} (hf : P.IsFrontier A f) (hd : s f = false) :
    ∃ k : Fin ((r.mapDarts h.dartMap).out.length + ((r.mapDarts h.dartMap).lakes : ℕ)),
      (k : ℕ) < r.out.length ∧ r.out[(k : ℕ)]? = some (cutEquiv P (.along f)) ∧
      D.side (e k) = some ((C.cut Q).glue (h.dartMap (cutEquiv P (.along f)))) := by
  obtain ⟨k, hk, ek⟩ := List.getElem_of_mem ((hr.mem_out _).2 ⟨f, hf, hd, rfl⟩)
  refine ⟨⟨k, ?_⟩, hk, by simp [hk, ek], ?_⟩
  · simp [CapRecord.mapDarts]
    omega
  · rw [hnum.side_eq]
    simp [CapRecord.mapDarts, hk, ek]

/-- **A point beside the disc is at a corner of the plate**, after a receiver or before it. -/
theorem exists_isCorner {p : Point P.count} (hp : ¬ A p) (hgp : A (P.gluePoint p)) :
    ∃ (k : Fin ((r.mapDarts h.dartMap).out.length + ((r.mapDarts h.dartMap).lakes : ℕ))) (f : _),
      r.out[(k : ℕ)]? = some (cutEquiv P (.along f)) ∧ P.IsFrontier A f ∧ s f = false ∧
      ((f = P.gluePoint p ∧
          D.IsCorner (e k, 1) (cutEquiv Q (.seg (h.outerGap (P.upperGap s p))))) ∨
        (f = P.arc (P.gluePoint p) ∧
          D.IsCorner (e k, 3) (cutEquiv Q (.seg (h.outerGap (P.upperGap s p)))))) := by
  have hfr : P.IsFrontier A (P.gluePoint p) := ⟨hgp, by rwa [P.gluePoint_gluePoint]⟩
  cases hsp : s (P.gluePoint p)
  · obtain ⟨k, -, hk, hks⟩ := h.exists_side_eq hr hnum hfr hsp
    refine ⟨k, _, hk, hfr, hsp, .inl ⟨rfl, _, hks, ?_⟩⟩
    show (C.cut Q).next _ = _
    rw [h.next_glue_along hA.coorient hfr hsp, P.gluePoint_gluePoint]
  · have hfr' := hA.isFrontier_arc hfr
    have hsp' : s (P.arc (P.gluePoint p)) = false := by rw [hA.coorient.arc, hsp]; rfl
    obtain ⟨k, -, hk, hks⟩ := h.exists_side_eq hr hnum hfr' hsp'
    refine ⟨k, _, hk, hfr', hsp', .inr ⟨rfl, _, hks, ?_⟩⟩
    show (C.cut Q).next ((C.cut Q).next ((C.cut Q).next _)) = _
    rw [h.next_glue_along hA.coorient hfr' hsp', h.next_next_seg_upperGap hA.coorient
      (hA.isParallelGap_of_notMem hlayer hN hfr'.2), P.arc_gluePoint, P.arc_arc,
      P.gluePoint_gluePoint]

omit hlayer hN in
/-- The sides of the plate along a chain go round as its corners do: the corner after a quad leads
to the next numbered side. -/
theorem exists_succ_of_rimCornerSetoid (hG : C.IsGoodStage)
    (hchain : ((C.cut P).unglue hA.isUngluable_rimRegions).IsOuterChain r.out
      (decide ((r.lakes : ℕ) = 0)))
    {k : Fin ((r.mapDarts h.dartMap).out.length + ((r.mapDarts h.dartMap).lakes : ℕ))}
    {f w : Point P.count} (hk : r.out[(k : ℕ)]? = some (cutEquiv P (.along f)))
    (hw : P.IsFrontier A w) (hfw : P.rimCornerSetoid A f w) (hne : w ≠ f) :
    ∃ k' : Fin ((r.mapDarts h.dartMap).out.length + ((r.mapDarts h.dartMap).lakes : ℕ)),
      r.out[(k' : ℕ)]? = some (cutEquiv P (.along (P.arc w))) ∧ D.succ (e k) = e k' := by
  obtain ⟨hf, -⟩ := IsBallRim.frontier_of_getElem? hr.mem_out hk
  have hlen : (r.mapDarts h.dartMap).out.length + ((r.mapDarts h.dartMap).lakes : ℕ) =
      r.out.length + (r.lakes : ℕ) := by simp [CapRecord.mapDarts]
  refine ⟨⟨_, Nat.mod_lt ((k : ℕ) + 1) k.pos⟩, ?_, hnum.succ_eq k⟩
  show r.out[((k : ℕ) + 1) % _]? = _
  rw [congrArg (fun m => ((k : ℕ) + 1) % m) hlen]
  by_cases hl : ((k : ℕ) + 1) % (r.out.length + (r.lakes : ℕ)) < r.out.length
  swap
  · exact absurd (hA.eq_of_rimCornerSetoid_last hchain hr.mem_out hG hk (not_lt.1 hl) hw hfw) hne
  obtain ⟨g, hg, -, eg⟩ := (hr.mem_out _).1 (List.getElem_mem hl)
  have hg' := (List.getElem?_eq_getElem hl).trans (congrArg some eg)
  obtain ⟨hcg, hgne⟩ := hA.rimCornerSetoid_next hchain hr.mem_out hk hg'
  rw [hg', hA.eq_of_rimCornerSetoid ⟨hf.1, .inr hf⟩ ⟨hw.1, .inr hw⟩
    ⟨(hA.isFrontier_arc hg).1, .inr (hA.isFrontier_arc hg)⟩ hfw hcg hne hgne, P.arc_arc]

/-- **Two points beside the disc with one corner are at the corners between a side of the plate and
the next one.** -/
theorem exists_isCorner_succ (hG : C.IsGoodStage)
    (hchain : ((C.cut P).unglue hA.isUngluable_rimRegions).IsOuterChain r.out
      (decide ((r.lakes : ℕ) = 0)))
    {p q : Point P.count} (hp : ¬ A p) (hq : ¬ A q) (hfp : P.IsFrontier A (P.gluePoint p))
    (hfq : P.IsFrontier A (P.gluePoint q)) (hne : p ≠ q)
    (hc : P.rimCornerSetoid A (P.gluePoint p) (P.gluePoint q))
    (hsp : s (P.gluePoint p) = false) :
    ∃ k k', D.IsCorner (e k, 1) (cutEquiv Q (.seg (h.outerGap (P.upperGap s p)))) ∧
      D.IsCorner (e k', 3) (cutEquiv Q (.seg (h.outerGap (P.upperGap s q)))) ∧
      D.succ (e k) = e k' := by
  obtain ⟨k, f, hk, -, hd, ⟨rfl, hck⟩ | ⟨rfl, -⟩⟩ :=
    h.exists_isCorner hA hlayer hN hr hnum hp hfp.1
  swap
  · rw [hA.coorient.arc, hsp] at hd
    cases hd
  have hne' : P.gluePoint q ≠ P.gluePoint p := fun e' => hne (P.gluePoint.injective e').symm
  obtain ⟨l, hl, hsucc⟩ :=
    h.exists_succ_of_rimCornerSetoid hA hr hnum hG hchain hk hfq hc hne'
  obtain ⟨k', f', hk', -, hd', ⟨rfl, -⟩ | ⟨rfl, hck'⟩⟩ :=
    h.exists_isCorner hA hlayer hN hr hnum hq hfq.1
  · rw [hA.apply_eq_not_of_rimCornerSetoid ⟨hfp.1, .inr hfp⟩ ⟨hfq.1, .inr hfq⟩ hc hne',
      hsp] at hd'
    cases hd'
  have hnodup : r.out.Nodup := List.Pairwise.imp (S := (· ≠ ·))
    (fun {o o'} hd (e' : o = o') => hd List.mem_cons_self (e' ▸ List.mem_cons_self))
    (List.nodup_flatMap.1 hchain.nodup).2
  refine ⟨k, k', hck, hck', hsucc.trans (congrArg e (Fin.ext ?_))⟩
  exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 hl).1 hnodup).1 (hl.trans hk'.symm)

omit hlayer hN in
/-- Where the corner after a quad ends in a lake, the next side is a lake. -/
theorem side_succ_eq_none
    (hchain : ((C.cut P).unglue hA.isUngluable_rimRegions).IsOuterChain r.out
      (decide ((r.lakes : ℕ) = 0)))
    {k : Fin ((r.mapDarts h.dartMap).out.length + ((r.mapDarts h.dartMap).lakes : ℕ))}
    {f w : Point P.count} (hk : r.out[(k : ℕ)]? = some (cutEquiv P (.along f))) (hw : A w)
    (hwk : C.kind w.1 = .lake) (hfw : P.rimCornerSetoid A f w) :
    D.side (D.succ (e k)) = none := by
  obtain ⟨hf, -⟩ := IsBallRim.frontier_of_getElem? hr.mem_out hk
  have hlen : (r.mapDarts h.dartMap).out.length + ((r.mapDarts h.dartMap).lakes : ℕ) =
      r.out.length + (r.lakes : ℕ) := by simp [CapRecord.mapDarts]
  rw [hnum.succ_eq, hnum.side_eq, List.getElem?_eq_none_iff]
  by_contra hl
  have hl' : ((k : ℕ) + 1) % (r.out.length + (r.lakes : ℕ)) < r.out.length := by
    simpa [CapRecord.mapDarts, hlen] using hl
  obtain ⟨g, hg, -, eg⟩ := (hr.mem_out _).1 (List.getElem_mem hl')
  obtain ⟨hcg, hgne⟩ := hA.rimCornerSetoid_next hchain hr.mem_out hk
    ((List.getElem?_eq_getElem hl').trans (congrArg some eg))
  have hne : ∀ {u}, P.IsFrontier A u → w ≠ u := fun hu e' => by
    rw [e', hu.kind_eq] at hwk
    cases hwk
  exact hne (hA.isFrontier_arc hg) (hA.eq_of_rimCornerSetoid ⟨hf.1, .inr hf⟩ ⟨hw, .inl hwk⟩
    ⟨(hA.isFrontier_arc hg).1, .inr (hA.isFrontier_arc hg)⟩ hfw hcg (hne hf) hgne)

omit hlayer hN in
/-- Where the corner before a quad ends in a lake, the previous side is a lake. -/
theorem side_symm_eq_none
    (hchain : ((C.cut P).unglue hA.isUngluable_rimRegions).IsOuterChain r.out
      (decide ((r.lakes : ℕ) = 0)))
    {k : Fin ((r.mapDarts h.dartMap).out.length + ((r.mapDarts h.dartMap).lakes : ℕ))}
    {f w : Point P.count} (hk : r.out[(k : ℕ)]? = some (cutEquiv P (.along f))) (hw : A w)
    (hwk : C.kind w.1 = .lake) (hfw : P.rimCornerSetoid A (P.arc f) w) :
    D.side (D.succ.symm (e k)) = none := by
  obtain ⟨hf, -⟩ := IsBallRim.frontier_of_getElem? hr.mem_out hk
  have hf' := hA.isFrontier_arc hf
  obtain ⟨l, hel⟩ : ∃ l, D.succ.symm (e k) = e l :=
    (hnum.sameCycle_iff k _).1 (Equiv.Perm.sameCycle_symm_apply_right.2 (.refl _ _))
  rw [hel, hnum.side_eq, List.getElem?_eq_none_iff]
  by_contra hl
  have hl' : (l : ℕ) < r.out.length := by simpa [CapRecord.mapDarts] using hl
  obtain ⟨g, hg, -, eg⟩ := (hr.mem_out _).1 (List.getElem_mem hl')
  have hg' := (List.getElem?_eq_getElem hl').trans (congrArg some eg)
  have hlk : (k : ℕ) = ((l : ℕ) + 1) % (r.out.length + (r.lakes : ℕ)) := by
    have e' := hnum.injective ((D.succ.symm_apply_eq.1 hel).trans (hnum.succ_eq l))
    simpa [CapRecord.mapDarts] using congrArg Fin.val e'
  obtain ⟨hcg, hgne⟩ := hA.rimCornerSetoid_next hchain hr.mem_out hg' (hlk ▸ hk)
  have hne : ∀ {u}, P.IsFrontier A u → w ≠ u := fun hu e' => by
    rw [e', hu.kind_eq] at hwk
    cases hwk
  exact hne hg (hA.eq_of_rimCornerSetoid ⟨hf'.1, .inr hf'⟩ ⟨hw, .inl hwk⟩ ⟨hg.1, .inr hg⟩ hfw
    (Setoid.symm' _ hcg) (hne hf') hgne.symm)

variable (hR : Q.HasBundlePlates D)
include hR

open scoped Classical in
/-- The gap of a receiver is the gap above the point beside it. -/
theorem dartGap_receiver {f : Point P.count} (hf : P.IsFrontier A f) (hd : s f = false)
    (hedge : ∀ d, ∀ i j : Fin (Q.count d), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) :
    dartGap ((cutEquiv Q).symm ((C.cut Q).glue (h.dartMap (cutEquiv P (.along f))))) =
      h.outerGap (P.upperGap s (P.gluePoint f)) := by
  obtain ⟨k, -, -, hks⟩ := h.exists_side_eq hr hnum hf hd
  refine CutDart.seg.inj ((cutEquiv Q).injective ((hR.next_receiver hks ?_).symm.trans
    (h.next_glue_along hA.coorient hf hd)))
  rw [← (isBundleClosed_parallelGaps.isProductSet hedge).next_mem_productDarts_iff,
    h.next_glue_along hA.coorient hf hd]
  exact h.seg_mem_productDarts hA hlayer hN hf.2

open scoped Classical in
/-- A bundle step leads from a gap above the rest of the surface to another one. -/
private theorem exists_above_of_isBundleStep
    (hedge : ∀ d, ∀ i j : Fin (Q.count d), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) {p : Point P.count}
    (hp : ¬ A p) {z : Place Q.count} (hstep : Q.IsBundleStep (h.outerGap (P.upperGap s p)) z) :
    ∃ q, ¬ A q ∧ h.outerGap (P.upperGap s q) = z := by
  have hs := hA.coorient
  have hB := isBundleClosed_parallelGaps (P := Q)
  let G : Point P.count → Place Q.count := fun p => h.outerGap (P.upperGap s p)
  have hinj : ∀ {y p}, cutEquiv Q (.seg y) = cutEquiv Q (.seg (G p)) → y = G p := fun e' =>
    CutDart.seg.inj ((cutEquiv Q).injective e')
  obtain ⟨hy, hz, hyz⟩ := hstep
  rcases hyz with rfl | rfl | ⟨hk, rfl⟩
  · exact ⟨_, fun e' => hp ((hA.disc.flip p).1 e'),
      (hinj ((cut_flip_seg _).symm.trans (h.flip_seg_upperGap hs p))).symm⟩
  · exact ⟨_, fun e' => hp ((hA.disc.arc p).1 e'),
      (hinj ((hB.next_next_seg (mem_parallelGaps.2 hy)).symm.trans
        (h.next_next_seg_upperGap hs (hA.isParallelGap_of_notMem hlayer hN hp)))).symm⟩
  · have ez : Q.glueGap (G p) = G (P.gluePoint p) := hinj (by
      rw [← h.glue_seg_upperGap hs, cut_glue, cutGlue, if_pos hk]
      rfl)
    refine ⟨_, fun hgp => ?_, ez.symm⟩
    obtain ⟨k, f, -, -, -, hc⟩ := h.exists_isCorner hA hlayer hN hr hnum hp hgp
    obtain ⟨i, hi⟩ : ∃ i, D.IsCorner i (cutEquiv Q (.seg (G p))) :=
      hc.elim (fun c => ⟨_, c.2⟩) fun c => ⟨_, c.2⟩
    refine glue_notMem_of_isCorner hedge hR hi (h.seg_mem_productDarts hA hlayer hN hp) ?_
    rw [h.glue_seg_upperGap hs, hB.mem_productDarts_iff, mem_parallelGaps,
      Equiv.symm_apply_apply]
    exact Eq.mp (congrArg Q.IsParallelGap ez) hz

omit hr hnum hR in
/-- Gaps above neighbours outside the disc are joined by any plate. -/
private theorem plateSetoid_above {p q : Point P.count} (hp : ¬ A p) (hq : ¬ A q)
    (hpq : q = P.arc p ∨ q = P.flipPoint p ∨ q = P.gluePoint p) :
    Q.plateSetoid D (h.outerGap (P.upperGap s p)) (h.outerGap (P.upperGap s q)) := by
  have hs := hA.coorient
  have hB := isBundleClosed_parallelGaps (P := Q)
  let G : Point P.count → Place Q.count := fun p => h.outerGap (P.upperGap s p)
  have hinj : ∀ {y p}, cutEquiv Q (.seg y) = cutEquiv Q (.seg (G p)) → y = G p := fun e' =>
    CutDart.seg.inj ((cutEquiv Q).injective e')
  have hpar : ∀ {p}, ¬ A p → Q.IsParallelGap (G p) := fun hp =>
    h.isParallelGap_of_notMem hA hlayer hN hp
  refine plateSetoid_of_bundleSetoid ?_
  rcases hpq with rfl | rfl | rfl
  · refine .rel _ _ ⟨hpar hp, hpar hq, .inr (.inl (hinj ?_).symm)⟩
    rw [← hB.next_next_seg (mem_parallelGaps.2 (hpar hp)),
      h.next_next_seg_upperGap hs (hA.isParallelGap_of_notMem hlayer hN hp)]
  · refine .rel _ _ ⟨hpar hp, hpar hq, .inl (hinj ?_).symm⟩
    rw [← cut_flip_seg, h.flip_seg_upperGap hs]
  · by_cases hk : C.kind p.1 = .glued
    · have hk' : C.kind (G p).1 = .glued := (kind_upperGap p).trans hk
      refine .rel _ _ ⟨hpar hp, hpar hq, .inr (.inr ⟨hk', (hinj ?_).symm⟩)⟩
      rw [← h.glue_seg_upperGap hs, cut_glue, cutGlue, if_pos hk']
      rfl
    · rw [P.gluePoint_eq_self hk]

open scoped Classical in
/-- **The gaps joined to a receiver by the plate are those above the rest of the surface.** -/
theorem plateSetoid_iff_exists
    (hedge : ∀ d, ∀ i j : Fin (Q.count d), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
    (hP : P.IsConnected)
    (honly : ∀ i a, D.side i = some a →
      a ∈ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) →
      ∃ o ∈ r.out, (C.cut Q).glue (h.dartMap o) = a)
    {f₀ : Point P.count} (hf₀ : P.IsFrontier A f₀) (hd₀ : s f₀ = false) (y : Place Q.count) :
    Q.plateSetoid D (h.outerGap (P.upperGap s (P.gluePoint f₀))) y ↔
      ∃ p, ¬ A p ∧ h.outerGap (P.upperGap s p) = y := by
  have hs := hA.coorient
  have hB := isBundleClosed_parallelGaps (P := Q)
  let G : Point P.count → Place Q.count := fun p => h.outerGap (P.upperGap s p)
  have hinj : ∀ {y p}, cutEquiv Q (.seg y) = cutEquiv Q (.seg (G p)) → y = G p := fun e' =>
    CutDart.seg.inj ((cutEquiv Q).injective e')
  have hpar : ∀ {p}, ¬ A p → Q.IsParallelGap (G p) := fun hp =>
    h.isParallelGap_of_notMem hA hlayer hN hp
  let T : Place Q.count → Prop := fun y => ∃ p, ¬ A p ∧ G p = y
  have hbundle : ∀ y z, Q.IsBundleStep y z → T y → T z := by
    rintro _ z hyz ⟨p, hp, rfl⟩
    exact h.exists_above_of_isBundleStep hA hlayer hN hr hnum hR hedge hp hyz
  have hsymm : ∀ y z, Q.IsBundleStep y z → Q.IsBundleStep z y := by
    rintro y z ⟨hy, hz, rfl | rfl | ⟨hk, rfl⟩⟩
    · exact ⟨hz, hy, .inl (Q.flipGap_flipGap y).symm⟩
    · exact ⟨hz, hy, .inr (.inl (hy.isStrip.stripMate.2).symm)⟩
    · exact ⟨hz, hy, .inr (.inr ⟨(C.kind_glue y.1).trans hk, (Q.glueGap_glueGap y).symm⟩)⟩
  have hT : ∀ y z, Q.plateSetoid D y z → (T y ↔ T z) := by
    intro y z hyz
    induction hyz with
    | rel y z hyz =>
      rcases hyz with hb | ⟨hy, hz, i, l, a, b, -, ha, hb, rfl, rfl⟩
      · exact ⟨hbundle _ _ hb, hbundle _ _ (hsymm _ _ hb)⟩
      have key : ∀ {i a}, D.side i = some a →
          Q.IsParallelGap (dartGap ((cutEquiv Q).symm a)) →
          T (dartGap ((cutEquiv Q).symm a)) := fun {i a} ha hy => by
        obtain ⟨o, ho, rfl⟩ := honly i a ha
          ((hB.mem_productDarts_iff _).2 (mem_parallelGaps.2 hy))
        obtain ⟨f, hf, hd, rfl⟩ := (hr.mem_out o).1 ho
        exact ⟨_, hf.2, (h.dartGap_receiver hA hlayer hN hr hnum hR hf hd hedge).symm⟩
      exact iff_of_true (key ha hy) (key hb hz)
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine ⟨fun hy => (hT _ _ hy).1 ⟨_, hf₀.2, rfl⟩, ?_⟩
  rintro ⟨p, hp, rfl⟩
  have hrecv : ∀ {f}, P.IsFrontier A f → s f = false →
      Q.plateSetoid D (G (P.gluePoint f₀)) (G (P.gluePoint f)) := fun {f} hf hd => by
    obtain ⟨k, -, -, hk⟩ := h.exists_side_eq hr hnum hf hd
    obtain ⟨k₀, -, -, hk₀⟩ := h.exists_side_eq hr hnum hf₀ hd₀
    show Q.plateSetoid D (h.outerGap _) (h.outerGap _)
    rw [← h.dartGap_receiver hA hlayer hN hr hnum hR hf₀ hd₀ hedge,
      ← h.dartGap_receiver hA hlayer hN hr hnum hR hf hd hedge]
    refine plateSetoid_of_sameCycle ((hnum.sameCycle_iff k₀ _).2 ⟨k, rfl⟩) hk₀ hk ?_ ?_
    · rw [h.dartGap_receiver hA hlayer hN hr hnum hR hf₀ hd₀ hedge]
      exact hpar hf₀.2
    · rw [h.dartGap_receiver hA hlayer hN hr hnum hR hf hd hedge]
      exact hpar hf.2
  have hrel : ∀ {p q}, ¬ A p → ¬ A q → (q = P.arc p ∨ q = P.flipPoint p ∨ q = P.gluePoint p) →
      Q.plateSetoid D (G p) (G q) := fun {p q} hp hq hpq =>
    h.plateSetoid_above hA hlayer hN hp hq hpq
  let U : Point P.count → Prop := fun q => A q ∨ Q.plateSetoid D (G (P.gluePoint f₀)) (G q)
  have step : ∀ u v, (v = P.arc u ∨ v = P.flipPoint u ∨ v = P.gluePoint u) → U u → U v := by
    intro u v huv hu
    by_cases hv : A v
    · exact .inl hv
    by_cases hu' : A u
    · have hvu : v = P.gluePoint u := by
        rcases huv with rfl | rfl | e'
        · exact absurd ((hA.disc.arc u).2 hu') hv
        · exact absurd ((hA.disc.flip u).2 hu') hv
        · exact e'
      have hgv : A (P.gluePoint v) := by rwa [hvu, P.gluePoint_gluePoint]
      obtain ⟨k, f, -, hf, hd, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ :=
        h.exists_isCorner hA hlayer hN hr hnum hv hgv
      · have := hrecv hf hd
        rw [P.gluePoint_gluePoint] at this
        exact .inr this
      · refine .inr ((Q.plateSetoid D).trans' (hrecv hf hd) (hrel hf.2 hv (.inl ?_)))
        rw [P.arc_gluePoint, P.arc_arc, P.gluePoint_gluePoint]
    · exact .inr ((Q.plateSetoid D).trans' (hu.resolve_left hu') (hrel hu' hv huv))
  suffices key : ∀ u v, Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) u v → (U u ↔ U v) from
    ((key _ _ (hP (P.gluePoint f₀) p)).1 (.inr ((Q.plateSetoid D).refl' _))).resolve_left hp
  intro u v huv
  induction huv with
  | rel u v huv =>
    refine ⟨step u v huv, step v u ?_⟩
    rcases huv with rfl | rfl | rfl
    exacts [.inl (P.arc_arc u).symm, .inr (.inl (P.flipPoint_flipPoint u).symm),
      .inr (.inr (P.gluePoint_gluePoint u).symm)]
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end IsDouble

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
