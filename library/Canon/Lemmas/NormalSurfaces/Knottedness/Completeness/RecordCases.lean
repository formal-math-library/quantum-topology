/-
The groups collapsed in one step.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.DoubleLeaf
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallDouble
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TableMarks
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PurgeExists
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TopLayerEnds

/-!
# The groups collapsed in one step

A best surface has a layer, a band disc with a point without a parallel sheet above, or none. In
the first case the ball over the layer is the only group to be collapsed: it is received along
arcs in the bundle, and it holds all classes that do not receive it and all end lakes. In the
second case the groups with largest nodes over the end lakes are collapsed, none into the bundle.
In both cases the classes inside the groups are leaves and get no marks when the chain is unglued:
at end lakes they are classes of inward gaps. The test of the classes that receive the ball over
a layer is taken with the ball.

## Main definitions

* `PatternedComplex.Pattern.IsLayerRecord`: the group over a layer.
* `PatternedComplex.Pattern.IsDouble.IsStepGroups`: the groups of one step.

## Main results

* `PatternedComplex.Pattern.IsLayerRecord.seg_mem_or_mem_class`: the other classes are inside.
* `PatternedComplex.Pattern.IsDouble.exists_stepGroups`: the groups exist.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Finset

variable {C : PatternedComplex} {P Q : C.Pattern} {s : Point P.count → Bool}

open scoped Classical in
variable (P) in
/-- The group over a layer: it is glued along arcs into the bundle, it takes in what is glued to
the bundle from outside, and its classes are leaves without new marks. -/
structure IsLayerRecord (r : (C.cut P).CapRecord) : Prop where
  /-- The node is kept by the rotation. -/
  rot_mem : ∀ d ∈ r.node, (C.cut P).rot d ∈ r.node
  /-- The node is kept by the flip. -/
  flip_mem : ∀ d ∈ r.node, (C.cut P).flip d ∈ r.node
  /-- The group has a chain. -/
  out_ne_nil : r.out ≠ []
  /-- The chain is on the rim of the node. -/
  out_mem : ∀ o ∈ r.out, o ∈ r.node ∧ (C.cut P).glue o ∉ r.node
  /-- The node meets a crossed edge. -/
  exists_seg : ∃ x, 0 < P.count x.1 ∧ cutEquiv P (.seg x) ∈ r.node
  /-- The chain is outside the bundle. -/
  out_notMem : ∀ o ∈ r.out, o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)
  /-- The receivers are edges along arcs in the bundle. -/
  receivers : ∀ o ∈ r.out, (∃ p, (C.cut P).glue o = cutEquiv P (.along p)) ∧
    (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)
  /-- What is glued to the bundle from outside is in the node. -/
  frontier : ∀ d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps),
    (C.cut P).glue d ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      (C.cut P).glue d ∈ r.node
  /-- The classes in the node are leaves. -/
  leaf : ∀ (hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)) y,
    P.IsParallelGap y → cutEquiv P (.seg y) ∈ r.node →
      P.baseEuler (univ.filter fun z => P.bundleSetoid y z) = 1 ∧
        ((C.cut P).unglue hV.isUngluable_frontier).verticalMarks
          (P.bundleVerticals (univ.filter fun z => P.bundleSetoid y z)) < 8
  /-- With the chain unglued their frontier gets no mark. -/
  unmarked : ∀ (hW : (C.cut P).IsUngluable ((C.cut P).chainDarts r.out)), ∀ d ∈ r.node,
    d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
    (C.cut P).glue d ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      ((C.cut P).unglue hW).mark d = false
  /-- The group may be collapsed. -/
  collapsible : (C.cut P).IsCollapsible ∅ r

namespace IsLayerRecord

variable {r : (C.cut P).CapRecord} (hr : P.IsLayerRecord r)
include hr

/-- A dart of a region of the chain is glued where the receiver of the region is, in any product
part. -/
theorem glue_mem_productDarts {o d : Fin (C.cut P).size} (ho : o ∈ r.out) (hdo : d ∈ regionQuad o)
    {V : Finset (Fin (C.cut P).size)} (hV : (C.cut P).IsProductSet V)
    (hg : (C.cut P).glue o ∈ (C.cut P).productDarts V) :
    (C.cut P).glue d ∈ (C.cut P).productDarts V := by
  have hk : (C.cut P).kind o = .glued := by
    by_contra hk
    exact hr.out_notMem o ho ((C.cut P).glue_eq_self hk ▸ (hr.receivers o ho).2)
  have step : ∀ e, (C.cut P).kind e = .glued →
      (C.cut P).glue e ∈ (C.cut P).productDarts V →
        (C.cut P).glue ((C.cut P).next e) ∈ (C.cut P).productDarts V := fun e he hge => by
    have e' := hV.next_mem_productDarts_iff ((C.cut P).glue ((C.cut P).next e))
    exact e'.1 ((show (C.cut P).next ((C.cut P).glue ((C.cut P).next e)) = (C.cut P).glue e from
      (C.cut P).next_glue_next e he).symm ▸ hge)
  have h₁ : (C.cut P).kind ((C.cut P).next o) = .glued := by
    rw [next_apply, (C.cut P).kind_next, hk]
  have h₂ : (C.cut P).kind ((C.cut P).next ((C.cut P).next o)) = .glued := by
    rw [next_apply, (C.cut P).kind_next, h₁]
  simp only [regionQuad, List.mem_cons, List.not_mem_nil, or_false] at hdo
  rcases hdo with rfl | rfl | rfl | rfl
  exacts [hg, step _ hk hg, step _ h₁ (step _ hk hg), step _ h₂ (step _ h₁ (step _ hk hg))]

open scoped Classical in
/-- **Every class that does not receive the group is in the node.** -/
theorem seg_mem_or_mem_class (hN : P.IsNormal) (hs : P.IsCoorientation s) (hP : P.IsConnected)
    (hn : ¬ C.IsNull (P.signedCount s)) {y : Place P.count} (hy : P.IsParallelGap y) :
    cutEquiv P (.seg y) ∈ r.node ∨ ∃ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).productDarts
      (P.bundleVerticals (univ.filter fun z => P.bundleSetoid y z)) := by
  have hc : ∀ {x}, P.IsParallelGap x → P.IsBundleClosed (univ.filter fun z => P.bundleSetoid x z) :=
    fun {x} hx => isBundleClosed_of_mem_bundleClasses
      (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩)
  -- the node and the receiving classes
  let W : Fin (C.cut P).size → Prop := fun d => ∃ x, P.IsParallelGap x ∧
    d ∈ (C.cut P).productDarts (P.bundleVerticals (univ.filter fun z => P.bundleSetoid x z)) ∧
    ∃ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).productDarts
      (P.bundleVerticals (univ.filter fun z => P.bundleSetoid x z))
  let U : Fin (C.cut P).size → Prop := fun d => d ∈ r.node ∨ W d
  have hout : ∀ o ∈ r.out, W ((C.cut P).glue o) := fun o ho => by
    have hb := (hr.receivers o ho).2
    rw [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps] at hb
    have hm : (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals (univ.filter fun z =>
        P.bundleSetoid (dartGap ((cutEquiv P).symm ((C.cut P).glue o))) z)) :=
      ((hc hb).mem_productDarts_iff _).2 (mem_filter.2 ⟨mem_univ _, Setoid.refl' _ _⟩)
    exact ⟨_, hb, hm, o, ho, hm⟩
  have hU : ∀ d, U d → U ((C.cut P).rot d) ∧ U ((C.cut P).flip d) ∧ U ((C.cut P).glue d) := by
    rintro d (hd | ⟨x, hx, hd, hrx⟩)
    · refine ⟨.inl (hr.rot_mem d hd), .inl (hr.flip_mem d hd), ?_⟩
      rcases hr.collapsible.glue_mem_or (fun o ho => (hr.out_mem o ho).1) hd with hg | ⟨o, ho, hdo⟩
      · exact .inl hg
      · obtain ⟨x, hx, hm, hox⟩ := hout o ho
        exact .inr ⟨x, hx,
          hr.glue_mem_productDarts ho hdo ((hc hx).isProductSet hN.edge_once) hm, hox⟩
    · refine ⟨.inr ⟨x, hx, (IsProductSet.rot_mem_productDarts_iff d).2 hd, hrx⟩,
        .inr ⟨x, hx, (((hc hx).isProductSet hN.edge_once).flip_mem_productDarts_iff d).2 hd, hrx⟩,
        ?_⟩
      by_cases hg : (C.cut P).glue d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)
      · rw [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps] at hg
        exact .inr ⟨x, hx, (hc hx).glue_mem_productDarts hN.edge_once hd hg, hrx⟩
      · exact .inl (hr.frontier d
          (productDarts_bundleVerticals_subset (hc hx).parallel hd) hg)
  obtain ⟨z, hz, hzr⟩ := hr.exists_seg
  obtain ⟨p, q, -, hq, -⟩ := hy y (Setoid.refl' _ _)
  have hpos : 0 < P.count y.1 :=
    lt_of_lt_of_eq (Nat.lt_of_le_of_lt (Nat.zero_le _) q.2.2)
      (congrArg P.count (P.gapBefore_eq_iff.1 hq).1)
  refine (hs.seg_mem_of_closed hP hn hU hz hpos (.inl hzr)).imp_right ?_
  rintro ⟨x, hx, hyc, o, ho, hox⟩
  rw [(hc hx).mem_productDarts_iff, Equiv.symm_apply_apply] at hyc
  have hxy := (mem_filter.1 hyc).2
  refine ⟨o, ho, ?_⟩
  rw [show (univ.filter fun z => P.bundleSetoid y z) = univ.filter fun z => P.bundleSetoid x z from
    filter_congr fun z _ => ⟨Setoid.trans' _ hxy, Setoid.trans' _ (Setoid.symm' _ hxy)⟩]
  exact hox

end IsLayerRecord

/-- The segments of the quads over end lakes and of their partners are first or last. -/
theorem IsEndBall.index_of_seg_mem_frontierRegions {b : Bool} {K : Finset (Fin C.size)}
    {U : Point P.count → Prop} (hb : P.IsEndBall s K b U) {x : Place P.count}
    (hx : cutEquiv P (.seg x) ∈ P.frontierRegions K U) :
    x.2.1 = 0 ∨ x.2.1 = P.count x.1 := by
  have key : ∀ y : Place P.count, P.IsEndQuadDart K U (.seg y) →
      y.2.1 = 0 ∨ y.2.1 = P.count y.1 := by
    rintro y ⟨e, he, a, e' | e' | e' | e'⟩
    · obtain rfl := CutDart.seg.inj e'
      exact .inl rfl
    · obtain rfl := CutDart.seg.inj e'
      exact .inl rfl
    · cases e'
    · obtain rfl := CutDart.seg.inj e'
      obtain ⟨h₁, h₂⟩ := hb.arc_endPoint_spec he.1 a
      exact .inr (h₂.trans (congrArg P.count h₁).symm)
  rcases mem_frontierRegions.1 hx with hu | hu
  · exact key x hu
  · rw [cutGlue] at hu
    split at hu
    · rcases key _ hu with e | e <;> simp [P.count_glue] at e <;>
        have := x.2.2 <;> omega
    · exact key x hu

/-- **With the chain of an end ball unglued its classes get no mark.** -/
theorem IsEndRecord.mark_unglue_eq_false {r : (C.cut P).CapRecord} (hr : P.IsEndRecord s r)
    (hs : P.IsCoorientation s) (hG : C.IsGoodStage)
    (hW : (C.cut P).IsUngluable ((C.cut P).chainDarts r.out)) {d : Fin (C.cut P).size}
    (hd : d ∈ r.node) (hp : d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hg : (C.cut P).glue d ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    ((C.cut P).unglue hW).mark d = false := by
  obtain ⟨b, K, U, hb, hn, hout⟩ := hr
  have hF := hb.isUngluable_frontierRegions
  have hchain : ∀ x ∈ (C.cut P).chainDarts r.out, x ∈ P.frontierRegions K U := by
    have hquad : ∀ o ∈ r.out, o ∈ P.frontierRegions K U := fun o ho => by
      obtain ⟨e, he, rfl⟩ := (hout o).1 ho
      obtain ⟨a, -⟩ := he.2.2
      exact mem_frontierRegions.2 (.inl ⟨e, he, a, .inl rfl⟩)
    have hrim : ∀ o ∈ r.out, ∀ z ∈ regionQuad o, z ∈ P.frontierRegions K U := by
      intro o ho z hz
      simp only [regionQuad, List.mem_cons, List.not_mem_nil, or_false] at hz
      have h₁ := hF.next_mem _ (hquad o ho)
      rcases hz with e | e | e | e <;> rw [e]
      exacts [hquad o ho, h₁, hF.next_mem _ h₁, hF.next_mem _ (hF.next_mem _ h₁)]
    intro x hx
    simp only [chainDarts, mem_union, List.mem_toFinset, List.mem_flatMap, mem_image] at hx
    rcases hx with ⟨o, ho, hz⟩ | ⟨z, ⟨o, ho, hz⟩, rfl⟩
    exacts [hrim o ho x hz, hF.glue_mem _ (hrim o ho z hz)]
  have hk : (C.cut P).kind d = .glued := by
    by_contra hk
    rw [(C.cut P).glue_eq_self hk] at hg
    exact hg hp
  have hgap : P.IsParallelGap (dartGap ((cutEquiv P).symm d)) :=
    mem_parallelGaps.1 ((isBundleClosed_parallelGaps.mem_productDarts_iff d).1 hp)
  have hseg : cutEquiv P (.seg (dartGap ((cutEquiv P).symm d))) ∈ r.node := by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [Equiv.symm_apply_apply]
    rcases u with x | p | p
    · exact hd
    · show cutEquiv P (P.cutNext (.along p)) ∈ r.node
      rw [← cut_next, hn.next_mem]
      exact hd
    · cases (cut_kind P (.beside p)).symm.trans hk
  refine mark_unglue_eq_false_of_isInwardGap hW
    (fun e he => (marksOnSeams_cut hG.marksOnSeams _ e he).1) (t := fun p => s p ^^ b) ?_ ?_
    (fun e => hb.frontierRegions_notMem_productDarts (hchain d e) hp) hk
    (hn.isInwardGap hs hseg hgap)
  · cases b
    · simpa using hs
    · simpa using hs.not
  · intro x hx hin
    obtain ⟨p, q, hpx, hqx, -⟩ := hin
    obtain ⟨h₁, h₂⟩ := P.gapBefore_eq_iff.1 hqx
    have := lt_of_lt_of_eq q.2.2 (congrArg P.count h₁)
    have := congrArg (fun y : Place P.count => y.2.1) hpx
    simp only [Point.place, Fin.val_succ] at this
    rcases hb.index_of_seg_mem_frontierRegions (hchain _ hx) with e | e <;> omega

namespace IsDouble

variable (h : Q.IsDouble P)
include h

open scoped Classical in
/-- A dart is in a class exactly when its image is in the class of the double. -/
theorem dartMap_mem_class_iff {x : Place P.count} (hx : P.IsParallelGap x)
    (d : Fin (C.cut P).size) :
    h.dartMap d ∈ (C.cut Q).productDarts
        (Q.bundleVerticals (univ.filter fun v => Q.bundleSetoid (h.outerGap x) v)) ↔
      d ∈ (C.cut P).productDarts
        (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y)) := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [(isBundleClosed_of_mem_bundleClasses (mem_image.2 ⟨_, mem_filter.2
      ⟨mem_univ _, (h.isParallelGap_outerGap_iff x).2 hx⟩, rfl⟩)).mem_productDarts_iff,
    (isBundleClosed_of_mem_bundleClasses (mem_image.2
      ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩)).mem_productDarts_iff, h.dartMap_cutEquiv,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, h.dartGap_doubleDart]
  simp [h.bundleSetoid_outerGap_iff]

open scoped Classical in
/-- The groups collapsed in one step on the cut along a double: a collapse list with receivers as
asked of a list of leaves, off the cells between the copies, over all end lakes, with classes
inside that are leaves; either none is collapsed into the bundle and the band discs run parallel,
or all is glued to them that is glued to the bundle from outside. -/
structure IsStepGroups (hV : (C.cut Q).IsProductSet (Q.bundleVerticals Q.parallelGaps))
    (es : List (C.cut Q).CapRecord) : Prop where
  /-- The groups are a collapse list. -/
  collapse : (C.cut Q).IsCollapseList (Q.bundleVerticals Q.parallelGaps) es
  /-- The receivers are kept, and outside the bundle or along arcs in it. -/
  receivers : ∀ r ∈ es, (∀ o ∈ r.out, (C.cut Q).glue o ∈ (C.cut Q).keptDarts es) ∧
    ((∀ o ∈ r.out,
        (C.cut Q).glue o ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps)) ∨
      ((∀ o ∈ r.out, o ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps)) ∧
        ∀ o ∈ r.out, (∃ p, (C.cut Q).glue o = cutEquiv Q (.along p)) ∧
          (C.cut Q).glue o ∈ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps)))
  /-- The chains are outside the bundle. -/
  out_notMem : ∀ r ∈ es, ∀ o ∈ r.out,
    o ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps)
  /-- With a chain unglued the frontier of the classes inside gets no mark. -/
  unmarked : ∀ r ∈ es, ∀ (hW : (C.cut Q).IsUngluable ((C.cut Q).chainDarts r.out)), ∀ d ∈ r.node,
    d ∈ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) →
    (C.cut Q).glue d ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) →
      ((C.cut Q).unglue hW).mark d = false
  /-- No group holds a cell between the copies. -/
  disjoint_innerDarts : ∀ r ∈ es, Disjoint r.node h.innerDarts
  /-- The cells over the end lakes are in the groups. -/
  endLake : ∀ e, Q.IsEndLake e → cutEquiv Q (.seg ⟨e, 0⟩) ∉ (C.cut Q).keptDarts es
  /-- A receiver outside the bundle is glued to a region with an arc. -/
  along : ∀ r ∈ es, ∀ o ∈ r.out,
    (C.cut Q).glue o ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) →
    ∃ q, cutEquiv Q (.along q) = o ∨
      cutEquiv Q (.along q) = (C.cut Q).next ((C.cut Q).next o)
  /-- The classes inside the groups are leaves. -/
  leaf : ∀ r ∈ es, ∀ y, Q.IsParallelGap y → cutEquiv Q (.seg y) ∈ r.node →
    Q.baseEuler (univ.filter fun z => Q.bundleSetoid y z) = 1 ∧
      ((C.cut Q).unglue hV.isUngluable_frontier).verticalMarks
        (Q.bundleVerticals (univ.filter fun z => Q.bundleSetoid y z)) < 8
  /-- The classes that receive groups pass the test with the plates glued into them. -/
  test : ∀ rs, IsLeafList hV es rs → Q.HasUsefulReceivers es rs
  /-- No group goes into the bundle and the band discs run parallel, or the bundle is glued only
  to the groups and every class is inside, receives or lies between the copies. -/
  cases :
    ((∀ r ∈ es, ∀ o ∈ r.out,
        (C.cut Q).glue o ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps)) ∧
      ∀ t, Q.IsCoorientation t → ∀ A, Q.IsBandDisc t A → ∀ q, A q → Q.HasParallelAbove t q) ∨
    ((∀ d ∈ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps),
        (C.cut Q).glue d ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) →
          (C.cut Q).glue d ∉ (C.cut Q).keptDarts es) ∧
      ∀ y, Q.IsParallelGap y → cutEquiv Q (.seg y) ∈ (C.cut Q).keptDarts es →
        (∃ p, y = h.innerGap p) ∨ ∃ r ∈ es, ∃ o ∈ r.out, (C.cut Q).glue o ∈
          (C.cut Q).productDarts (Q.bundleVerticals (univ.filter fun z => Q.bundleSetoid y z)))

/-- A parallel gap in the image of a node comes from one in the node. -/
theorem exists_outerGap_of_seg_mem_image {N : Finset (Fin (C.cut P).size)} {y : Place Q.count}
    (hy : Q.IsParallelGap y) (hyN : cutEquiv Q (.seg y) ∈ N.image h.dartMap) :
    ∃ x, P.IsParallelGap x ∧ cutEquiv P (.seg x) ∈ N ∧ h.outerGap x = y := by
  obtain ⟨d, hd, hde⟩ := mem_image.1 hyN
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [h.dartMap_cutEquiv, EmbeddingLike.apply_eq_iff_eq] at hde
  rcases u with x | p | p <;> simp only [doubleDart] at hde
  · injection hde with hde
    exact ⟨x, (h.isParallelGap_outerGap_iff x).1 (hde ▸ hy), hd, hde⟩
  all_goals simp at hde

/-- No new mark on the frontier of the classes in a node gives none in its image. -/
theorem mark_unglue_mapDarts {r : (C.cut P).CapRecord}
    (hP : ∀ (hW : (C.cut P).IsUngluable ((C.cut P).chainDarts r.out)), ∀ d ∈ r.node,
      d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      (C.cut P).glue d ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
        ((C.cut P).unglue hW).mark d = false)
    (hW : (C.cut Q).IsUngluable ((C.cut Q).chainDarts (r.mapDarts h.dartMap).out))
    {d : Fin (C.cut Q).size} (hd : d ∈ (r.mapDarts h.dartMap).node)
    (hp : d ∈ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps))
    (hg : (C.cut Q).glue d ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps)) :
    ((C.cut Q).unglue hW).mark d = false := by
  classical
  have hf := h.isPartMap_dartMap
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
  rw [h.dartMap_mem_productDarts_iff] at hp
  rw [hf.glue, h.dartMap_mem_productDarts_iff] at hg
  have hmem : ∀ z, h.dartMap z ∈ (C.cut Q).chainDarts (r.mapDarts h.dartMap).out ↔
      z ∈ (C.cut P).chainDarts r.out := fun z => by
    show h.dartMap z ∈ (C.cut Q).chainDarts (r.out.map h.dartMap) ↔ _
    rw [hf.chainDarts_map, hf.injective.mem_finset_image]
  have hWP : (C.cut P).IsUngluable ((C.cut P).chainDarts r.out) :=
    ⟨fun z hz => hf.kind z ▸ hW.kind _ ((hmem z).2 hz),
      fun z hz => (hmem _).1 (hf.next z ▸ hW.next_mem _ ((hmem z).2 hz)),
      fun z hz => (hmem _).1 (hf.glue z ▸ hW.glue_mem _ ((hmem z).2 hz))⟩
  suffices key : ∀ W (hW : (C.cut Q).IsUngluable W),
      W = ((C.cut P).chainDarts r.out).image h.dartMap →
      ((C.cut Q).unglue hW).mark (h.dartMap x) = false from key _ hW (hf.chainDarts_map r.out)
  rintro W hW rfl
  exact ((hf.unglue hWP).mark x).trans (hP hWP x hx hp hg)

/-- A cell of the double is left by the image of a group exactly when it is outside the group. -/
theorem dartMap_mem_keptDarts_iff {r : (C.cut P).CapRecord} (d : Fin (C.cut P).size) :
    h.dartMap d ∈ (C.cut Q).keptDarts [r.mapDarts h.dartMap] ↔ d ∉ r.node := by
  simp [keptDarts, CapRecord.mapDarts, h.isPartMap_dartMap.injective.eq_iff]

/-- The image of the group over a layer takes in what is glued to the bundle from outside. -/
theorem glue_notMem_keptDarts {r : (C.cut P).CapRecord} (hr : P.IsLayerRecord r)
    {d : Fin (C.cut Q).size}
    (hd : d ∈ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps))
    (hg : (C.cut Q).glue d ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps)) :
    (C.cut Q).glue d ∉ (C.cut Q).keptDarts [r.mapDarts h.dartMap] := by
  have hf := h.isPartMap_dartMap
  by_cases hdi : d ∈ h.innerDarts
  · exact absurd (h.innerDarts_subset (h.glue_mem_innerDarts hdi)) hg
  obtain ⟨u, rfl⟩ := (cutEquiv Q).surjective d
  obtain ⟨v, rfl⟩ := (h.exists_doubleDart_iff u).2 hdi
  rw [← h.dartMap_cutEquiv, hf.glue, h.dartMap_mem_productDarts_iff] at hg
  rw [← h.dartMap_cutEquiv, h.dartMap_mem_productDarts_iff] at hd
  rw [← h.dartMap_cutEquiv, hf.glue, h.dartMap_mem_keptDarts_iff, not_not]
  exact hr.frontier _ hd hg

/-- The image of the group over a layer holds the cells over the end lakes. -/
theorem seg_endLake_notMem_keptDarts (hN : P.IsNormal) (hs : P.IsCoorientation s)
    (hP : P.IsConnected) (hn : ¬ C.IsNull (P.signedCount s)) {r : (C.cut P).CapRecord}
    (hr : P.IsLayerRecord r) {e : Fin C.size} (he : Q.IsEndLake e) :
    cutEquiv Q (.seg ⟨e, 0⟩) ∉ (C.cut Q).keptDarts [r.mapDarts h.dartMap] := by
  obtain ⟨z, hz, hzr⟩ := hr.exists_seg
  have hV' := (isBundleClosed_parallelGaps (P := P)).isProductSet hN.edge_once
  rw [← h.dartMap_seg_zero, h.dartMap_mem_keptDarts_iff]
  exact not_not.2 ((h.isEndLake_of_double he).seg_mem_of_receivers hs hP hn
    hV' hr.rot_mem hr.flip_mem (out := r.out.flatMap regionQuad)
    (fun d hd hnot =>
      (hr.collapsible.glue_mem_or (fun o ho => (hr.out_mem o ho).1) hd).resolve_right
        fun ⟨o, ho, hdo⟩ => hnot (List.mem_flatMap.2 ⟨o, ho, hdo⟩))
    (fun d hd => by
      obtain ⟨o, ho, hdo⟩ := List.mem_flatMap.1 hd
      exact hr.glue_mem_productDarts ho hdo hV' (hr.receivers o ho).2) hr.frontier hz hzr)

open scoped Classical in
/-- The groups of one step with a layer: the image of the group over the layer. -/
theorem isStepGroups_layer (hN : P.IsNormal) (hs : P.IsCoorientation s) (hP : P.IsConnected)
    (hn : ¬ C.IsNull (P.signedCount s))
    {hV : (C.cut Q).IsProductSet (Q.bundleVerticals Q.parallelGaps)}
    (hsteady : C.HasSteadyBridges) {r : (C.cut P).CapRecord} (hr : P.IsLayerRecord r)
    (htest : ∀ rs, IsLeafList hV [r.mapDarts h.dartMap] rs →
      Q.HasUsefulReceivers [r.mapDarts h.dartMap] rs) :
    h.IsStepGroups hV [r.mapDarts h.dartMap] := by
  have hf := h.isPartMap_dartMap
  have hmem := h.dartMap_mem_productDarts_iff
  have hkept := h.dartMap_mem_keptDarts_iff (r := r)
  have hin : ∀ o ∈ (r.mapDarts h.dartMap).out, (C.cut Q).glue o ∈
      (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) :=
    List.forall_mem_map.2 fun o ho => by
      rw [hf.glue, hmem]
      exact (hr.receivers o ho).2
  have hkeep : ∀ o ∈ (r.mapDarts h.dartMap).out,
      (C.cut Q).glue o ∈ (C.cut Q).keptDarts [r.mapDarts h.dartMap] :=
    List.forall_mem_map.2 fun o ho => by
      rw [hf.glue]
      exact (hkept _).2 (hr.out_mem o ho).2
  constructor
  · refine IsCollapseList.of_kept (List.pairwise_singleton _ _)
      (List.forall_mem_singleton.2 ⟨fun e => hr.out_ne_nil (List.map_eq_nil_iff.1 e),
        fun o ho => ⟨(hf.mapDarts_out_mem hr.out_mem o ho).1, hkeep o ho⟩⟩)
      (List.forall_mem_singleton.2 (hf.isCollapsible_mapDarts hr.collapsible _))
  · refine List.forall_mem_singleton.2 ⟨hkeep, .inr ⟨List.forall_mem_map.2 fun o ho => ?_,
      List.forall_mem_map.2 fun o ho => ?_⟩⟩
    · exact fun e => hr.out_notMem o ho ((hmem o).1 e)
    · obtain ⟨⟨p, hp⟩, hb⟩ := hr.receivers o ho
      rw [hf.glue, hmem, hp, h.dartMap_cutEquiv]
      exact ⟨⟨h.lower p, rfl⟩, hp ▸ hb⟩
  · exact List.forall_mem_singleton.2 (List.forall_mem_map.2 fun o ho e =>
      hr.out_notMem o ho ((hmem o).1 e))
  · exact List.forall_mem_singleton.2 fun hW _ =>
      h.mark_unglue_mapDarts hr.unmarked hW
  · exact List.forall_mem_singleton.2 (disjoint_left.2 fun d hd => by
      obtain ⟨u, -, rfl⟩ := mem_image.1 hd
      exact h.dartMap_notMem_innerDarts u)
  · exact fun e he => h.seg_endLake_notMem_keptDarts hN hs hP hn hr he
  · exact List.forall_mem_singleton.2 fun o ho hno => absurd (hin o ho) hno
  · refine List.forall_mem_singleton.2 fun y hy hyr => ?_
    obtain ⟨z, hz, hzr, rfl⟩ := h.exists_outerGap_of_seg_mem_image hy hyr
    have hVP := (isBundleClosed_parallelGaps (P := P)).isProductSet hN.edge_once
    exact h.leafTest_outerGap hsteady hVP hV (hr.leaf hVP z hz hzr)
  · exact htest
  · refine .inr ⟨fun d hd hg => ?_, fun y hy hyk => ?_⟩
    · exact h.glue_notMem_keptDarts hr hd hg
    · rcases h.eq_outerGap_or_innerGap y with ⟨z, rfl⟩ | ⟨p, rfl⟩
      swap
      · exact .inl ⟨p, rfl⟩
      have hz := (h.isParallelGap_outerGap_iff z).1 hy
      rw [show cutEquiv Q (.seg (h.outerGap z)) = h.dartMap (cutEquiv P (.seg z)) from
        (h.dartMap_cutEquiv (.seg z)).symm, hkept] at hyk
      obtain ⟨o, ho, hoz⟩ := (hr.seg_mem_or_mem_class hN hs hP hn hz).resolve_left hyk
      refine .inr ⟨_, List.mem_singleton.2 rfl, h.dartMap o, List.mem_map_of_mem ho, ?_⟩
      rw [hf.glue, h.dartMap_mem_class_iff hz]
      exact hoz

open scoped Classical in
/-- **The groups of one step exist**: the ball over a layer of a best surface, or the balls over
its end lakes, given these balls. -/
theorem exists_stepGroups (hG : C.IsGoodStage) (hbest : P.IsBestSurface s)
    {hV : (C.cut Q).IsProductSet (Q.bundleVerticals Q.parallelGaps)}
    (hrec : ∀ b K, P.IsEndLakes s b K → ∃ U, ∃ hb : P.IsEndBall s K b U,
      ∃ r : (C.cut P).CapRecord, P.IsEndNode hb r.node ∧
        (∀ o, o ∈ r.out ↔ ∃ e, P.IsExit K U e ∧ o = cutEquiv P (.seg ⟨C.flip e, 0⟩)) ∧
        (C.cut P).IsCollapsible ∅ r)
    (hlayer : ∀ t, P.IsCoorientation t → ∀ A, P.IsBandDisc t A →
      (∃ p, A p ∧ ¬ P.HasParallelAbove t p) → ∃ r, P.IsLayerRecord r ∧
        ∀ rs, IsLeafList hV [r.mapDarts h.dartMap] rs →
          Q.HasUsefulReceivers [r.mapDarts h.dartMap] rs) :
    ∃ es, h.IsStepGroups hV es := by
  have hs := hbest.coorientation
  have hconn := hbest.isLeast.isConnected
  by_cases hex : ∀ t, P.IsCoorientation t → ∀ A, P.IsBandDisc t A →
      ∀ p, A p → P.HasParallelAbove t p
  · obtain ⟨es, hcol, hend, hdis, -, hout, hlake⟩ :=
      h.exists_endRecords hs hconn (hbest.isLeast.not_isNull_count hG) hrec
    refine ⟨es, hcol _, fun r hr => ⟨fun o ho => (hout r hr o ho).1,
      .inl fun o ho => (hout r hr o ho).2.1⟩, fun r hr o ho => ?_, fun r hr hW d => ?_, hdis,
      hlake, fun r hr o ho _ => ?_,
      fun r hr y hy hyr => ?_,
      fun _ _ => hasUsefulReceivers_of_outside fun r hr o ho => (hout r hr o ho).2.1,
      .inl ⟨fun r hr o ho => (hout r hr o ho).2.1,
      fun t ht A hA q hq => h.hasParallelAbove_of_isBandDisc hs hex ht hA hq⟩⟩
    · obtain ⟨r₀, ⟨b, K, U, hb, -, hout₀⟩, rfl⟩ := hend r hr
      obtain ⟨o₀, ho₀, rfl⟩ := List.mem_map.1 ho
      rw [h.dartMap_mem_productDarts_iff]
      obtain ⟨e, he, rfl⟩ := (hout₀ o₀).1 ho₀
      exact seg_zero_notMem_productDarts
    · obtain ⟨r₀, hr₀, rfl⟩ := hend r hr
      exact h.mark_unglue_mapDarts
        (fun hW' d hd hp hg => hr₀.mark_unglue_eq_false hs hG hW' hd hp hg) hW
    · obtain ⟨q, hq⟩ := (hout r hr o ho).2.2
      exact ⟨q, .inr hq⟩
    · obtain ⟨r₀, ⟨b, K, U, hb, hnode, -⟩, rfl⟩ := hend r hr
      obtain ⟨x, hx, hxr, rfl⟩ := h.exists_outerGap_of_seg_mem_image hy hyr
      have hVP := (isBundleClosed_parallelGaps (P := P)).isProductSet hbest.isNormal.edge_once
      refine h.leafTest_outerGap hG.steady hVP hV
        (hbest.leafTest_of_isInwardGap hG (t := fun p => s p ^^ b) ?_ hx
          (hnode.isInwardGap hs hxr hx) hVP)
      cases b
      · simpa using hs
      · simpa using hs.not
  · push Not at hex
    obtain ⟨t, ht, A, hA, hp⟩ := hex
    obtain ⟨r, hr, htest⟩ := hlayer t ht A hA hp
    exact ⟨_, h.isStepGroups_layer hbest.isNormal hs hconn hbest.not_isNull hG.steady hr htest⟩

end IsDouble

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
