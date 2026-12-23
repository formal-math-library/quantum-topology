/-
The records of one group.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TableNodes

/-!
# A group written as records

A group of a list with all leaves of the bundle of a compressed cut is written as records: a leaf
by its chain, a group by its darts in the core and by the chains of the leaves inside it.

## Main definitions

* `Pattern.IsWrittenGroup`: the records of a group.

## Main results

* `Pattern.IsCompressedBy.exists_records`: a group as the records of its parts.
-/

namespace NormalSurfaces.Knottedness

namespace PatternedComplex

open Finset

variable {C : PatternedComplex}

/-- A closed part of a complex with capped corners has capped corners. -/
theorem IsVertexCapped.restrict (hc : C.IsVertexCapped) {L : List (Fin C.size)}
    (hL : C.IsClosedList L) : (C.restrict L hL).IsVertexCapped := fun (i : Fin L.length) => by
  show C.kind (L.get i) ≠ .glued ∨ C.kind (L.get ((C.restrict L hL).rot i)) ≠ .glued ∨
    C.kind (L.get ((C.restrict L hL).rot ((C.restrict L hL).rot i))) ≠ .glued
  rw [(get_restrict_rot hL _).trans (congrArg C.rot (get_restrict_rot hL i)),
    get_restrict_rot hL i]
  exact hc _

/-- A group with its chain outside the product part is collapsed as a cap alone. -/
theorem IsCollapsible.exists_isCap {V : Finset (Fin C.size)} {r : C.CapRecord}
    (h : C.IsCollapsible V r) (hout : ∀ o ∈ r.out, o ∉ C.productDarts V) :
    ∃ (hQ : C.IsUngluable (C.chainDarts r.out)) (D : (C.unglue hQ).PlateData) (out : List _),
      D.IsPlateOf r.node [] ∧
      List.Forall₂ (fun o u => ∃ h, u = D.dartNumber (.old ⟨o, h⟩)) r.out out ∧
      ((C.unglue hQ).plated D).IsCap out r.lakes := by
  classical
  obtain ⟨hQ, D, out, hD, hfor, hcap | ⟨-, hall, hoc, -⟩⟩ := h
  · exact ⟨hQ, D, out, hD, hfor, hcap⟩
  exfalso
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hoc.ne_nil
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
  have hi' : i < r.out.length := hfor.length_eq ▸ hi
  obtain ⟨hd, e⟩ := hfor.get hi' hi
  simp only [List.get_eq_getElem] at e
  set o := r.out[i]
  have hold : ∀ w ∈ (D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding,
      ∃ (v : Fin (C.unglue hQ).size) (hv : v ∈ D.kept),
        v ∈ (V : Finset (Fin (C.unglue hQ).size)) ∧ w = D.dartNumber (.old ⟨v, hv⟩) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := mem_map.1 hw
    rcases z with ⟨v, hv⟩ | ⟨j, _⟩ | ⟨j, _⟩
    · exact ⟨v, hv, (PlateData.mem_verticals_old _ _ _).1 hz, rfl⟩
    · exact (Fin.cast hD.sides_eq_zero j).elim0
    · exact (Fin.cast hD.sides_eq_zero j).elim0
  have hrot : ∀ (v : Fin (C.unglue hQ).size) (hv : v ∈ D.kept),
      ((C.unglue hQ).plated D).rot (D.dartNumber (.old ⟨v, hv⟩)) =
        D.dartNumber (.old ⟨(C.unglue hQ).rot v, D.rot_mem v hv⟩) := fun v hv => by
    rw [PlateData.plated_rot_apply]
    refine congrArg _ (congrArg PlateData.PlateDart.old (Subtype.ext ?_))
    exact (C.unglue hQ).next_flip v
  refine hout o (List.getElem_mem hi') ?_
  have hu' := hall (out[i])
  rw [e] at hu'
  simp only [productDarts, mem_union, mem_image] at hu' ⊢
  rcases hu' with (hw | ⟨w, hw, hwe⟩) | ⟨w, hw, hwe⟩ <;>
    obtain ⟨v, hv, hvV, hwv⟩ := hold _ hw
  · rw [D.dartNumber.apply_eq_iff_eq, PlateData.PlateDart.old.injEq] at hwv
    have hov : o = v := congrArg Subtype.val hwv
    exact .inl (.inl (hov ▸ hvV))
  · subst hwv
    rw [hrot, D.dartNumber.apply_eq_iff_eq, PlateData.PlateDart.old.injEq] at hwe
    exact .inl (.inr ⟨v, hvV, congrArg Subtype.val hwe⟩)
  · subst hwv
    rw [hrot, hrot, D.dartNumber.apply_eq_iff_eq, PlateData.PlateDart.old.injEq] at hwe
    exact .inr ⟨v, hvV, congrArg Subtype.val hwe⟩

end PatternedComplex

namespace CompressedPattern

variable {m : CompressedPattern} {ι : Type*} {rec : ι → PurgeRecord} {inner : ι → List PurgeRecord}
  {L : List ι}

/-- **The records inside a record of a list in blocks** are the rest of its block, if no head is
inside a record and the rest of a block is inside its head alone. -/
theorem innerRecords_flatMap [DecidableEq ι] (hnd : L.Nodup)
    (hrec : ∀ r ∈ L, ∀ t ∈ L.flatMap fun i => rec i :: inner i,
      m.isInnerRecord t (rec r) = false)
    (hinner : ∀ r ∈ L, ∀ r' ∈ L, ∀ t ∈ inner r', m.isInnerRecord (rec r) t = true ↔ r' = r)
    {r : ι} (hr : r ∈ L) :
    m.innerRecords (L.flatMap fun i => rec i :: inner i) (rec r) = inner r := by
  have hsingle : ∀ l : List ι, l.Nodup →
      l.flatMap (fun i => if i = r then inner r else []) = if r ∈ l then inner r else [] :=
    fun l hl => by
      induction l with
      | nil => rfl
      | cons a l ih =>
        obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
        rw [List.flatMap_cons, ih hl]
        by_cases e : a = r
        · subst e
          simp [ha]
        · simp [e, Ne.symm e]
  rw [innerRecords, List.filter_flatMap, List.flatMap_congr fun i hi => ?_, hsingle _ hnd,
    if_pos hr]
  rw [List.filter_cons_of_neg (by
    rw [hrec i hi _ (List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩)]
    decide)]
  split_ifs with e
  · subst e
    exact List.filter_eq_self.2 fun t ht => (hinner i hi i hi t ht).2 rfl
  · exact List.filter_eq_nil_iff.2 fun t ht h => e ((hinner r hr i hi t ht).1 h)

/-- **The outer records of a list in blocks** are the heads, if no head is inside a record and the
rest of a block is inside its head. -/
theorem outerRecords_flatMap
    (hrec : ∀ r ∈ L, ∀ t ∈ L.flatMap fun i => rec i :: inner i,
      m.isInnerRecord t (rec r) = false)
    (hinner : ∀ r ∈ L, ∀ r' ∈ L, ∀ t ∈ inner r', m.isInnerRecord (rec r) t = true ↔ r' = r) :
    m.outerRecords (L.flatMap fun i => rec i :: inner i) = L.map rec := by
  rw [outerRecords, List.filter_flatMap, ← List.flatMap_pure_eq_map]
  refine List.flatMap_congr fun r hr => ?_
  rw [List.filter_cons_of_pos
    (p := fun s => (L.flatMap fun i => rec i :: inner i).all fun t => !m.isInnerRecord t s)
    (List.all_eq_true.2 fun t ht => by rw [hrec r hr t ht]; rfl)]
  refine congrArg (List.cons _) (List.filter_eq_nil_iff.2 fun t ht h => ?_)
  have := List.all_eq_true.1 h (rec r) (List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩)
  rw [(hinner r hr r hr t ht).2 rfl] at this
  cases this

end CompressedPattern

namespace PatternedComplex

open Finset

variable {C : PatternedComplex}

open scoped Classical in
/-- A group is written as a record and the records of the leaves inside it: the record has the
chain and the lakes of the group, it passes the test of a leaf with these records as its inner
ones, their nodes share out the group, and each of them lists darts of the core in its node. -/
structure Pattern.IsWrittenGroup (P : C.Pattern) (m : CompressedPattern)
    (r : (C.cut P).CapRecord) (r' : CompressedPattern.PurgeRecord)
    (recs : List CompressedPattern.PurgeRecord) : Prop where
  /-- The record has the chain of the group. -/
  out : r'.out = r.out.map P.cutCode
  /-- It has the lakes of the group. -/
  lakes : r'.lakes = r.lakes
  /-- It passes the test of a leaf with the records as its inner ones. -/
  pass : ∀ ps, m.innerRecords ps r' = recs → m.isLeafRecord ps r' = true
  /-- The inner records are leaves of the bundle received in the node of the record. -/
  inner : ∀ s ∈ recs, s.isBundled = true ∧ m.isBundledLeaf s = true ∧
    ∀ o ∈ P.dartsOf s.out, o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
      P.cutCode ((C.cut P).glue o) ∈ r'.node
  /-- The nodes cover the group. -/
  union : ∀ d, (∃ t ∈ r' :: recs, d ∈ P.recordNode m t) ↔ d ∈ r.node
  /-- They are apart. -/
  apart : (r' :: recs).Pairwise (fun a b => Disjoint (P.recordNode m a) (P.recordNode m b))
  /-- Each record lists darts of the core, names its groups and has a chain leading out of it. -/
  spec : ∀ t ∈ r' :: recs, t.node.Nodup ∧
    (∀ a ∈ t.node, m.inCore a = true ∧ ∃ d ∈ P.recordNode m t, P.cutCode d = a) ∧
    (t.isBundled = true → ∀ j ∈ m.recordGroup t, ∃ y,
      m.portGaps[j]? = some (Pattern.gapPair y) ∧ cutEquiv P (.seg y) ∈ P.recordNode m t) ∧
    t.out = (P.dartsOf t.out).map P.cutCode ∧ t.out ≠ [] ∧ (P.dartsOf t.out).Nodup ∧
    ∀ o ∈ P.dartsOf t.out, o ∈ P.recordNode m t ∧ (C.cut P).glue o ∉ P.recordNode m t

namespace Pattern.IsCompressedBy

open CompressedPattern

variable {P : C.Pattern} {m : CompressedPattern} (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include h hedge

/-- **No new mark beside a leaf inside a group**: with no mark of the unglued group on its
bundle cells glued into its rest, the regions receiving the leaves inside it have none. -/
theorem mark_regionQuad_glue_eq_false {r : (C.cut P).CapRecord} {V : Finset (Fin (C.cut P).size)}
    (hcol : (C.cut P).IsCollapsible V r)
    (hmem : ∀ o ∈ r.out, o ∈ r.node ∧ (C.cut P).glue o ∉ r.node)
    (hout : ∀ o ∈ r.out, o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    {inner : List (C.cut P).CapRecord}
    (hinner : (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) inner)
    (hnodes : ∀ d, (∃ s ∈ inner, d ∈ s.node) ↔
      d ∈ r.node ∧ d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hinto : ∀ s ∈ inner, ∀ o ∈ s.out, (C.cut P).glue o ∈
      r.node \ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    {hQ : (C.cut P).IsUngluable ((C.cut P).chainDarts r.out)}
    (hmark : ∀ d ∈ r.node, d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      (C.cut P).glue d ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      ((C.cut P).unglue hQ).mark d = false)
    {s : (C.cut P).CapRecord} (hs : s ∈ inner) {o : Fin (C.cut P).size} (ho : o ∈ s.out)
    {x : Fin (C.cut P).size} (hx : x ∈ regionQuad ((C.cut P).glue o)) :
    ((C.cut P).unglue hQ).mark x = false := by
  classical
  have hcolS := hinner.collapsible s hs
  have hk : (C.cut P).kind o = .glued := by
    by_contra hne'
    exact (hinner.out_mem s hs o ho).2
      (((C.cut P).glue_eq_self hne').symm ▸ (hinner.out_mem s hs o ho).1)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1
    ((perm_regionQuad_glue hk (hcolS.nodup_chain.2 o ho)).mem_iff.2 hx)
  obtain ⟨hyr, hyp⟩ := (hnodes y).1 ⟨s, hs,
    hcolS.regionQuad_subset (hinner.out_mem s hs o ho).1 hy⟩
  have hxp : (C.cut P).glue y ∉
      (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
    have hstep : ∀ d, (C.cut P).next d ∈ (C.cut P).productDarts
        (P.bundleVerticals P.parallelGaps) ↔
        d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) :=
      (isBundleClosed_parallelGaps.isProductSet hedge).next_mem_productDarts_iff
    have := (mem_sdiff.1 (hinto s hs o ho)).2
    simp only [regionQuad, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e <;> rw [e] <;> simpa only [hstep] using this
  have hyW : y ∉ (C.cut P).chainDarts r.out := fun hm => by
    simp only [chainDarts, mem_union, mem_image, List.mem_toFinset, List.mem_flatMap] at hm
    rcases hm with ⟨o', ho', hq⟩ | ⟨z, ⟨o', ho', hq⟩, hz⟩
    · exact (mem_sdiff.1 (h.regionQuad_spec hedge hcol hmem hout ho' hq).1).2 hyp
    · exact (h.regionQuad_spec hedge hcol hmem hout ho' hq).2 (hz.symm ▸ hyr)
  have e := ((C.cut P).unglue hQ).mark_glue y
  rw [glue_unglue, if_neg hyW] at e
  exact e.trans (hmark y hyr hyp hxp)

omit h hedge in
open scoped Classical in
/-- The records of the leaves inside a group list them. -/
theorem exists_innerLeaf {inner : List (C.cut P).CapRecord} {recs : List PurgeRecord}
    (hcodes : (inner.map fun s => (s.out.map P.cutCode, s.lakes)) =
      recs.map (fun s => (s.out, s.lakes)))
    (hrecs : P.capRecords m recs = inner) :
    ∀ s ∈ recs, ∃ c ∈ inner, c.node = P.recordNode m s ∧
      c.out = P.dartsOf s.out ∧ s.out = c.out.map P.cutCode := fun s hs => by
  have hc : (⟨P.recordNode m s, P.dartsOf s.out, s.lakes⟩ : (C.cut P).CapRecord) ∈ inner :=
    hrecs ▸ List.mem_map_of_mem hs
  have he' : (s.out, s.lakes) ∈ inner.map fun t => (t.out.map P.cutCode, t.lakes) :=
    hcodes ▸ List.mem_map_of_mem hs
  obtain ⟨t, -, ht⟩ := List.mem_map.1 he'
  obtain ⟨ht : t.out.map P.cutCode = s.out, -⟩ := Prod.ext_iff.1 ht
  refine ⟨_, hc, rfl, rfl, ?_⟩
  show s.out = (P.dartsOf s.out).map P.cutCode
  rw [← ht, dartsOf_map_cutCode]

omit h hedge in
open scoped Classical in
/-- The record of a leaf inside a group passes the tests of a written record. -/
theorem spec_innerLeaf {inner : List (C.cut P).CapRecord} {V : Finset (Fin (C.cut P).size)}
    (hinner : (C.cut P).IsCollapseList V inner) {s : PurgeRecord}
    (hrec : s.isBundled = true ∧ m.isBundledLeaf s = true ∧ s.node = [] ∧
      ∀ j ∈ m.recordGroup s, ∃ y, m.portGaps[j]? = some (gapPair y) ∧
        cutEquiv P (.seg y) ∈ P.recordNode m s)
    {c : (C.cut P).CapRecord} (hc : c ∈ inner) (hcn : c.node = P.recordNode m s)
    (hco : c.out = P.dartsOf s.out) (hout : s.out = c.out.map P.cutCode) :
    s.node.Nodup ∧ (∀ a ∈ s.node, m.inCore a = true ∧ ∃ d ∈ P.recordNode m s, P.cutCode d = a) ∧
      (s.isBundled = true → ∀ j ∈ m.recordGroup s, ∃ y,
        m.portGaps[j]? = some (gapPair y) ∧ cutEquiv P (.seg y) ∈ P.recordNode m s) ∧
      s.out = (P.dartsOf s.out).map P.cutCode ∧ s.out ≠ [] ∧ (P.dartsOf s.out).Nodup ∧
      ∀ o ∈ P.dartsOf s.out, o ∈ P.recordNode m s ∧ (C.cut P).glue o ∉ P.recordNode m s := by
  refine ⟨by simp [hrec.2.2.1], fun a ha => ?_, fun _ j hj => hrec.2.2.2 j hj,
    hco ▸ hout, fun e => ?_, hco ▸ ?_, fun o ho => ?_⟩
  · simp [hrec.2.2.1] at ha
  · have := hinner.receiver c hc
    rw [hout] at e
    simp [CapRecord.isInto, CapRecord.receiver, List.map_eq_nil_iff.1 e] at this
  · exact (List.nodup_flatMap.1 (hinner.collapsible c hc).nodup_chain.1).2.imp
      fun {a b} hd e => by
        subst e
        exact hd List.mem_cons_self List.mem_cons_self
  · rw [← hcn]
    rw [← hco] at ho
    exact hinner.out_mem c hc o ho

open scoped Classical in
/-- **A group with classes of leaves inside it is written** by its darts outside the bundle and
the chains of these leaves. -/
theorem exists_records_group {r : (C.cut P).CapRecord} {V : Finset (Fin (C.cut P).size)}
    (hcol : (C.cut P).IsCollapsible V r)
    (hmem : ∀ o ∈ r.out, o ∈ r.node ∧ (C.cut P).glue o ∉ r.node)
    (hne : r.out ≠ []) (hnd : r.out.Nodup)
    (hes : ∀ o ∈ r.out, o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hleaf : ∀ x, P.IsParallelGap x → cutEquiv P (.seg x) ∈ r.node →
      ∃ s : (C.cut P).CapRecord,
        s.IsLeafGroup (isBundleClosed_parallelGaps.isProductSet hedge) (cutEquiv P (.seg x)) ∧
        s.node = (C.cut P).productDarts
          (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y)))
    (hmark : ∀ hQ : (C.cut P).IsUngluable ((C.cut P).chainDarts r.out), ∀ d ∈ r.node,
      d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      (C.cut P).glue d ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      ((C.cut P).unglue hQ).mark d = false)
    (hnode : ∀ inner : List (C.cut P).CapRecord,
      (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) inner →
      (∀ d, (∃ s ∈ inner, d ∈ s.node) ↔
        d ∈ r.node ∧ d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) →
      (∀ s ∈ inner, ∀ o ∈ s.out, (C.cut P).glue o ∈
        r.node \ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) →
      ∀ (hQ : (C.cut P).IsUngluable ((C.cut P).chainDarts r.out))
        (D : ((C.cut P).unglue hQ).PlateData) (out : List _),
        D.IsPlateOf (r.node \ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
          ((C.cut P).receivedPlates inner) →
        List.Forall₂ (fun o u => ∃ ho, u = D.dartNumber (.old ⟨o, ho⟩)) r.out out →
        (((C.cut P).unglue hQ).plated D).IsCap out r.lakes)
    (hcap : ∀ d ∈ P.bundleVerticals P.parallelGaps, (C.cut P).kind d ≠ .cap)
    (hseam : ∀ d, (C.cut P).mark d = true → (C.cut P).kind d = .lake) :
    ∃ r' recs, P.IsWrittenGroup m r r' recs := by
  classical
  obtain ⟨inner, recs, hinner, hnodes, hinto, hcodes, hrecs, hrec⟩ :=
    h.exists_innerRecords hedge hcol hmem (hes) hcap hleaf
  have hmark' : ∀ hQ : (C.cut P).IsUngluable ((C.cut P).chainDarts r.out), ∀ s ∈ inner,
      ∀ o ∈ s.out, ∀ x ∈ regionQuad ((C.cut P).glue o),
        ((C.cut P).unglue hQ).mark x = false := fun hQ s hs o ho x hx =>
    h.mark_regionQuad_glue_eq_false hedge hcol hmem (hes) hinner hnodes hinto
      (hmark hQ) hs ho hx
  set K := r.node \ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) with hK
  set r' : PurgeRecord := (K.toList.map P.cutCode, r.out.map P.cutCode, r.lakes)
  have hnode' : ∀ d, P.cutCode d ∈ r'.node ↔ d ∈ K := fun d => by
    show P.cutCode d ∈ K.toList.map P.cutCode ↔ _
    rw [List.mem_map_of_injective P.cutCode_injective, mem_toList]
  have hoK : ∀ o ∈ r.out, o ∈ K := fun o ho => mem_sdiff.2 ⟨(hmem o ho).1, hes o ho⟩
  have hb : r'.isBundled = false := by
    obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ hne
    have := List.ne_nil_of_mem ((hnode' o).2 (hoK o ho))
    simpa [PurgeRecord.isBundled] using this
  have hrn : P.recordNode m r' = K := by
    ext d
    rw [recordNode, hb, if_neg (by decide), List.mem_toFinset, mem_dartsOf, hnode']
  have hisnode := h.isNode_record hedge hcol hmem (hes) hinner hnodes hinto hcodes hseam
    hmark'
  have hiscap := h.isCap_nodeTable hedge hcol hmem (hes) hinner hnodes hinto hcodes hseam
    hmark' (hnode inner hinner hnodes hinto)
  have hof := exists_innerLeaf (m := m) hcodes hrecs
  have hsub : ∀ s ∈ recs, ∀ d ∈ P.recordNode m s, d ∈ r.node ∧
      d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := fun s hs d hd => by
    obtain ⟨c, hc, hcn, -⟩ := hof s hs
    exact (hnodes d).1 ⟨c, hc, hcn ▸ hd⟩
  refine ⟨r', recs, rfl, rfl, fun ps hps => ?_, fun s hs => ?_, fun d => ⟨?_, fun hd => ?_⟩,
    List.pairwise_cons.2 ⟨fun s hs => ?_, ?_⟩, List.forall_mem_cons.2 ⟨?_, fun s hs => ?_⟩⟩
  · rw [CompressedPattern.isLeafRecord, hb, if_neg (by decide), hps, hisnode, Bool.true_and]
    exact hiscap
  · obtain ⟨c, hc, -, hco, -⟩ := hof s hs
    refine ⟨(hrec s hs).1, (hrec s hs).2.1, fun o ho => ?_⟩
    rw [← hco] at ho
    exact ⟨((hnodes o).1 ⟨c, hc, (hinner.out_mem c hc o ho).1⟩).2,
      (hnode' _).2 (hinto c hc o ho)⟩
  · rintro ⟨t, ht, hd⟩
    rcases List.mem_cons.1 ht with rfl | ht
    exacts [(mem_sdiff.1 (hrn ▸ hd)).1, (hsub t ht d hd).1]
  · by_cases hp : d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)
    · obtain ⟨c, hc, hdc⟩ := (hnodes d).2 ⟨hd, hp⟩
      rw [← hrecs] at hc
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc
      exact ⟨s, List.mem_cons_of_mem _ hs, hdc⟩
    · exact ⟨r', List.mem_cons_self, hrn.symm ▸ mem_sdiff.2 ⟨hd, hp⟩⟩
  · rw [hrn]
    exact disjoint_left.2 fun d hd hd' => (mem_sdiff.1 hd).2 (hsub s hs d hd').2
  · have := hinner.disjoint
    rw [← hrecs, capRecords, List.pairwise_map] at this
    exact this
  · refine ⟨(nodup_toList _).map P.cutCode_injective, fun a ha => ?_, fun e => ?_, ?_, ?_,
      ?_, fun o ho => ?_⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
      rw [mem_toList] at hd
      exact ⟨(h.inCore_iff_notMem_productDarts hedge d).2 (mem_sdiff.1 hd).2, d,
        hrn.symm ▸ hd, rfl⟩
    · rw [hb] at e
      exact absurd e (by decide)
    · show r.out.map P.cutCode = (P.dartsOf (r.out.map P.cutCode)).map P.cutCode
      rw [dartsOf_map_cutCode]
    · exact fun e => hne (List.map_eq_nil_iff.1 e)
    · show (P.dartsOf (r.out.map P.cutCode)).Nodup
      rwa [dartsOf_map_cutCode]
    · replace ho : o ∈ P.dartsOf (r.out.map P.cutCode) := ho
      rw [dartsOf_map_cutCode] at ho
      rw [hrn]
      exact ⟨hoK o ho, fun e => (hmem o ho).2 (mem_sdiff.1 e).1⟩
  · obtain ⟨c, hc, hcn, hco, hout⟩ := hof s hs
    exact spec_innerLeaf hinner (hrec s hs) hc hcn hco hout

open scoped Classical in
/-- **A leaf is written** by its chain. -/
theorem exists_records_leaf {r : (C.cut P).CapRecord}
    (hmem : ∀ o ∈ r.out, o ∈ r.node ∧ (C.cut P).glue o ∉ r.node)
    (hne : r.out ≠ []) (hnd : r.out.Nodup) {x : Place P.count} (hx : P.IsParallelGap x)
    (hgroup : r.IsLeafGroup (isBundleClosed_parallelGaps.isProductSet hedge)
      (cutEquiv P (.seg x)))
    (hclass : r.node = (C.cut P).productDarts
      (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y)))
    (hcap : ∀ d ∈ P.bundleVerticals P.parallelGaps, (C.cut P).kind d ≠ .cap) :
    ∃ r' recs, P.IsWrittenGroup m r r' recs := by
  classical
  obtain ⟨hQ, D, out, hD, hfor, hP, -, hoc, -, hfull, heul, hmarks⟩ :=
    hgroup.exists_product isBundleClosed_parallelGaps.hasFullEnds hcap
  obtain ⟨hl', he', hports⟩ := h.isBundledLeaf_record hedge hmem hD hfor hx hclass
    (fun o ho => (hgroup.glue_not_mem ho).2) (fun o ho => hgroup.not_mem_of_mem_out ho)
    hP hoc hfull heul hmarks
  refine ⟨([], r.out.map P.cutCode, r.lakes), [], rfl, rfl, fun ps _ => ?_,
    fun s hs => absurd hs List.not_mem_nil, fun d => ?_, List.pairwise_singleton _ _,
    List.forall_mem_singleton.2 ⟨List.nodup_nil, fun a ha => absurd ha List.not_mem_nil,
      fun _ => fun j hj => ?_, ?_, fun e => hne (List.map_eq_nil_iff.1 e), ?_, fun o ho => ?_⟩⟩
  · rw [CompressedPattern.isLeafRecord]
    exact (if_pos rfl).trans hl'
  · simp [he']
  · obtain ⟨y, hy, hyr⟩ := hports j hj
    exact ⟨y, hy, he'.symm ▸ hyr⟩
  · show r.out.map P.cutCode = (P.dartsOf (r.out.map P.cutCode)).map P.cutCode
    rw [dartsOf_map_cutCode]
  · show (P.dartsOf (r.out.map P.cutCode)).Nodup
    rwa [dartsOf_map_cutCode]
  · replace ho : o ∈ P.dartsOf (r.out.map P.cutCode) := ho
    rw [dartsOf_map_cutCode] at ho
    rw [he']
    exact hmem o ho

open scoped Classical in
/-- **A group of a list of leaves is written as records**: a leaf by its chain, a group with
classes of leaves inside it by its darts outside the bundle and the chains of these leaves. -/
theorem exists_records {es rs : List (C.cut P).CapRecord}
    (hl : IsLeafList (isBundleClosed_parallelGaps.isProductSet hedge) es rs)
    (hes : ∀ r ∈ es, ∀ o ∈ r.out,
      o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hleaf : ∀ r ∈ es, ∀ x, P.IsParallelGap x → cutEquiv P (.seg x) ∈ r.node →
      ∃ s : (C.cut P).CapRecord,
        s.IsLeafGroup (isBundleClosed_parallelGaps.isProductSet hedge) (cutEquiv P (.seg x)) ∧
        s.node = (C.cut P).productDarts
          (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y)))
    (hmark : ∀ r ∈ es, ∀ hQ : (C.cut P).IsUngluable ((C.cut P).chainDarts r.out), ∀ d ∈ r.node,
      d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      (C.cut P).glue d ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      ((C.cut P).unglue hQ).mark d = false)
    (hnode : ∀ r ∈ es, ∀ inner : List (C.cut P).CapRecord,
      (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) inner →
      (∀ d, (∃ s ∈ inner, d ∈ s.node) ↔
        d ∈ r.node ∧ d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) →
      (∀ s ∈ inner, ∀ o ∈ s.out, (C.cut P).glue o ∈
        r.node \ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) →
      ∀ (hQ : (C.cut P).IsUngluable ((C.cut P).chainDarts r.out))
        (D : ((C.cut P).unglue hQ).PlateData) (out : List _),
        D.IsPlateOf (r.node \ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
          ((C.cut P).receivedPlates inner) →
        List.Forall₂ (fun o u => ∃ ho, u = D.dartNumber (.old ⟨o, ho⟩)) r.out out →
        (((C.cut P).unglue hQ).plated D).IsCap out r.lakes)
    (hcap : ∀ d ∈ P.bundleVerticals P.parallelGaps, (C.cut P).kind d ≠ .cap)
    (hseam : ∀ d, (C.cut P).mark d = true → (C.cut P).kind d = .lake)
    {r : (C.cut P).CapRecord} (hr : r ∈ rs) :
    ∃ r' recs, P.IsWrittenGroup m r r' recs := by
  classical
  have hcol := hl.collapse.collapsible r hr
  have hmem := hl.collapse.out_mem r hr
  have hne : r.out ≠ [] := fun e => by
    have := hl.collapse.receiver r hr
    simp [CapRecord.isInto, CapRecord.receiver, e] at this
  have hnd : r.out.Nodup := (List.nodup_flatMap.1 hcol.nodup_chain.1).2.imp fun {a b} hd e => by
    subst e
    exact hd List.mem_cons_self List.mem_cons_self
  rcases hl.mem r hr with he | ⟨x, hx, hgroup, hclass⟩
  · exact h.exists_records_group hedge hcol hmem hne hnd (hes r he) (hleaf r he) (hmark r he)
      (hnode r he) hcap hseam
  · exact h.exists_records_leaf hedge hmem hne hnd hx hgroup hclass hcap

end Pattern.IsCompressedBy

end PatternedComplex

end NormalSurfaces.Knottedness
