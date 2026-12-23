/-
The completeness of the purge on tables.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CornerValue
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.WrittenGroups
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TableNodes
import Canon.Lemmas.NormalSurfaces.Knottedness.DropTests
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeVector

/-!
# Completeness of the purge on tables

A list with all leaves of the bundle of a compressed cut is written as purge data: a leaf by its
chain, a group by its darts in the core and by the chains of the leaves inside it. The data pass
all tests of the program, which returns the table of a purge of the cut by that list. The data list
darts of the cut, and are written with at most twelve numbers for each dart of the core.

## Main results

* `Pattern.IsCompressedBy.exists_purgeTable`: the data, their purge and their size.
-/

namespace NormalSurfaces.Knottedness

namespace PatternedComplex

open Finset

variable {C : PatternedComplex}

namespace Pattern.IsCompressedBy

open CompressedPattern

variable {P : C.Pattern} {m : CompressedPattern} (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include h hedge

/-- **Written data are short**: records with apart groups, whose chains are received by darts
outside the given sets or lead out of the bundle inside them, take at most twelve numbers for each
dart of the core. -/
theorem length_writePurgeData_le {rs : PurgeData}
    (hnodeCore : ∀ t ∈ rs, ∀ a ∈ t.node, m.inCore a = true)
    (hnodes : (rs.flatMap PurgeRecord.node).Nodup)
    (hgroups : rs.Pairwise fun a b => Disjoint (P.recordNode m a) (P.recordNode m b))
    (hrec : ∀ t ∈ rs, t.out = (P.dartsOf t.out).map P.cutCode ∧ t.out ≠ [] ∧
      (P.dartsOf t.out).Nodup ∧
      ∀ o ∈ P.dartsOf t.out, o ∈ P.recordNode m t ∧ (C.cut P).glue o ∉ P.recordNode m t)
    {K : List (Finset (Fin (C.cut P).size))}
    (hcases : ∀ o ∈ rs.flatMap (fun t => P.dartsOf t.out), (∃ N ∈ K, o ∈ N) ∧
      (((∀ N ∈ K, (C.cut P).glue o ∉ N) ∧
          (m.inCore (P.cutCode ((C.cut P).glue o)) = true ∨ m.inCore (P.cutCode o) = true)) ∨
        (o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
          m.inCore (P.cutCode ((C.cut P).glue o)) = true))) :
    (writePurgeData rs).length ≤ 12 * m.coreCodes.length := by
  classical
  have hn : (rs.map fun r => r.node.length).sum ≤ m.coreCodes.length := by
    rw [← List.length_flatMap]
    refine (hnodes.subperm fun a ha => ?_).length_le
    obtain ⟨r', hr', ha⟩ := List.mem_flatMap.1 ha
    simpa [CompressedPattern.inCore] using hnodeCore r' hr' a ha
  set outs := rs.flatMap fun t => P.dartsOf t.out with houtsdef
  have ho : outs.length ≤ m.coreCodes.length := by
    let f : Fin (C.cut P).size → CutCode := fun o =>
      if m.inCore (P.cutCode ((C.cut P).glue o)) then P.cutCode ((C.cut P).glue o)
      else P.cutCode o
    have hapart' : ∀ o ∈ outs, ∀ o' ∈ outs, (C.cut P).glue o ≠ o' := fun o ho o' ho' e => by
      obtain ⟨⟨N, hN, hor⟩, hc⟩ := hcases o ho
      obtain ⟨⟨N', hN', hor'⟩, hc'⟩ := hcases o' ho'
      rcases hc with ⟨hk, -⟩ | ⟨hp, hg⟩
      · exact hk N' hN' (e ▸ hor')
      rcases hc' with ⟨hk', -⟩ | ⟨hp', -⟩
      · exact hk' N hN (by rwa [← e, (C.cut P).glue_glue])
      · exact (h.inCore_iff_notMem_productDarts hedge _).1 (e ▸ hg) hp'
    have houts : outs.Nodup := List.nodup_flatMap.2 ⟨fun t ht => (hrec t ht).2.2.1,
      hgroups.imp_of_mem fun {s t} hs ht hd o ho ho' =>
        disjoint_left.1 hd ((hrec s hs).2.2.2 o ho).1 ((hrec t ht).2.2.2 o ho').1⟩
    rw [← List.length_map f]
    refine ((houts.map_on fun o ho o' ho' e => ?_).subperm fun a ha => ?_).length_le
    · simp only [f] at e
      split_ifs at e <;> have e' := P.cutCode_injective e
      · exact (C.cut P).glue.injective e'
      · exact absurd e' (hapart' o ho o' ho')
      · exact absurd e'.symm (hapart' o' ho' o ho)
      · exact e'
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
      simp only [f]
      split_ifs with hc
      · simpa [CompressedPattern.inCore] using hc
      · rcases (hcases o ho).2 with ⟨-, hk⟩ | ⟨-, hk⟩
        · simpa [CompressedPattern.inCore] using hk.resolve_left hc
        · exact absurd hk hc
  have ho' : (rs.map fun r => r.out.length).sum = outs.length := by
    rw [houtsdef, List.length_flatMap]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    conv_lhs => rw [(hrec t ht).1, List.length_map]
  have h1 : rs.length ≤ (rs.map fun r => r.out.length).sum := by
    refine le_of_eq_of_le (by simp) (List.card_nsmul_le_sum _ 1 fun n hn => ?_)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn
    exact List.length_pos_of_ne_nil (hrec t ht).2.1
  rw [length_writePurgeData, List.sum_map_add, List.sum_map_add]
  rw [ho'] at h1
  rw [ho', List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
  omega

open scoped Classical in
omit h in
/-- **The written groups of a list keep their records apart**, and leave the darts that the list
leaves. -/
theorem written_apart {es rs : List (C.cut P).CapRecord}
    (hl : IsLeafList (isBundleClosed_parallelGaps.isProductSet hedge) es rs)
    (rec : {r // r ∈ rs} → PurgeRecord) (inner : {r // r ∈ rs} → List PurgeRecord)
    (hw : ∀ r, P.IsWrittenGroup m r.1 (rec r) (inner r)) :
    (rs.attach.flatMap fun r => rec r :: inner r).Pairwise
        (fun a b => Disjoint (P.recordNode m a) (P.recordNode m b)) ∧
      ((rs.attach.flatMap fun r => rec r :: inner r).flatMap PurgeRecord.node).Nodup ∧
      (((rs.attach.flatMap fun r => rec r :: inner r).filter PurgeRecord.isBundled).flatMap
        m.recordGroup).Nodup ∧
      (C.cut P).keptDarts (P.capRecords m (rs.attach.flatMap fun r => rec r :: inner r)) =
        (C.cut P).keptDarts rs := by
  classical
  set rs' := rs.attach.flatMap fun r => rec r :: inner r with hrs'
  have hmem' : ∀ t ∈ rs', ∃ r : {r // r ∈ rs}, t ∈ rec r :: inner r := fun t ht => by
    obtain ⟨r, -, ht⟩ := List.mem_flatMap.1 ht
    exact ⟨r, ht⟩
  have hsub : ∀ (r : {r // r ∈ rs}), ∀ t ∈ rec r :: inner r, ∀ d ∈ P.recordNode m t, d ∈ r.1.node :=
    fun r t ht d hd => ((hw r).union d).1 ⟨t, ht, hd⟩
  have hdisj : rs.attach.Pairwise fun r s => Disjoint r.1.node s.1.node := by
    have := hl.collapse.disjoint
    rwa [← rs.attach_map_subtype_val, List.pairwise_map] at this
  have hgroupsDisj :
      rs'.Pairwise fun a b => Disjoint (P.recordNode m a) (P.recordNode m b) :=
    List.pairwise_flatMap.2 ⟨fun r _ => (hw r).apart, hdisj.imp fun {r s} hd a ha b hb =>
      disjoint_left.2 fun d hda hdb => disjoint_left.1 hd (hsub r a ha d hda) (hsub s b hb d hdb)⟩
  have hall : ∀ t ∈ rs', t.node.Nodup ∧
      (∀ a ∈ t.node, m.inCore a = true ∧ ∃ d ∈ P.recordNode m t, P.cutCode d = a) ∧
      (t.isBundled = true → ∀ j ∈ m.recordGroup t, ∃ y,
        m.portGaps[j]? = some (gapPair y) ∧ cutEquiv P (.seg y) ∈ P.recordNode m t) ∧
      t.out = (P.dartsOf t.out).map P.cutCode ∧ t.out ≠ [] ∧ (P.dartsOf t.out).Nodup ∧
      ∀ o ∈ P.dartsOf t.out, o ∈ P.recordNode m t ∧ (C.cut P).glue o ∉ P.recordNode m t :=
    fun t ht => by
      obtain ⟨r, hr⟩ := hmem' t ht
      exact (hw r).spec t hr
  have hnodes : (rs'.flatMap PurgeRecord.node).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun t ht => (hall t ht).1,
      hgroupsDisj.imp_of_mem fun {s t} hs ht hd a ha hb => ?_⟩
    obtain ⟨d, hds, e⟩ := ((hall s hs).2.1 a ha).2
    obtain ⟨d', hdt, e'⟩ := ((hall t ht).2.1 a hb).2
    exact disjoint_left.1 hd hds (P.cutCode_injective (e.trans e'.symm) ▸ hdt)
  have hgroups : ((rs'.filter PurgeRecord.isBundled).flatMap m.recordGroup).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun r _ => nodup_closeList _, ?_⟩
    refine (hgroupsDisj.filter _).imp_of_mem fun {s t} hs ht hd j hj hj' => ?_
    obtain ⟨hs, hbs⟩ := List.mem_filter.1 hs
    obtain ⟨ht, hbt⟩ := List.mem_filter.1 ht
    obtain ⟨y, hy, hys⟩ := (hall s hs).2.2.1 hbs j hj
    obtain ⟨y', hy', hyt⟩ := (hall t ht).2.2.1 hbt j hj'
    exact disjoint_left.1 hd hys (gapPair_injective (Option.some.inj (hy.symm.trans hy')) ▸ hyt)
  have hkeptDarts : (C.cut P).keptDarts (P.capRecords m rs') = (C.cut P).keptDarts rs := by
    ext d
    simp only [keptDarts, capRecords, mem_filter, mem_univ, true_and, List.forall_mem_map]
    refine ⟨fun hd r hr hdr => ?_, fun hd t ht hdt => ?_⟩
    · obtain ⟨t, ht, hdt⟩ := ((hw ⟨r, hr⟩).union d).2 hdr
      exact hd t (List.mem_flatMap.2 ⟨⟨r, hr⟩, List.mem_attach _ _, ht⟩) hdt
    · obtain ⟨r, hr⟩ := hmem' t ht
      exact hd r.1 r.2 (hsub r t hr d hdt)
  exact ⟨hgroupsDisj, hnodes, hgroups, hkeptDarts⟩

open scoped Classical in
/-- **The written groups are the outer records**, each with its inner ones. -/
theorem written_blocks {es rs : List (C.cut P).CapRecord}
    (hl : IsLeafList (isBundleClosed_parallelGaps.isProductSet hedge) es rs)
    (rec : {r // r ∈ rs} → PurgeRecord) (inner : {r // r ∈ rs} → List PurgeRecord)
    (hw : ∀ r, P.IsWrittenGroup m r.1 (rec r) (inner r)) :
    (∀ r, m.innerRecords (rs.attach.flatMap fun r => rec r :: inner r) (rec r) = inner r) ∧
      m.outerRecords (rs.attach.flatMap fun r => rec r :: inner r) = rs.attach.map rec := by
  classical
  set rs' := rs.attach.flatMap fun r => rec r :: inner r with hrs'
  have hmem' : ∀ t ∈ rs', ∃ r : {r // r ∈ rs}, t ∈ rec r :: inner r := fun t ht => by
    obtain ⟨r, -, ht⟩ := List.mem_flatMap.1 ht
    exact ⟨r, ht⟩
  have hsub : ∀ (r : {r // r ∈ rs}), ∀ t ∈ rec r :: inner r, ∀ d ∈ P.recordNode m t, d ∈ r.1.node :=
    fun r t ht d hd => ((hw r).union d).1 ⟨t, ht, hd⟩
  have hdisj : rs.attach.Pairwise fun r s => Disjoint r.1.node s.1.node := by
    have := hl.collapse.disjoint
    rwa [← rs.attach_map_subtype_val, List.pairwise_map] at this
  have hne : ∀ r : {r // r ∈ rs}, r.1.out ≠ [] := fun r e => by
    obtain ⟨-, -, -, -, hn, -⟩ := (hw r).spec _ List.mem_cons_self
    rw [(hw r).out, e] at hn
    exact hn rfl
  have hnd : rs.attach.Nodup := hdisj.imp_of_mem fun {r s} _ _ hd e => by
    subst e
    obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ (hne r)
    exact disjoint_left.1 hd (hl.collapse.out_mem r.1 r.2 o ho).1
      (hl.collapse.out_mem r.1 r.2 o ho).1
  have howner : ∀ r r' : {r // r ∈ rs}, ∀ d, d ∈ r.1.node → d ∈ r'.1.node → r = r' :=
    fun r r' d hd hd' => by
      by_contra hne'
      have : Std.Symm fun r s : {r // r ∈ rs} => Disjoint r.1.node s.1.node :=
        ⟨fun _ _ e => e.symm⟩
      exact disjoint_left.1 (hdisj.forall (List.mem_attach _ r)
        (List.mem_attach _ r') hne') hd hd'
  have hall : ∀ t ∈ rs', t.node.Nodup ∧
      (∀ a ∈ t.node, m.inCore a = true ∧ ∃ d ∈ P.recordNode m t, P.cutCode d = a) ∧
      (t.isBundled = true → ∀ j ∈ m.recordGroup t, ∃ y,
        m.portGaps[j]? = some (gapPair y) ∧ cutEquiv P (.seg y) ∈ P.recordNode m t) ∧
      t.out = (P.dartsOf t.out).map P.cutCode ∧ t.out ≠ [] ∧ (P.dartsOf t.out).Nodup ∧
      ∀ o ∈ P.dartsOf t.out, o ∈ P.recordNode m t ∧ (C.cut P).glue o ∉ P.recordNode m t :=
    fun t ht => by
      obtain ⟨r, hr⟩ := hmem' t ht
      exact (hw r).spec t hr
  have hkeptOut : ∀ (r : {r // r ∈ rs}), ∀ o ∈ r.1.out,
      ∀ t ∈ rs', P.cutCode ((C.cut P).glue o) ∉ t.node := fun r o ho t ht ha => by
    obtain ⟨d, hd, e⟩ := ((hall t ht).2.1 _ ha).2
    obtain rfl := P.cutCode_injective e
    obtain ⟨r', hr'⟩ := hmem' t ht
    exact (mem_filter.1 (hl.glue_out r.1 r.2 o ho)).2 r'.1 r'.2 (hsub r' t hr' _ hd)
  have hrecFalse : ∀ (r : {r // r ∈ rs}), ∀ t ∈ rs',
      m.isInnerRecord t (rec r) = false := fun r t ht => by
    obtain ⟨o, l, ho⟩ := List.exists_cons_of_ne_nil (hne r)
    rw [CompressedPattern.isInnerRecord, (hw r).out, ho]
    simp only [List.map_cons, List.head?_cons, Option.elim_some, h.glueCode_cutCode,
      decide_eq_false (hkeptOut r o (ho ▸ List.mem_cons_self) t ht), Bool.and_false]
  have hinnerIff : ∀ (r : {r // r ∈ rs}) (r' : {r // r ∈ rs}), ∀ t ∈ inner r',
      (m.isInnerRecord (rec r) t = true ↔ r' = r) := fun r r' t ht => by
    obtain ⟨hb, -, hrecv⟩ := (hw r').inner t ht
    obtain ⟨-, -, -, hcodes, hn, -⟩ := (hw r').spec t (List.mem_cons_of_mem _ ht)
    obtain ⟨o, l, ho⟩ := List.exists_cons_of_ne_nil (l := P.dartsOf t.out) fun e => hn (by
      rw [hcodes, e]
      rfl)
    obtain ⟨-, hin⟩ := hrecv o (ho ▸ List.mem_cons_self)
    rw [CompressedPattern.isInnerRecord, hb, hcodes, ho]
    simp only [List.map_cons, List.head?_cons, Option.elim_some, h.glueCode_cutCode,
      Bool.true_and, decide_eq_true_eq]
    refine ⟨fun hin' => ?_, fun e => e ▸ hin⟩
    obtain ⟨d, hd, e⟩ := (((hw r).spec _ List.mem_cons_self).2.1 _ hin').2
    obtain ⟨d', hd', e'⟩ := (((hw r').spec _ List.mem_cons_self).2.1 _ hin).2
    obtain rfl := P.cutCode_injective e
    obtain rfl := P.cutCode_injective e'
    exact howner r' r _ (hsub r' _ List.mem_cons_self _ hd') (hsub r _ List.mem_cons_self _ hd)
  exact ⟨fun r => innerRecords_flatMap hnd (fun r _ => hrecFalse r)
      (fun r _ r' _ => hinnerIff r r') (List.mem_attach _ r),
    outerRecords_flatMap (fun r _ => hrecFalse r) fun r _ r' _ => hinnerIff r r'⟩

open scoped Classical in
/-- Receivers of a list with all leaves are in the core or glued to darts of it. -/
theorem inCore_receiver_or {es rs : List (C.cut P).CapRecord}
    (hl : IsLeafList (isBundleClosed_parallelGaps.isProductSet hedge) es rs)
    {r : (C.cut P).CapRecord} (hr : r ∈ rs) {o : Fin (C.cut P).size} (ho : o ∈ r.out) :
    m.inCore (P.cutCode ((C.cut P).glue o)) = true ∨ m.inCore (P.cutCode o) = true :=
  (hl.receivers r hr).imp (fun h' => (h.inCore_iff_notMem_productDarts hedge _).2 (h' o ho))
    fun h' => (h.inCore_iff_notMem_productDarts hedge _).2 (h'.2.1 o ho)

open scoped Classical in
/-- **The written groups pass the test of a collapse list.** -/
theorem isCollapseList_written {es rs : List (C.cut P).CapRecord}
    (hl : IsLeafList (isBundleClosed_parallelGaps.isProductSet hedge) es rs)
    (rec : {r // r ∈ rs} → PurgeRecord) (inner : {r // r ∈ rs} → List PurgeRecord)
    (hw : ∀ r, P.IsWrittenGroup m r.1 (rec r) (inner r)) :
    m.isCollapseList (rs.attach.flatMap fun r => rec r :: inner r) = true := by
  classical
  set rs' := rs.attach.flatMap fun r => rec r :: inner r with hrs'
  have hmem' : ∀ t ∈ rs', ∃ r : {r // r ∈ rs}, t ∈ rec r :: inner r := fun t ht => by
    obtain ⟨r, -, ht⟩ := List.mem_flatMap.1 ht
    exact ⟨r, ht⟩
  obtain ⟨-, hnodes, hgroups, hkeptDarts⟩ := written_apart hedge hl rec inner hw
  obtain ⟨hinnerRecords, houter⟩ := h.written_blocks hedge hl rec inner hw
  have hne : ∀ r : {r // r ∈ rs}, r.1.out ≠ [] := fun r e => by
    obtain ⟨-, -, -, -, hn, -⟩ := (hw r).spec _ List.mem_cons_self
    rw [(hw r).out, e] at hn
    exact hn rfl
  have hall : ∀ t ∈ rs', t.node.Nodup ∧
      (∀ a ∈ t.node, m.inCore a = true ∧ ∃ d ∈ P.recordNode m t, P.cutCode d = a) ∧
      (t.isBundled = true → ∀ j ∈ m.recordGroup t, ∃ y,
        m.portGaps[j]? = some (gapPair y) ∧ cutEquiv P (.seg y) ∈ P.recordNode m t) ∧
      t.out = (P.dartsOf t.out).map P.cutCode ∧ t.out ≠ [] ∧ (P.dartsOf t.out).Nodup ∧
      ∀ o ∈ P.dartsOf t.out, o ∈ P.recordNode m t ∧ (C.cut P).glue o ∉ P.recordNode m t :=
    fun t ht => by
      obtain ⟨r, hr⟩ := hmem' t ht
      exact (hw r).spec t hr
  have hnodeCore : ∀ t ∈ rs', ∀ a ∈ t.node, m.inCore a = true :=
    fun t ht a ha => ((hall t ht).2.1 a ha).1
  have hcore : ∀ d, d ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ↔
      m.inCore (P.cutCode d) = true := fun d => (h.inCore_iff_notMem_productDarts hedge d).symm
  have hrecOut : ∀ r : {r // r ∈ rs}, P.dartsOf (rec r).out = r.1.out := fun r => by
    rw [(hw r).out, dartsOf_map_cutCode]
  have hleafRec : ∀ t ∈ rs', m.isLeafRecord rs' t = true := fun t ht => by
    obtain ⟨r, hr⟩ := hmem' t ht
    rcases List.mem_cons.1 hr with rfl | hr
    · exact (hw r).pass rs' (hinnerRecords r)
    · obtain ⟨hb, hl', -⟩ := (hw r).inner t hr
      rw [CompressedPattern.isLeafRecord]
      exact (if_pos hb).trans hl'
  have hinto := fun (r : {r // r ∈ rs}) o ho => h.inCore_receiver_or hedge hl r.2 (o := o) ho
  have hglued : ∀ r : {r // r ∈ rs}, ∀ o ∈ r.1.out, (C.cut P).kind o = .glued := fun r o ho => by
    by_contra hk
    obtain ⟨h₁, h₂⟩ := hl.collapse.out_mem r.1 r.2 o ho
    exact h₂ (((C.cut P).glue_eq_self hk).symm ▸ h₁)
  -- the tests
  simp only [CompressedPattern.isCollapseList, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  refine ⟨⟨⟨hnodes, hgroups⟩, hleafRec⟩, fun t ht => ?_⟩
  rw [houter] at ht
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 ht
  refine ⟨?_, ?_⟩
  · obtain ⟨o, l, ho⟩ := List.exists_cons_of_ne_nil (hne r)
    have hmem₀ : o ∈ r.1.out := ho ▸ List.mem_cons_self
    rw [CompressedPattern.isIntoKept, (hw r).out, ho]
    simp only [List.map_cons, List.head?_cons, Option.map_some, Option.elim_some,
      h.glueCode_cutCode]
    refine (h.isKeptDart_cutCode_iff hedge hnodeCore ?_).2 ?_
    · rw [h.glueCode_cutCode, (C.cut P).glue_glue]
      exact (hinto r o hmem₀).imp id fun hc =>
        ⟨((C.cut P).kind_glue o).trans (hglued r o hmem₀), hc⟩
    · rw [hkeptDarts]
      exact hl.glue_out r.1 r.2 o hmem₀
  · rw [Bool.or_eq_true, List.all_eq_true]
    rcases hl.receivers r.1 r.2 with h' | ⟨hre, hdis, hin⟩
    · refine .inl fun a ha => ?_
      rw [(hw r).out, List.mem_map] at ha
      obtain ⟨o, ho, rfl⟩ := ha
      simp [CompressedPattern.inProduct, h.glueCode_cutCode, (hcore _).1 (h' o ho)]
    refine .inr ?_
    have hb : (rec r).isBundled = false := by
      by_contra hb
      rw [Bool.not_eq_false] at hb
      obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ (hne r)
      have hn := (((hw r).spec _ List.mem_cons_self).2.2.2.2.2.2 o
        ((hrecOut r).symm ▸ ho)).1
      rw [recordNode, if_pos hb] at hn
      have := h.inCore_eq_false_of_mem_groupGaps hedge hn
      rw [(hcore o).1 (hdis o ho)] at this
      cases this
    simp only [CompressedPattern.isIntoBundle, hb, Bool.not_false, Bool.true_and,
      List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    intro a ha
    rw [(hw r).out, List.mem_map] at ha
    obtain ⟨o, ho, rfl⟩ := ha
    obtain ⟨⟨p, hp⟩, hpd⟩ := hin o ho
    rw [h.glueCode_cutCode, hp]
    refine ⟨?_, by rw [cutCode_cutEquiv]; rfl⟩
    rw [← hp, CompressedPattern.inProduct, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      h.inCore_iff_notMem_productDarts hedge, not_not]
    exact hpd

open scoped Classical in
/-- The data of written groups are short. -/
theorem length_written_le {es rs : List (C.cut P).CapRecord}
    (hl : IsLeafList (isBundleClosed_parallelGaps.isProductSet hedge) es rs)
    (rec : {r // r ∈ rs} → PurgeRecord) (inner : {r // r ∈ rs} → List PurgeRecord)
    (hw : ∀ r, P.IsWrittenGroup m r.1 (rec r) (inner r))
    (hnodeCore : ∀ t ∈ (rs.attach.flatMap fun r => rec r :: inner r), ∀ a ∈ t.node,
      m.inCore a = true)
    (hnodes : ((rs.attach.flatMap fun r => rec r :: inner r).flatMap PurgeRecord.node).Nodup)
    (hgroupsDisj : (rs.attach.flatMap fun r => rec r :: inner r).Pairwise
      (fun a b => Disjoint (P.recordNode m a) (P.recordNode m b))) :
    (writePurgeData (rs.attach.flatMap fun r => rec r :: inner r)).length ≤
      12 * m.coreCodes.length := by
  classical
  set rs' := rs.attach.flatMap fun r => rec r :: inner r with hrs'
  have hmem' : ∀ t ∈ rs', ∃ r : {r // r ∈ rs}, t ∈ rec r :: inner r := fun t ht => by
    obtain ⟨r, -, ht⟩ := List.mem_flatMap.1 ht
    exact ⟨r, ht⟩
  have hsub : ∀ (r : {r // r ∈ rs}), ∀ t ∈ rec r :: inner r, ∀ d ∈ P.recordNode m t, d ∈ r.1.node :=
    fun r t ht d hd => ((hw r).union d).1 ⟨t, ht, hd⟩
  have hall : ∀ t ∈ rs', t.node.Nodup ∧
      (∀ a ∈ t.node, m.inCore a = true ∧ ∃ d ∈ P.recordNode m t, P.cutCode d = a) ∧
      (t.isBundled = true → ∀ j ∈ m.recordGroup t, ∃ y,
        m.portGaps[j]? = some (gapPair y) ∧ cutEquiv P (.seg y) ∈ P.recordNode m t) ∧
      t.out = (P.dartsOf t.out).map P.cutCode ∧ t.out ≠ [] ∧ (P.dartsOf t.out).Nodup ∧
      ∀ o ∈ P.dartsOf t.out, o ∈ P.recordNode m t ∧ (C.cut P).glue o ∉ P.recordNode m t :=
    fun t ht => by
      obtain ⟨r, hr⟩ := hmem' t ht
      exact (hw r).spec t hr
  have hrecOut : ∀ r : {r // r ∈ rs}, P.dartsOf (rec r).out = r.1.out := fun r => by
    rw [(hw r).out, dartsOf_map_cutCode]
  have hinto := fun (r : {r // r ∈ rs}) o ho => h.inCore_receiver_or hedge hl r.2 (o := o) ho
  refine h.length_writePurgeData_le hedge hnodeCore hnodes hgroupsDisj
    (fun t ht => (hall t ht).2.2.2) (K := rs.map CapRecord.node) fun o ho => ?_
  obtain ⟨t, ht, ho⟩ := List.mem_flatMap.1 ho
  obtain ⟨r, hr⟩ := hmem' t ht
  refine ⟨⟨r.1.node, List.mem_map_of_mem r.2,
    hsub r t hr o ((hall t ht).2.2.2.2.2.2 o ho).1⟩, ?_⟩
  rcases List.mem_cons.1 hr with rfl | hr
  · rw [hrecOut r] at ho
    exact .inl ⟨List.forall_mem_map.2 (mem_filter.1 (hl.glue_out r.1 r.2 o ho)).2,
      hinto r o ho⟩
  · obtain ⟨hp, hg⟩ := ((hw r).inner t hr).2.2 o ho
    exact .inr ⟨hp, (((hw r).spec _ List.mem_cons_self).2.1 _ hg).1⟩

open scoped Classical in
/-- **The purge data of written groups pass**: the program returns the table of a purge of the cut
by the list, and the data list darts of the cut and are short. -/
theorem exists_purgeTable_of_written {es rs : List (C.cut P).CapRecord}
    (hl : IsLeafList (isBundleClosed_parallelGaps.isProductSet hedge) es rs)
    (rec : {r // r ∈ rs} → PurgeRecord) (inner : {r // r ∈ rs} → List PurgeRecord)
    (hw : ∀ r, P.IsWrittenGroup m r.1 (rec r) (inner r))
    (hseam : ∀ d, (C.cut P).mark d = true → (C.cut P).kind d = .lake)
    (hcorner : (C.cut P).IsVertexCapped)
    (htest : P.HasUsefulReceivers es rs) :
    ∃ (p : PurgeData) (C₂ : PatternedComplex),
      (C.cut P).IsPurgedBy (P.bundleVerticals P.parallelGaps) rs C₂ ∧
      m.purgeTable p = some C₂.table ∧
      (∀ a, (∃ r ∈ p, a ∈ r.node ∨ a ∈ r.out) → ∃ e, P.cutCode e = a) ∧
      (writePurgeData p).length ≤ 12 * m.coreCodes.length := by
  classical
  set rs' := rs.attach.flatMap fun r => rec r :: inner r with hrs'
  have hmem' : ∀ t ∈ rs', ∃ r : {r // r ∈ rs}, t ∈ rec r :: inner r := fun t ht => by
    obtain ⟨r, -, ht⟩ := List.mem_flatMap.1 ht
    exact ⟨r, ht⟩
  obtain ⟨hgroupsDisj, hnodes, -, hkeptDarts⟩ := written_apart hedge hl rec inner hw
  obtain ⟨-, houter⟩ := h.written_blocks hedge hl rec inner hw
  have hcollapse := h.isCollapseList_written hedge hl rec inner hw
  have hall : ∀ t ∈ rs', t.node.Nodup ∧
      (∀ a ∈ t.node, m.inCore a = true ∧ ∃ d ∈ P.recordNode m t, P.cutCode d = a) ∧
      (t.isBundled = true → ∀ j ∈ m.recordGroup t, ∃ y,
        m.portGaps[j]? = some (gapPair y) ∧ cutEquiv P (.seg y) ∈ P.recordNode m t) ∧
      t.out = (P.dartsOf t.out).map P.cutCode ∧ t.out ≠ [] ∧ (P.dartsOf t.out).Nodup ∧
      ∀ o ∈ P.dartsOf t.out, o ∈ P.recordNode m t ∧ (C.cut P).glue o ∉ P.recordNode m t :=
    fun t ht => by
      obtain ⟨r, hr⟩ := hmem' t ht
      exact (hw r).spec t hr
  have hnodeCore : ∀ t ∈ rs', ∀ a ∈ t.node, m.inCore a = true :=
    fun t ht a ha => ((hall t ht).2.1 a ha).1
  -- the plates
  obtain ⟨C₁, hV, hlist, D, W₁, hW₁, L₁, hL₁, hE₁, hD, hW₁spec, -, hclause, -⟩ :=
    hl.exists_isPurgedBy hedge hseam hcorner htest
  have hrows : m.topRows rs' =
      List.ofFn fun i => ((D.side i).map P.cutCode, (D.succ i : ℕ), D.line i) := by
    have hplates : (rs.attach.map fun r => rec r).map
          (fun r => (r.out.map m.glueCode, (r.lakes : ℕ))) =
        ((C.cut P).receivedPlates rs).map fun q => (q.1.map P.cutCode, q.2) := by
      rw [List.map_map, receivedPlates, List.map_map]
      conv_rhs => rw [← rs.attach_map_subtype_val, List.map_map]
      refine List.map_congr_left fun ⟨r, hr⟩ _ => ?_
      simp only [Function.comp_apply, (hw _).out, (hw _).lakes, List.map_map]
      exact Prod.ext (List.map_congr_left fun d _ => h.glueCode_cutCode d) rfl
    rw [CompressedPattern.topRows, CompressedPattern.innerRows, houter, hplates, plateRows_map,
      ← hD.rows_eq, List.map_ofFn]
    rfl
  have hkeptEq : D.kept = (C.cut P).keptDarts (P.capRecords m rs') :=
    hkeptDarts.symm ▸ hD.kept_eq
  have hkept : ∀ d, m.inCore (P.cutCode d) = true →
      (m.isKeptDart rs' (P.cutCode d) = true ↔ d ∈ D.kept) := fun d hd => by
    rw [hkeptEq]
    exact h.isKeptDart_cutCode_iff hedge hnodeCore (.inl hd)
  have hrec : P.HasBundlePlates D := hl.hasBundlePlates hD
  have hrestnd := h.nodup_restCodes hedge rs'
  obtain ⟨W, hW, L, hL, hWspec, hLspec, hLcodes, htable⟩ :=
    h.exists_restList hedge hrows hrestnd hkept
  obtain rfl : W₁ = W := Finset.ext fun d => (hW₁spec d).trans (hWspec d).symm
  have hcapped : ((((C.cut P).plated D).unglue hW).restrict L hL).IsVertexCapped :=
    ((PlateData.isVertexCapped_plated (D := D) hcorner).unglue hW).restrict hL
  have hE := isTruncatable_openBridge hcapped
  have htop := h.isTopPlating_of_plateData hedge hrows hkeptEq hnodeCore hrec
  have hM := h.isMapsOf_topMaps hedge hrows hW hWspec
  have hdrop : m.areBundleRestsDroppable rs' = true :=
    (h.areBundleRestsDroppable_iff hedge hrec hW hWspec hrows hM hkeptEq hnodeCore).2
      hclause
  have hclosed : ∀ u ∈ m.restCodes rs', (m.topMaps rs').glue u ∈ m.restCodes rs' := by
    intro u hu
    rw [← hLcodes] at hu ⊢
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
    exact List.mem_map.2 ⟨_, hL.glue_mem x hx, (hM.glue x).symm⟩
  have hdata : m.isPurgeData rs' = true := by
    simp only [CompressedPattern.isPurgeData, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    exact ⟨⟨⟨⟨⟨hcollapse, htop⟩, hdrop⟩, hrestnd⟩, hclosed⟩,
      htable ▸ (isVertexCapped_table _).2 hcapped⟩
  refine ⟨rs', ((((C.cut P).plated D).unglue hW).restrict L hL).truncateSeamed hE,
    ⟨hV, hlist, D, W₁, hW, L, hL, hE, hD, hWspec, hLspec, hclause, rfl⟩, ?_, ?_, ?_⟩
  · rw [CompressedPattern.purgeTable, if_pos hdata, ← htable, table_truncateBoundary hE]
  · rintro a ⟨t, ht, ha | ha⟩
    · obtain ⟨d, -, e⟩ := ((hall t ht).2.1 a ha).2
      exact ⟨d, e⟩
    · rw [(hall t ht).2.2.2.1, List.mem_map] at ha
      obtain ⟨d, -, e⟩ := ha
      exact ⟨d, e⟩
  · -- the size
    exact h.length_written_le hedge hl rec inner hw hnodeCore hnodes hgroupsDisj

open scoped Classical in
/-- **A list with all leaves gives purge data that pass**: the program returns the table of a
purge of the cut by that list, and the data list darts of the cut and are written with at most
twelve numbers for each dart of the core. -/
theorem exists_purgeTable {es rs : List (C.cut P).CapRecord}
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
    (hcorner : (C.cut P).IsVertexCapped)
    (htest : P.HasUsefulReceivers es rs) :
    ∃ (p : PurgeData) (C₂ : PatternedComplex),
      (C.cut P).IsPurgedBy (P.bundleVerticals P.parallelGaps) rs C₂ ∧
      m.purgeTable p = some C₂.table ∧
      (∀ a, (∃ r ∈ p, a ∈ r.node ∨ a ∈ r.out) → ∃ e, P.cutCode e = a) ∧
      (writePurgeData p).length ≤ 12 * m.coreCodes.length := by
  choose rec inner hw using fun r : {r // r ∈ rs} =>
    h.exists_records hedge hl hes hleaf hmark hnode hcap hseam r.2
  exact h.exists_purgeTable_of_written hedge hl rec inner hw hseam hcorner htest

end Pattern.IsCompressedBy

end PatternedComplex

end NormalSurfaces.Knottedness
