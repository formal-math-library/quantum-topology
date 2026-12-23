/-
The collapsed groups of tested data.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.CollapsePlates
import Canon.Lemmas.NormalSurfaces.Knottedness.LeafBundle
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseNode

/-!
# The collapse list of a purge given on codes

Records that pass their tests give groups of the cut that may be collapsed: those of the core are
apart as their lists are, those inside the bundle as they hold whole components with apart ports.
A group with groups inside it is collapsed with them: the groups inside no other, each taken with
those inside it, make the collapse list, and leave the same darts.

## Main definitions

* `Pattern.mergedRecords`: the groups inside no other, each with those inside it.

## Main results

* `IsCompressedBy.disjoint_recordNode`: the groups of tested records are apart.
* `IsCompressedBy.isCollapseList_mergedRecords`: tested records give a collapse list.
* `PlateData.IsPlateOf.mem_kept_of_mem`: the receivers are kept.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Finset

/-- The receivers of listed plates are kept. -/
theorem PlateData.IsPlateOf.mem_kept_of_mem {C : PatternedComplex} {D : C.PlateData}
    {K : Finset (Fin C.size)} {plates : List (List (Fin C.size) × ℕ)}
    (h : D.IsPlateOf K plates) {p : List (Fin C.size) × ℕ} (hp : p ∈ plates) {e : Fin C.size}
    (he : e ∈ p.1) : e ∈ K := by
  have hmem : e ∈ (plateRows 0 plates).filterMap Prod.fst := by
    rw [filterMap_fst_plateRows, List.mem_flatMap]
    exact ⟨p, hp, he⟩
  obtain ⟨row, hrow, hfst⟩ := List.mem_filterMap.1 hmem
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (h.rows_eq ▸ hrow)
  exact h.kept_eq ▸ D.side_mem i _ hfst

namespace Pattern

open CompressedPattern

variable {C : PatternedComplex}

open scoped Classical in
/-- The groups of the records inside no other, each with the groups inside it. -/
noncomputable def mergedRecords (P : C.Pattern) (m : CompressedPattern) (rs : List PurgeRecord) :
    List (C.cut P).CapRecord :=
  (m.outerRecords rs).map fun r =>
    ⟨univ.filter fun d => d ∈ P.recordNode m r ∨
        ∃ s ∈ m.innerRecords rs r, d ∈ P.recordNode m s,
      P.dartsOf r.out, r.lakes⟩

variable {P : C.Pattern} {m : CompressedPattern}

/-- The plates of the merged groups are those of the groups inside no other. -/
theorem receivedPlates_mergedRecords (rs : List PurgeRecord) :
    (C.cut P).receivedPlates (P.mergedRecords m rs) =
      (C.cut P).receivedPlates (P.capRecords m (m.outerRecords rs)) := by
  simp [receivedPlates, mergedRecords, capRecords, Function.comp_def]

/-- The merged groups hold the same darts. -/
theorem keptDarts_mergedRecords (rs : List PurgeRecord) :
    (C.cut P).keptDarts (P.mergedRecords m rs) = (C.cut P).keptDarts (P.capRecords m rs) := by
  classical
  ext d
  simp only [keptDarts, capRecords, mergedRecords, mem_filter, mem_univ, true_and,
    List.forall_mem_map, not_or, not_exists, not_and]
  refine ⟨fun h s hs => ?_, fun h r hr => ⟨h r (List.mem_filter.1 hr).1,
    fun s hs => h s (List.mem_filter.1 hs).1⟩⟩
  by_cases ho : s ∈ m.outerRecords rs
  · exact (h s ho).1
  obtain ⟨r, hr, hin⟩ : ∃ r ∈ rs, m.isInnerRecord r s = true := by
    simpa [CompressedPattern.outerRecords, hs] using ho
  refine (h r (List.mem_filter.2 ⟨hr, List.all_eq_true.2 fun q _ => ?_⟩)).2 s
    (List.mem_filter.2 ⟨hs, hin⟩)
  have hne : r.isBundled = false := by
    by_contra hb
    rw [Bool.not_eq_false] at hb
    simp only [PurgeRecord.isBundled, List.isEmpty_iff] at hb
    simp [CompressedPattern.isInnerRecord, hb, Option.elim] at hin
    grind
  simp [CompressedPattern.isInnerRecord, hne]

namespace IsCompressedBy

variable (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include h hedge

/-- **Tested records with apart lists and apart ports have apart groups.** -/
theorem disjoint_recordNode {rs : List PurgeRecord} {r s : PurgeRecord}
    (hr : m.isLeafRecord rs r = true) (hs : m.isLeafRecord rs s = true)
    (hnode : r.node.Disjoint s.node)
    (hgroup : r.isBundled = true → s.isBundled = true →
      (m.recordGroup r).Disjoint (m.recordGroup s)) :
    Disjoint (P.recordNode m r) (P.recordNode m s) := by
  classical
  rw [Finset.disjoint_left]
  intro d hdr hds
  rw [recordNode] at hdr hds
  split_ifs at hdr hds with hbr hbs hbs
  · rw [(isBundleClosed_groupGaps _).mem_productDarts_iff] at hdr hds
    obtain ⟨y, hyx, -, j, hj, hjy⟩ := (mem_filter.1 hdr).2
    have hseeds : ∀ i ∈ s.out.map m.portAt, i ≤ m.portGaps.length := fun i hi => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hi
      exact List.idxOf_le_length
    obtain ⟨z, hzx, hz, hzj⟩ := (mem_filter.1 hds).2
    refine hgroup hbr hbs hj ((h.mem_groupGaps_portGroup_iff hedge hseeds hjy).1 ?_)
    exact mem_filter.2 ⟨mem_univ _, z,
      P.bundleSetoid.trans' hzx (P.bundleSetoid.symm' hyx), hz, hzj⟩
  · rw [List.mem_toFinset, mem_dartsOf] at hds
    exact absurd (inCore_of_mem_node hs hds)
      (by rw [h.inCore_eq_false_of_mem_groupGaps hedge hdr]; decide)
  · rw [List.mem_toFinset, mem_dartsOf] at hdr
    exact absurd (inCore_of_mem_node hr hdr)
      (by rw [h.inCore_eq_false_of_mem_groupGaps hedge hds]; decide)
  · rw [List.mem_toFinset, mem_dartsOf] at hdr hds
    exact hnode hdr hds

/-- The groups of tested records are apart, two by two. -/
theorem pairwise_disjoint_recordNode {rs : List PurgeRecord} (hrs : m.isCollapseList rs = true) :
    rs.Pairwise fun r s => Disjoint (P.recordNode m r) (P.recordNode m s) := by
  classical
  simp only [CompressedPattern.isCollapseList, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hrs
  obtain ⟨⟨⟨hnodes, hgroups⟩, hleaf⟩, -⟩ := hrs
  have hp₁ : rs.Pairwise fun r s => r.node.Disjoint s.node :=
    (List.nodup_flatMap.1 hnodes).2
  have hp₂ : rs.Pairwise fun r s => r.isBundled = true → s.isBundled = true →
      (m.recordGroup r).Disjoint (m.recordGroup s) :=
    (List.pairwise_filter.1 (List.nodup_flatMap.1 hgroups).2).imp fun hd hr hs => hd hr hs
  exact (hp₁.and hp₂).imp_of_mem fun hr hs hd =>
    h.disjoint_recordNode hedge (hleaf _ hr) (hleaf _ hs) hd.1 hd.2

/-- The chains of the merged groups lead out of their groups. -/
theorem out_mem_mergedRecords {rs : List PurgeRecord} (hrs : m.isCollapseList rs = true)
    (hout : ∀ r ∈ m.outerRecords rs, ∀ o ∈ P.dartsOf r.out,
      (C.cut P).glue o ∈ (C.cut P).keptDarts (P.capRecords m rs))
    {r : PurgeRecord} (hr : r ∈ m.outerRecords rs) {o : Fin (C.cut P).size}
    (ho : o ∈ P.dartsOf r.out) :
    o ∈ P.recordNode m r ∧ (C.cut P).glue o ∉ P.recordNode m r ∧
      ∀ s ∈ m.innerRecords rs r, (C.cut P).glue o ∉ P.recordNode m s := by
  classical
  simp only [CompressedPattern.isCollapseList, Bool.and_eq_true, List.all_eq_true] at hrs
  obtain ⟨d, hd, -, -, h₁, h₂, -⟩ := h.exists_out_of_isLeafRecord hedge
    (hrs.1.2 r (List.mem_filter.1 hr).1) ((P.mem_dartsOf).1 ho)
  obtain rfl := P.cutCode_injective hd
  refine ⟨h₁, h₂, fun s hs hm => ?_⟩
  have := hout r hr _ ho
  simp only [keptDarts, capRecords, mem_filter, mem_univ, true_and, List.forall_mem_map] at this
  exact this s (List.mem_filter.1 hs).1 hm

open scoped Classical in
/-- **A group of the core with the groups inside it may be collapsed**, as a cap. -/
theorem isCollapsible_merged (hs : (C.cut P).HasSteadyBridges) (hcorner : (C.cut P).IsVertexCapped)
    (hsep : (C.cut P).HasSeparateCaps)
    (hseam : ∀ d, (C.cut P).mark d = true → (C.cut P).kind d = .lake)
    (hM : (C.cut P).HasClosedMarks) {rs : List PurgeRecord} (hrs : m.isCollapseList rs = true)
    (hout : ∀ r ∈ m.outerRecords rs, ∀ o ∈ P.dartsOf r.out,
      (C.cut P).glue o ∈ (C.cut P).keptDarts (P.capRecords m rs))
    {r : PurgeRecord} (hr : r ∈ m.outerRecords rs) (hb : r.isBundled = false) :
    (C.cut P).IsCollapsible (P.bundleVerticals P.parallelGaps)
      ⟨univ.filter fun d => d ∈ P.recordNode m r ∨
          ∃ s ∈ m.innerRecords rs r, d ∈ P.recordNode m s,
        P.dartsOf r.out, r.lakes⟩ := by
  classical
  have hchain := fun o ho => h.out_mem_mergedRecords hedge hrs hout hr (o := o) ho
  have hdisj := h.pairwise_disjoint_recordNode hedge hrs
  simp only [CompressedPattern.isCollapseList, Bool.and_eq_true, List.all_eq_true] at hrs
  have hleaf := hrs.1.2
  have hrm := (List.mem_filter.1 hr).1
  obtain ⟨hQ, D, out, hD, hfor, hcap⟩ := h.exists_node_isCap hedge hb (hleaf r hrm)
    fun s hs => hleaf s (List.mem_filter.1 hs).1
  have hib : ∀ s ∈ m.innerRecords rs r, s.isBundled = true := fun s hs => by
    have := (List.mem_filter.1 hs).2
    simp only [CompressedPattern.isInnerRecord, Bool.and_eq_true] at this
    exact this.1
  have hcore : ∀ d ∈ P.recordNode m r, ∀ s ∈ m.innerRecords rs r, d ∉ P.recordNode m s :=
    fun d hd s hs hm => by
    rw [recordNode, if_pos (hib s hs)] at hm
    rw [recordNode, if_neg (by simp [hb]), List.mem_toFinset, mem_dartsOf] at hd
    exact absurd (inCore_of_mem_node (hleaf r hrm) hd)
      (by rw [h.inCore_eq_false_of_mem_groupGaps hedge hm]; decide)
  have hinto : ∀ s ∈ m.innerRecords rs r, ∀ o ∈ P.dartsOf s.out,
      (C.cut P).glue o ∈ P.recordNode m r := fun s hs _ ho =>
    hD.mem_kept_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hs)) (List.mem_map_of_mem ho)
  have hnode : (univ.filter fun d => d ∈ P.recordNode m r ∨
      ∃ s ∈ m.innerRecords rs r, d ∈ P.recordNode m s).filter
        (fun d => ∀ c ∈ P.capRecords m (m.innerRecords rs r), d ∉ c.node) = P.recordNode m r := by
    ext d
    simp only [capRecords, mem_filter, mem_univ, true_and, List.forall_mem_map]
    refine ⟨fun ⟨h₁, h₂⟩ => h₁.elim id fun ⟨s, hs, hm⟩ => absurd hm (h₂ s hs),
      fun hd => ⟨.inl hd, hcore d hd⟩⟩
  obtain ⟨D₀, out₀, hD₀, hfor₀, hcap₀⟩ := (isCap_node_iff hs hcorner hsep hseam hM
    (isBundleClosed_parallelGaps.isProductSet (P := P) hedge)
    (r := ⟨univ.filter fun d => d ∈ P.recordNode m r ∨
        ∃ s ∈ m.innerRecords rs r, d ∈ P.recordNode m s,
      P.dartsOf r.out, r.lakes⟩) (inner := P.capRecords m (m.innerRecords rs r))
    (hdisj := by rw [capRecords, List.pairwise_map]; exact hdisj.filter _)
    (hsub := fun c hc d hd => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc
      exact mem_filter.2 ⟨mem_univ _, .inr ⟨s, hs, hd⟩⟩)
    (hcol := fun c hc => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc
      have := hleaf s (List.mem_filter.1 hs).1
      rw [CompressedPattern.isLeafRecord, if_pos (hib s hs)] at this
      exact h.isCollapsible_of_bundled hedge (hib s hs) this)
    (hinner := fun c hc o ho => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc
      obtain ⟨d, hd, -, -, h₁, -, -⟩ := h.exists_out_of_isLeafRecord hedge
        (hleaf s (List.mem_filter.1 hs).1) ((P.mem_dartsOf).1 ho)
      obtain rfl := P.cutCode_injective hd
      refine ⟨h₁, mem_filter.2 ⟨mem_univ _, .inl (hinto s hs _ ho)⟩, fun t ht => ?_⟩
      obtain ⟨t, ht', rfl⟩ := List.mem_map.1 ht
      exact hcore _ (hinto s hs _ ho) t ht')
    (hout := fun o ho => ⟨mem_filter.2 ⟨mem_univ _, .inl (hchain o ho).1⟩,
      fun hm => (mem_filter.1 hm).2.elim (hchain o ho).2.1
        fun ⟨s, hs, hm⟩ => (hchain o ho).2.2 s hs hm,
      fun c hc => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc
        exact hcore _ (hchain o ho).1 s hs⟩)
    (hD := ⟨hD.kept_eq.trans hnode.symm, hD.rows_eq⟩) (hfor := hfor)).1 hcap
  exact ⟨hQ, D₀, out₀, hD₀, hfor₀, .inl hcap₀⟩

/-- **Tested records give a collapse list**, when the chains of the groups inside no other lead
to kept darts. -/
theorem isCollapseList_mergedRecords (hs : (C.cut P).HasSteadyBridges)
    (hcorner : (C.cut P).IsVertexCapped) (hsep : (C.cut P).HasSeparateCaps)
    (hseam : ∀ d, (C.cut P).mark d = true → (C.cut P).kind d = .lake)
    (hM : (C.cut P).HasClosedMarks) {rs : List PurgeRecord} (hrs : m.isCollapseList rs = true)
    (hout : ∀ r ∈ m.outerRecords rs, ∀ o ∈ P.dartsOf r.out,
      (C.cut P).glue o ∈ (C.cut P).keptDarts (P.capRecords m rs)) :
    (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) (P.mergedRecords m rs) := by
  classical
  have hrs' := hrs
  have hdisj := h.pairwise_disjoint_recordNode hedge hrs
  simp only [CompressedPattern.isCollapseList, Bool.and_eq_true, List.all_eq_true] at hrs'
  obtain ⟨⟨⟨hnodes, -⟩, hleaf⟩, houter⟩ := hrs'
  have hsep' : ∀ s ∈ rs, ∀ t ∈ rs, s ≠ t → Disjoint (P.recordNode m s) (P.recordNode m t) :=
    have : Std.Symm fun s t => Disjoint (P.recordNode m s) (P.recordNode m t) :=
      ⟨fun _ _ e => e.symm⟩
    fun s hs t ht => hdisj.forall hs ht
  have hinner : ∀ r s, s ∈ m.innerRecords rs r → s ∈ rs ∧ s.isBundled = true ∧
      ∃ o, s.out.head? = some o ∧ m.glueCode o ∈ r.node := fun r s hs => by
    obtain ⟨hs, hin⟩ := List.mem_filter.1 hs
    simp only [CompressedPattern.isInnerRecord, Bool.and_eq_true] at hin
    refine ⟨hs, hin.1, ?_⟩
    cases ho : s.out.head? <;> simp_all
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mergedRecords, List.pairwise_map]
    refine (List.Pairwise.sublist List.filter_sublist
      ((List.nodup_flatMap.1 (of_decide_eq_true hnodes)).2.and hdisj)).imp_of_mem
      fun {r r'} hr hr' hd => Finset.disjoint_left.2 fun d hd₁ hd₂ => ?_
    obtain ⟨hrm, hro⟩ := List.mem_filter.1 hr
    obtain ⟨hrm', hro'⟩ := List.mem_filter.1 hr'
    have hne : ∀ {q} {s}, q ∈ rs → (rs.all fun t => !m.isInnerRecord t q) = true →
        ∀ {r}, r ∈ rs → s ∈ m.innerRecords rs r → q ≠ s := fun _ hq r hr hs e => by
      subst e
      have := List.all_eq_true.1 hq r hr
      simp [(List.mem_filter.1 hs).2] at this
    rcases (mem_filter.1 hd₁).2 with h₁ | ⟨s, hs, h₁⟩ <;>
      rcases (mem_filter.1 hd₂).2 with h₂ | ⟨s', hs', h₂⟩
    · exact disjoint_left.1 hd.2 h₁ h₂
    · exact disjoint_left.1 (hsep' _ hrm _ (hinner r' s' hs').1 (hne hrm hro hrm' hs')) h₁ h₂
    · exact disjoint_left.1 (hsep' _ hrm' _ (hinner r s hs).1 (hne hrm' hro' hrm hs)) h₂ h₁
    · by_cases e : s = s'
      · subst e
        obtain ⟨o, ho, ho₁⟩ := (hinner r s hs).2.2
        obtain ⟨o', ho', ho₂⟩ := (hinner r' s hs').2.2
        obtain rfl := Option.some.inj (ho.symm.trans ho')
        exact hd.1 ho₁ ho₂
      · exact disjoint_left.1 (hsep' _ (hinner r s hs).1 _ (hinner r' s' hs').1 e) h₁ h₂
  · intro c hc o ho
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
    obtain ⟨h₁, h₂, h₃⟩ := h.out_mem_mergedRecords hedge hrs hout hr ho
    refine ⟨mem_filter.2 ⟨mem_univ _, .inl h₁⟩, fun hm => ?_⟩
    exact (mem_filter.1 hm).2.elim h₂ fun ⟨s, hs, hm⟩ => h₃ s hs hm
  · intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
    have hinto := (houter r hr).1
    simp only [CompressedPattern.isIntoKept] at hinto
    have hmap := h.map_cutCode_out hedge (hleaf r (List.mem_filter.1 hr).1)
    simp only [CapRecord.isInto, CapRecord.receiver]
    cases hdo : P.dartsOf r.out with
    | nil => rw [← hmap, hdo] at hinto; simp at hinto
    | cons o l =>
      simp only [List.head?_cons, Option.map_some, Option.elim_some, decide_eq_true_eq,
        keptDarts_mergedRecords]
      exact hout r hr o (hdo ▸ List.mem_cons_self)
  · intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
    by_cases hb : r.isBundled = true
    · have := hleaf r (List.mem_filter.1 hr).1
      rw [CompressedPattern.isLeafRecord, if_pos hb] at this
      have hnone : ∀ s, s ∉ m.innerRecords rs r := fun s hs => by
        obtain ⟨-, -, o, -, ho⟩ := hinner r s hs
        rw [PurgeRecord.isBundled, List.isEmpty_iff] at hb
        simp [hb] at ho
      simpa [hnone] using h.isCollapsible_of_bundled hedge hb this
    · exact h.isCollapsible_merged hedge hs hcorner hsep hseam hM hrs hout hr
        (Bool.eq_false_iff.2 hb)

end IsCompressedBy

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
