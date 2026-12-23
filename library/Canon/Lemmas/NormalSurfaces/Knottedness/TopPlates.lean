/-
The plates after all collapses of a purge given on codes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeGroups
import Canon.Lemmas.NormalSurfaces.Knottedness.RestTable

/-!
# The plates after all collapses

The test of the plates of a purge looks at the core and at the ports only.  The cells between
parallel discs that are outside all groups are closed under the maps by themselves, as the groups
inside the bundle hold whole components.  So data that pass give plate data for the kept darts.

## Main results

* `IsCompressedBy.exists_topPlates`: the plate data of tested data.
-/

namespace NormalSurfaces.Knottedness

/-- A glued side of the rows of listed plates is from one of the lists. -/
theorem exists_of_mem_plateRows {α : Type*} : ∀ {start : ℕ} {ps : List (List α × ℕ)}
    {row : Option α × ℕ × Bool}, row ∈ plateRows start ps → ∀ {a : α}, row.1 = some a →
      ∃ p ∈ ps, a ∈ p.1
  | _, [], _, hrow, _, _ => by simp [plateRows] at hrow
  | _, p :: l, _, hrow, a, ha => by
    rcases List.mem_append.1 hrow with hr | hr
    · simp only [capRows, List.mem_map] at hr
      obtain ⟨i, -, rfl⟩ := hr
      exact ⟨p, List.mem_cons_self, List.mem_of_getElem? ha⟩
    · obtain ⟨q, hq, hqa⟩ := exists_of_mem_plateRows hr ha
      exact ⟨q, List.mem_cons_of_mem _ hq, hqa⟩

namespace PatternedComplex

open Finset

variable {C : PatternedComplex}

/-- A property that is handed on by the rotation and the flip is one of whole cells. -/
theorem cell_iff {p : Fin C.size → Prop} (hr : ∀ d, p d → p (C.rot d))
    (hf : ∀ d, p d → p (C.flip d)) (d : Fin C.size) :
    (p (C.rot d) ↔ p d) ∧ (p (C.flip d) ↔ p d) ∧ (p (C.next d) ↔ p d) := by
  have h₁ : ∀ d, p (C.rot d) ↔ p d := fun d =>
    ⟨fun h => C.rot_rot_rot d ▸ hr _ (hr _ h), hr d⟩
  have h₂ : ∀ d, p (C.flip d) ↔ p d := fun d => ⟨fun h => C.flip_flip d ▸ hf _ h, hf d⟩
  exact ⟨h₁ d, h₂ d, by rw [next_apply, h₁, h₂]⟩

namespace Pattern.IsCompressedBy

variable {P : C.Pattern} {m : CompressedPattern} (h : P.IsCompressedBy m)
variable (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include h hedge

/-- The core consists of whole cells. -/
theorem inCore_cell_iff (d : Fin (C.cut P).size) :
    (m.inCore (P.cutCode ((C.cut P).rot d)) = true ↔ m.inCore (P.cutCode d) = true) ∧
      (m.inCore (P.cutCode ((C.cut P).flip d)) = true ↔ m.inCore (P.cutCode d) = true) ∧
      (m.inCore (P.cutCode ((C.cut P).next d)) = true ↔ m.inCore (P.cutCode d) = true) := by
  obtain ⟨L, -, hL, hiff, hr, hf⟩ := h.exists_core hedge
  have hmem : ∀ x, x ∈ L ↔ m.inCore (P.cutCode x) = true := fun x => by
    rw [hiff, h.inCore_cutCode_iff hedge]
  simp only [← hmem]
  exact cell_iff (p := fun x => x ∈ L) hr hf d

/-- A glued dart outside the core has in its region a segment at a parallel glued gap. -/
theorem exists_seg_of_not_inCore {d : Fin (C.cut P).size} (hk : (C.cut P).kind d = .glued)
    (hc : m.inCore (P.cutCode d) = false) :
    ∃ x : Place P.count, P.IsParallelGap x ∧ C.kind x.1 = .glued ∧
      (cutEquiv P (.seg x) = d ∨ cutEquiv P (.seg x) = (C.cut P).next d) := by
  rw [Bool.eq_false_iff, ne_eq, h.inCore_cutCode_iff hedge, not_not] at hc
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [Equiv.symm_apply_apply] at hc
  rw [cut_kind] at hk
  rcases u with x | p | p
  · exact ⟨x, hc, hk, .inl rfl⟩
  · exact ⟨(P.arc p).place, hc, (P.kind_arc p).trans hk, .inr (cut_next P (.along p)).symm⟩
  · simp [cutKind] at hk

/-- Along a glued region the partners are in the core together. -/
theorem inCore_glue_next_iff {d : Fin (C.cut P).size} (hk : (C.cut P).kind d = .glued) :
    m.inCore (P.cutCode ((C.cut P).glue ((C.cut P).next d))) = true ↔
      m.inCore (P.cutCode ((C.cut P).glue d)) = true := by
  have hback : (C.cut P).next ((C.cut P).glue ((C.cut P).next d)) = (C.cut P).glue d :=
    (C.cut P).next_glue_next d hk
  rw [← (h.inCore_cell_iff hedge ((C.cut P).glue ((C.cut P).next d))).2.2, hback]

/-- A group that passes its test lists darts of the core, and the regions of its chain are in
the core or glued into it. -/
theorem isLeafRecord_spec {rs : List CompressedPattern.PurgeRecord}
    {r : CompressedPattern.PurgeRecord} (hr : m.isLeafRecord rs r = true) :
    (∀ a ∈ r.node, m.inCore a = true) ∧
      ∀ o ∈ r.out, ∃ d, P.cutCode d = o ∧
        (m.inCore (P.cutCode d) = true ∨ m.inCore (P.cutCode ((C.cut P).glue d)) = true) := by
  rw [CompressedPattern.isLeafRecord] at hr
  split_ifs at hr with hb
  · simp only [CompressedPattern.isBundledLeaf, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hr
    refine ⟨fun a ha => ?_, fun o ho => ?_⟩
    · rw [CompressedPattern.PurgeRecord.isBundled, List.isEmpty_iff] at hb
      simp [hb] at ha
    · obtain ⟨⟨-, hg⟩, hgg⟩ := hr.1.1.1.1.1 o ho
      obtain ⟨e, he⟩ := h.exists_cutCode_of_inCore hedge hg
      refine ⟨(C.cut P).glue e, ?_, .inr ?_⟩
      · rw [← h.glueCode_cutCode, he, hgg]
      · rwa [(C.cut P).glue_glue, he]
  · simp only [CompressedPattern.isNode, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hr
    refine ⟨hr.1.1.1.1.2, fun o ho => ?_⟩
    have hin := hr.1.1.1.1.2 o (hr.1.1.1.2 o ho).1.1.1
    obtain ⟨d, hd⟩ := h.exists_cutCode_of_inCore hedge hin
    exact ⟨d, hd, .inl (hd ▸ hin)⟩

/-- Outside the core the darts outside all groups make whole cells. -/
theorem keptDarts_cell_iff {rs : List CompressedPattern.PurgeRecord}
    (hnode : ∀ s ∈ rs, ∀ a ∈ s.node, m.inCore a = true) {d : Fin (C.cut P).size}
    (hd : m.inCore (P.cutCode d) = false) :
    ((C.cut P).rot d ∈ (C.cut P).keptDarts (P.capRecords m rs) ↔
        d ∈ (C.cut P).keptDarts (P.capRecords m rs)) ∧
      ((C.cut P).flip d ∈ (C.cut P).keptDarts (P.capRecords m rs) ↔
        d ∈ (C.cut P).keptDarts (P.capRecords m rs)) := by
  have hstep : ∀ s ∈ rs, ((C.cut P).rot d ∈ P.recordNode m s ↔ d ∈ P.recordNode m s) ∧
      ((C.cut P).flip d ∈ P.recordNode m s ↔ d ∈ P.recordNode m s) := by
    intro s hs
    rw [recordNode]
    split_ifs with hb
    · have := cell_iff (p := fun x => x ∈ (C.cut P).productDarts _) (fun x => rot_mem_productDarts)
        (fun x => ((isBundleClosed_groupGaps (P := P) (m := m) (m.recordGroup s)).isProductSet
          hedge).flip_mem_productDarts) d
      exact ⟨this.1, this.2.1⟩
    · have hout : ∀ e, (m.inCore (P.cutCode e) = true ↔ m.inCore (P.cutCode d) = true) →
          e ∉ (P.dartsOf s.node).toFinset := fun e he hm => by
        rw [List.mem_toFinset, mem_dartsOf] at hm
        simp [he.1 (hnode s hs _ hm)] at hd
      obtain ⟨h₁, h₂, -⟩ := h.inCore_cell_iff hedge d
      exact ⟨iff_of_false (hout _ h₁) (hout d Iff.rfl), iff_of_false (hout _ h₂) (hout d Iff.rfl)⟩
  simp only [keptDarts, capRecords, mem_filter, mem_univ, true_and, List.forall_mem_map]
  exact ⟨forall₂_congr fun s hs => not_congr (hstep s hs).1,
    forall₂_congr fun s hs => not_congr (hstep s hs).2⟩

/-- The receiving darts of the plates after all collapses. -/
theorem receiver_spec {rs : List CompressedPattern.PurgeRecord}
    (hrs : ∀ r ∈ rs, m.isLeafRecord rs r = true) {a : CutCode}
    (ha : a ∈ (m.topRows rs).filterMap Prod.fst) :
    ∃ c, P.cutCode c = a ∧
      (m.inCore (P.cutCode c) = true ∨ m.inCore (P.cutCode ((C.cut P).glue c)) = true) := by
  obtain ⟨row, hrow, hfst⟩ := List.mem_filterMap.1 ha
  simp only [CompressedPattern.topRows, CompressedPattern.innerRows] at hrow
  obtain ⟨p, hp, hpa⟩ := exists_of_mem_plateRows hrow hfst
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hpa
  obtain ⟨d, rfl, hd⟩ := (h.isLeafRecord_spec hedge (hrs r (List.mem_filter.1 hr).1)).2 o ho
  refine ⟨(C.cut P).glue d, (h.glueCode_cutCode d).symm, ?_⟩
  rw [(C.cut P).glue_glue]
  exact hd.symm

/-- The darts of the receiving regions. -/
theorem corner_spec {rs : List CompressedPattern.PurgeRecord}
    (hrs : ∀ r ∈ rs, m.isLeafRecord rs r = true)
    (hkind : ∀ a ∈ (m.topRows rs).filterMap Prod.fst, m.cutMaps.kind a = 0)
    {a : CutCode} (ha : a ∈ m.cutMaps.corners (m.topRows rs)) :
    ∃ x, P.cutCode x = a ∧ (C.cut P).kind x = .glued ∧
      (m.inCore (P.cutCode x) = true ∨ m.inCore (P.cutCode ((C.cut P).glue x)) = true) := by
  rw [CodeMaps.corners_eq, List.mem_flatMap] at ha
  obtain ⟨b, hb, ha⟩ := ha
  obtain ⟨c, rfl, hc⟩ := h.receiver_spec hedge hrs hb
  have hk : (C.cut P).kind c = .glued := (h.kindCode_cutCode_eq_zero_iff c).1 (hkind _ hb)
  rw [h.isMapsOf_cutMaps.quad, List.mem_map] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  -- the property goes on along the rim
  have hstep : ∀ y, (C.cut P).kind y = .glued →
      (m.inCore (P.cutCode y) = true ∨ m.inCore (P.cutCode ((C.cut P).glue y)) = true) →
      (C.cut P).kind ((C.cut P).next y) = .glued ∧
      (m.inCore (P.cutCode ((C.cut P).next y)) = true ∨
        m.inCore (P.cutCode ((C.cut P).glue ((C.cut P).next y))) = true) := fun y hy hy' =>
    ⟨((C.cut P).kind_next y).trans hy, hy'.imp (h.inCore_cell_iff hedge y).2.2.2
      (h.inCore_glue_next_iff hedge hy).2⟩
  obtain ⟨k₁, h₁⟩ := hstep c hk hc
  obtain ⟨k₂, h₂⟩ := hstep _ k₁ h₁
  obtain ⟨k₃, h₃⟩ := hstep _ k₂ h₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  exacts [⟨_, rfl, hk, hc⟩, ⟨_, rfl, k₁, h₁⟩, ⟨_, rfl, k₂, h₂⟩, ⟨_, rfl, k₃, h₃⟩]

/-- The receiving regions hold a dart with the next one. -/
theorem mem_corners_of_next {rs : List CompressedPattern.PurgeRecord}
    (hrs : ∀ r ∈ rs, m.isLeafRecord rs r = true)
    (hquad : ∀ a ∈ (m.topRows rs).filterMap Prod.fst, m.cutMaps.isQuad a = true)
    {d : Fin (C.cut P).size}
    (hd : P.cutCode ((C.cut P).next d) ∈ m.cutMaps.corners (m.topRows rs)) :
    P.cutCode d ∈ m.cutMaps.corners (m.topRows rs) := by
  rw [CodeMaps.corners_eq, List.mem_flatMap] at hd ⊢
  obtain ⟨b, hb, hd⟩ := hd
  obtain ⟨c, rfl, -⟩ := h.receiver_spec hedge hrs hb
  have hrim := (h.isQuad_cutCode_iff c).1 (hquad _ hb)
  refine ⟨_, hb, ?_⟩
  rw [h.isMapsOf_cutMaps.quad, List.mem_map_of_injective P.cutCode_injective] at hd ⊢
  have hinj := (C.cut P).next.injective
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  rcases hd with e | e | e | e
  · exact .inr (.inr (.inr (hinj (e.trans hrim.symm))))
  · exact .inl (hinj e)
  · exact .inr (.inl (hinj e))
  · exact .inr (.inr (.inl (hinj e)))

/-- Outside the core the darts outside all groups are closed under the gluing up to the
receiving regions, when the ports pass. -/
theorem keptDarts_glue {rs : List CompressedPattern.PurgeRecord}
    (hrs : ∀ r ∈ rs, m.isLeafRecord rs r = true)
    (hquad : ∀ a ∈ (m.topRows rs).filterMap Prod.fst, m.cutMaps.isQuad a = true)
    (hports : ∀ g ∈ m.portGaps, m.isKeptDart rs (0, g) = false ∨
      m.isKeptDart rs (m.glueCode (0, g)) = true ∨
      ((0 : Fin 3), g) ∈ m.cutMaps.corners (m.topRows rs))
    (hnext : ∀ y ∈ (C.cut P).keptDarts (P.capRecords m rs),
      (C.cut P).next y ∈ (C.cut P).keptDarts (P.capRecords m rs))
    {d : Fin (C.cut P).size} (hd : d ∈ (C.cut P).keptDarts (P.capRecords m rs))
    (hk : (C.cut P).kind d = .glued) (hc : m.inCore (P.cutCode d) = false) :
    (C.cut P).glue d ∈ (C.cut P).keptDarts (P.capRecords m rs) ∨
      P.cutCode d ∈ m.cutMaps.corners (m.topRows rs) := by
  have hnode := fun s hs => (h.isLeafRecord_spec hedge (hrs s hs)).1
  obtain ⟨x, hpar, hkx, hx⟩ := h.exists_seg_of_not_inCore hedge hk hc
  -- it is enough to look at the segment
  suffices hseg : (C.cut P).glue (cutEquiv P (.seg x)) ∈ (C.cut P).keptDarts (P.capRecords m rs) ∨
      P.cutCode (cutEquiv P (.seg x)) ∈ m.cutMaps.corners (m.topRows rs) by
    rcases hx with e | e
    · rwa [e] at hseg
    · rw [e] at hseg
      refine hseg.imp (fun hg => ?_) (h.mem_corners_of_next hedge hrs hquad)
      have hback : (C.cut P).next ((C.cut P).glue ((C.cut P).next d)) = (C.cut P).glue d :=
        (C.cut P).next_glue_next d hk
      exact hback ▸ hnext _ hg
  have hxK : cutEquiv P (.seg x) ∈ (C.cut P).keptDarts (P.capRecords m rs) := by
    rcases hx with e | e <;> rw [e]
    exacts [hd, hnext d hd]
  have hglue : (C.cut P).glue (cutEquiv P (.seg x)) = cutEquiv P (.seg (P.glueGap x)) := by
    rw [cut_glue, cutGlue, if_pos hkx]
    rfl
  by_cases hgp : P.IsParallelGap (P.glueGap x)
  · left
    simp only [keptDarts, capRecords, mem_filter, mem_univ, true_and, List.forall_mem_map]
      at hxK ⊢
    intro s hs hm
    refine hxK s hs ?_
    rw [hglue, recordNode] at hm
    rw [recordNode]
    split_ifs at hm ⊢ with hb
    · rw [(isBundleClosed_groupGaps _).mem_productDarts_iff, Equiv.symm_apply_apply] at hm ⊢
      exact (isBundleClosed_groupGaps _).step _ hm x ⟨hgp, hpar,
        .inr (.inr ⟨(C.kind_glue x.1).trans hkx, (P.glueGap_glueGap x).symm⟩)⟩
    · rw [List.mem_toFinset, mem_dartsOf] at hm
      have := hnode s hs _ hm
      rw [h.inCore_cutCode_iff hedge, Equiv.symm_apply_apply] at this
      exact absurd hgp this
  · have hgcore : m.inCore (P.cutCode ((C.cut P).glue (cutEquiv P (.seg x)))) = true := by
      rw [hglue, h.inCore_cutCode_iff hedge, Equiv.symm_apply_apply]
      exact hgp
    have hcode : P.cutCode (cutEquiv P (.seg x)) = (0, gapPair x) := cutCode_cutEquiv P _
    have hp := hports _ ((h.mem_portGaps_iff hedge x).2 ⟨hpar, hkx, hgp⟩)
    rw [← hcode, h.glueCode_cutCode] at hp
    rcases hp with hp | hp | hp
    · rw [(h.isKeptDart_cutCode_iff hedge hnode
        (.inr ⟨(cut_kind P (.seg x)).trans hkx, by rwa [h.glueCode_cutCode]⟩)).2 hxK] at hp
      cases hp
    · exact .inl ((h.isKeptDart_cutCode_iff hedge hnode (.inl hgcore)).1 hp)
    · exact .inr hp

/-- **The plates after all collapses**: data whose groups and top plates pass their tests give
plate data for the darts outside all groups, with the plates of the groups inside no other. -/
theorem exists_topPlates {rs : List CompressedPattern.PurgeRecord}
    (hrs : m.isCollapseList rs = true) (htop : m.isTopPlating rs = true) :
    ∃ D : (C.cut P).PlateData,
      D.IsPlateOf ((C.cut P).keptDarts (P.capRecords m rs))
        ((C.cut P).receivedPlates (P.capRecords m (m.outerRecords rs))) ∧
      m.topRows rs =
        List.ofFn (fun i => ((D.side i).map P.cutCode, (D.succ i : ℕ), D.line i)) ∧
      ∀ d, m.inCore (P.cutCode d) = true →
        (m.isKeptDart rs (P.cutCode d) = true ↔ d ∈ D.kept) := by
  classical
  have hM := h.isMapsOf_cutMaps
  simp only [CompressedPattern.isCollapseList, Bool.and_eq_true, List.all_eq_true] at hrs
  have hleaf := hrs.1.2
  have hnode := fun s hs => (h.isLeafRecord_spec hedge (hleaf s hs)).1
  set K := (C.cut P).keptDarts (P.capRecords m rs)
  have hkept : ∀ d, m.inCore (P.cutCode d) = true ∨
      ((C.cut P).kind d = .glued ∧ m.inCore (P.cutCode ((C.cut P).glue d)) = true) →
      (m.isKeptDart rs (P.cutCode d) = true ↔ d ∈ K) := fun d hd =>
    h.isKeptDart_cutCode_iff hedge hnode (by rwa [h.glueCode_cutCode])
  have hrows : m.topRows rs = plateRows 0
      (((C.cut P).receivedPlates (P.capRecords m (m.outerRecords rs))).map
        fun p => (p.1.map P.cutCode, p.2)) := by
    simp only [CompressedPattern.topRows, CompressedPattern.innerRows, receivedPlates,
      capRecords, List.map_map]
    refine congrArg _ (List.map_congr_left fun r hr => ?_)
    have hout := map_cutCode_dartsOf P fun o ho =>
      ⟨_, ((h.isLeafRecord_spec hedge
        (hleaf r (List.mem_filter.1 hr).1)).2 o ho).choose_spec.1⟩
    simp only [Function.comp_apply, List.map_map]
    refine Prod.ext ?_ rfl
    conv_lhs => rw [← hout, List.map_map]
    exact List.map_congr_left fun d _ => h.glueCode_cutCode d
  simp only [CompressedPattern.isTopPlating, CodeMaps.isPlating, CodeMaps.isClosedOn,
    Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.mem_filter, or_assoc] at htop
  obtain ⟨⟨⟨⟨hnd, hrim⟩, hcor⟩, hclosed⟩, hports⟩ := htop
  have hquad := fun a ha => (hrim a ha).1.1
  -- the kept darts are whole cells
  have hcells : ∀ d ∈ K, (C.cut P).rot d ∈ K ∧ (C.cut P).flip d ∈ K := by
    intro d hd
    by_cases hc : m.inCore (P.cutCode d) = true
    · obtain ⟨⟨h₁, h₂⟩, -⟩ := hclosed (P.cutCode d)
        ⟨by simpa [CompressedPattern.inCore] using hc, (hkept d (.inl hc)).2 hd⟩
      rw [hM.rot] at h₁
      rw [hM.flip] at h₂
      obtain ⟨c₁, c₂, -⟩ := h.inCore_cell_iff hedge d
      exact ⟨(hkept _ (.inl (c₁.2 hc))).1 h₁, (hkept _ (.inl (c₂.2 hc))).1 h₂⟩
    · obtain ⟨c₁, c₂⟩ := h.keptDarts_cell_iff hedge hnode (Bool.eq_false_iff.2 hc)
      exact ⟨c₁.2 hd, c₂.2 hd⟩
  obtain ⟨inKept, hin⟩ : ∃ inKept : CutCode → Bool,
      ∀ d, inKept (P.cutCode d) = decide (d ∈ K.toList) :=
    ⟨fun a => decide (∃ d ∈ K, P.cutCode d = a), fun d => by
      simp [P.cutCode_injective.eq_iff]⟩
  have hinK : ∀ d, inKept (P.cutCode d) = true ↔ d ∈ K := fun d => by simp [hin]
  have hagree : ∀ d, m.inCore (P.cutCode d) = true ∨
      ((C.cut P).kind d = .glued ∧ m.inCore (P.cutCode ((C.cut P).glue d)) = true) →
      inKept (P.cutCode d) = m.isKeptDart rs (P.cutCode d) := fun d hd =>
    Bool.eq_iff_iff.2 ((hinK d).trans (hkept d hd).symm)
  have hplating : m.cutMaps.isPlating (m.topRows rs) inKept = true := by
    simp only [CodeMaps.isPlating, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Bool.not_eq_true']
    refine ⟨⟨hnd, fun a ha => ?_⟩, fun a ha => ?_⟩
    · obtain ⟨c, rfl, hc⟩ := h.receiver_spec hedge hleaf ha
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hrim _ ha
      refine ⟨⟨h₁, h₂⟩, ?_⟩
      have hkc : (C.cut P).kind c = .glued := (h.kindCode_cutCode_eq_zero_iff c).1 h₂
      exact (hagree c (hc.imp_right fun hg => ⟨hkc, hg⟩)).trans h₃
    · obtain ⟨x, rfl, hk, hx⟩ := h.corner_spec hedge hleaf (fun a ha => (hrim a ha).1.2) ha
      obtain ⟨h₁, h₂⟩ := hcor _ ha
      refine ⟨h₁, ?_⟩
      rw [hM.glue] at h₂ ⊢
      rwa [hagree ((C.cut P).glue x) ?_]
      rw [(C.cut P).glue_glue, (C.cut P).kind_glue]
      rcases hx with hx | hx
      exacts [.inr ⟨hk, hx⟩, .inl hx]
  have hclosedOn : m.cutMaps.isClosedOn (K.toList.map P.cutCode) inKept
      (m.cutMaps.corners (m.topRows rs)) = true := by
    simp only [CodeMaps.isClosedOn, List.all_eq_true, List.forall_mem_map, Finset.mem_toList,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hM.rot, hM.flip, hM.glue, hinK]
    intro d hd
    refine ⟨hcells d hd, ?_⟩
    by_cases hk : (C.cut P).kind d = .glued
    · by_cases hc : m.inCore (P.cutCode d) = true
      · refine (hclosed (P.cutCode d) ⟨by simpa [CompressedPattern.inCore] using hc,
          (hkept d (.inl hc)).2 hd⟩).2.imp_left fun hg => ?_
        rw [hM.glue] at hg
        exact (hkept _ (.inr ⟨((C.cut P).kind_glue d).trans hk,
          by rwa [(C.cut P).glue_glue]⟩)).1 hg
      · exact h.keptDarts_glue hedge hleaf hquad hports
          (fun y hy => (hcells _ (hcells y hy).2).1) hd hk (Bool.eq_false_iff.2 hc)
    · exact .inl (by rwa [(C.cut P).glue_eq_self hk])
  obtain ⟨D, hD, hDrows⟩ := hM.exists_plateData hin hrows hplating hclosedOn
  refine ⟨D, ⟨hD.kept_eq.trans (Finset.toList_toFinset K), hD.rows_eq⟩, hDrows, fun d hd => ?_⟩
  rw [hD.kept_eq, Finset.toList_toFinset]
  exact hkept d (.inl hd)

end Pattern.IsCompressedBy

end PatternedComplex

end NormalSurfaces.Knottedness
