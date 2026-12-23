/-
Groups of the core with leaves inside them, on codes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PurgeExists
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TablePlating
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TableRecords
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CoreChildren

/-!
# Groups with inner leaves on codes

A group with its chain outside the parallelity bundle holds each component of the bundle wholly or
not at all.  When those it holds are leaves, they are listed by their chains, glued into the rest
of the group, and the rest by its darts: the rest with the inner plates passes the test of a
group, and its table is a cap when the plated complex is one.

## Main results

* `Pattern.IsCompressedBy.isNode_record`: the rest of such a group passes as a node.
* `Pattern.IsCompressedBy.exists_innerRecords`: the leaves inside as records.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

namespace PatternedComplex

variable {C : PatternedComplex}

/-- The corners of rows are the regions at their glued sides. -/
theorem _root_.NormalSurfaces.Knottedness.CodeMaps.IsMapsOf.corners_eq_map {α : Type*}
    [DecidableEq α] {M : CodeMaps α} {code : Fin C.size → α} (hM : M.IsMapsOf C code)
    {rows : List (Option α × ℕ × Bool)} {l : List (Fin C.size)}
    (h : rows.filterMap Prod.fst = l.map code) :
    M.corners rows = (l.flatMap regionQuad).map code := by
  rw [CodeMaps.corners_eq, h, List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun d _ => hM.quad d

namespace Pattern

variable {P : C.Pattern}

/-- A group closed in cells, glued to itself on the bundle, holds whole classes. -/
theorem seg_mem_iff_of_bundleSetoid {N : Finset (Fin (C.cut P).size)}
    (hrot : ∀ d ∈ N, (C.cut P).rot d ∈ N) (hflip : ∀ d ∈ N, (C.cut P).flip d ∈ N)
    (hglue : ∀ d ∈ N, d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      (C.cut P).glue d ∈ N)
    {x y : Place P.count} (h : P.bundleSetoid x y) :
    cutEquiv P (.seg x) ∈ N ↔ cutEquiv P (.seg y) ∈ N := by
  have hcell : ∀ d, ((C.cut P).next d ∈ N ↔ d ∈ N) ∧ ((C.cut P).flip d ∈ N ↔ d ∈ N) := fun d => by
    obtain ⟨-, h₂, h₃⟩ := cell_iff (p := fun z => z ∈ N) hrot hflip d
    exact ⟨h₃, h₂⟩
  have hpar : ∀ {z : Place P.count}, P.IsParallelGap z →
      cutEquiv P (.seg z) ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) :=
    fun {z} hz => by
      rw [isBundleClosed_parallelGaps.mem_productDarts_iff, Equiv.symm_apply_apply,
        mem_parallelGaps]
      exact hz
  induction h with
  | rel a b hab =>
    obtain ⟨ha, hb, e | e | ⟨hk, e⟩⟩ := hab <;> subst e
    · have := (hcell (cutEquiv P (.seg a))).2
      rw [cut_flip] at this
      exact this.symm
    · by_cases hlt : a.2.1 < P.count a.1
      · have h₁ := (hcell (cutEquiv P (.seg a))).1
        rw [cut_next, P.cutNext_seg_eq_along (q := ⟨a.1, ⟨a.2.1, hlt⟩⟩) rfl rfl] at h₁
        have h₂ := (hcell (cutEquiv P (.along ⟨a.1, ⟨a.2.1, hlt⟩⟩))).1
        rw [cut_next] at h₂
        rw [stripMate, dif_pos hlt]
        exact (h₂.trans h₁).symm
      · rw [stripMate, dif_neg hlt]
    · have e : (C.cut P).glue (cutEquiv P (.seg a)) = cutEquiv P (.seg (P.glueGap a)) := by
        rw [cut_glue, cutGlue, if_pos hk]
        rfl
      refine ⟨fun h => e ▸ hglue _ h (hpar ha), fun h => ?_⟩
      have := hglue _ h (hpar hb)
      rwa [← e, (C.cut P).glue_glue] at this
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

namespace IsCompressedBy

open Finset CompressedPattern

variable {m : CompressedPattern} (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
  {V : Finset (Fin (C.cut P).size)} {r : (C.cut P).CapRecord}
  (hr : (C.cut P).IsCollapsible V r)
  (hmem : ∀ o ∈ r.out, o ∈ r.node ∧ (C.cut P).glue o ∉ r.node)
  (hout : ∀ o ∈ r.out, o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
include h hedge

/-- The core is what lies outside the bundle. -/
theorem inCore_iff_notMem_productDarts (d : Fin (C.cut P).size) :
    m.inCore (P.cutCode d) = true ↔
      d ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
  rw [h.inCore_cutCode_iff hedge, isBundleClosed_parallelGaps.mem_productDarts_iff,
    mem_parallelGaps]

include hr hmem hout

/-- The darts of the regions of the chain are in the core part and glued outside the group. -/
theorem regionQuad_spec {o x : Fin (C.cut P).size} (ho : o ∈ r.out) (hx : x ∈ regionQuad o) :
    x ∈ r.node \ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
      (C.cut P).glue x ∉ r.node := by
  obtain ⟨hn, hg⟩ := hmem o ho
  have hk : (C.cut P).kind o = .glued := by
    by_contra hne
    exact hg (((C.cut P).glue_eq_self hne).symm ▸ hn)
  have hnext : ∀ d, (C.cut P).next d ∈ r.node ↔ d ∈ r.node := fun d =>
    (cell_iff (p := fun z => z ∈ r.node) hr.closed.1 hr.closed.2 d).2.2
  have hcore : ∀ d, m.inCore (P.cutCode ((C.cut P).next d)) = true ↔
      m.inCore (P.cutCode d) = true := fun d => (h.inCore_cell_iff hedge d).2.2
  have hoc : m.inCore (P.cutCode o) = true :=
    (h.inCore_iff_notMem_productDarts hedge o).2 (hout o ho)
  refine ⟨mem_sdiff.2 ⟨hr.regionQuad_subset hn hx,
    (h.inCore_iff_notMem_productDarts hedge x).1 ?_⟩, fun hgx => hg ?_⟩
  · simp only [regionQuad, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp only [hcore, hoc]
  · have hq : (C.cut P).glue x ∈ regionQuad ((C.cut P).glue o) :=
      (perm_regionQuad_glue hk (hr.nodup_chain.2 o ho)).mem_iff.1 (List.mem_map_of_mem hx)
    simp only [regionQuad, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with e | e | e | e <;> rw [e] at hgx <;> simpa only [hnext] using hgx

/-- A dart of the group in the bundle is glued to a dart of the group. -/
theorem glue_mem_of_mem_productDarts {d : Fin (C.cut P).size} (hd : d ∈ r.node)
    (hp : d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    (C.cut P).glue d ∈ r.node :=
  (hr.glue_mem_or (fun o ho => (hmem o ho).1) hd).resolve_right fun ⟨_, ho, hq⟩ =>
    (mem_sdiff.1 (h.regionQuad_spec hedge hr hmem hout ho hq).1).2 hp

variable {inner : List (C.cut P).CapRecord}
  (hinner : (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) inner)
  (hnodes : ∀ d, (∃ s ∈ inner, d ∈ s.node) ↔
    d ∈ r.node ∧ d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
  (hinto : ∀ s ∈ inner, ∀ o ∈ s.out,
    (C.cut P).glue o ∈ r.node \ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
  {recs : List CompressedPattern.PurgeRecord}
  (hrecs : (inner.map fun s => (s.out.map P.cutCode, s.lakes)) =
    recs.map fun s => (s.out, s.lakes))
  (hseam : ∀ d, (C.cut P).mark d = true → (C.cut P).kind d = .lake)
  (hmark : ∀ hQ : (C.cut P).IsUngluable ((C.cut P).chainDarts r.out), ∀ s ∈ inner, ∀ o ∈ s.out,
    ∀ x ∈ regionQuad ((C.cut P).glue o), ((C.cut P).unglue hQ).mark x = false)
include hinner hnodes hinto hrecs hseam hmark

omit hedge hr hmem hout hinner hnodes hinto hrecs hseam hmark in
/-- The rows written for the plates of listed leaves are those of the plate data. -/
private theorem innerRows_eq {inner : List (C.cut P).CapRecord}
    {recs : List CompressedPattern.PurgeRecord} {D : (C.cut P).PlateData} {K : Finset _}
    (hD : D.IsPlateOf K ((C.cut P).receivedPlates inner))
    (hrecs : (inner.map fun s => (s.out.map P.cutCode, s.lakes)) =
      recs.map fun s => (s.out, s.lakes)) :
    m.innerRows recs =
      List.ofFn fun i => ((D.side i).map P.cutCode, (D.succ i : ℕ), D.line i) := by
  rw [h.innerRows_eq_plateRows hrecs, plateRows_map, ← hD.rows_eq, List.map_ofFn]
  rfl

omit hinner hnodes hinto hrecs hseam hmark in
/-- No edge inside the group is at its chain. -/
private theorem notMem_chainDarts {x : Fin (C.cut P).size} (hx : x ∈ r.node)
    (hgx : (C.cut P).glue x ∈ r.node) : x ∉ (C.cut P).chainDarts r.out := by
  intro hm
  simp only [chainDarts, mem_union, mem_image, List.mem_toFinset, List.mem_flatMap] at hm
  rcases hm with ⟨o, ho, hq⟩ | ⟨y, ⟨o, ho, hq⟩, rfl⟩
  · exact (h.regionQuad_spec hedge hr hmem hout ho hq).2 hgx
  · exact (h.regionQuad_spec hedge hr hmem hout ho hq).2 hx

omit hmem hout hinner hnodes hinto hrecs hseam hmark in
/-- The rest of the group is closed in cells. -/
private theorem cell_mem_sdiff_iff (d : Fin (C.cut P).size) :
    let K := r.node \ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)
    ((C.cut P).next d ∈ K ↔ d ∈ K) ∧ ((C.cut P).rot d ∈ K ↔ d ∈ K) ∧
      ((C.cut P).flip d ∈ K ↔ d ∈ K) := by
  obtain ⟨c₁, c₂, c₃⟩ := cell_iff (p := fun z => z ∈ r.node) hr.closed.1 hr.closed.2 d
  obtain ⟨e₁, e₂, e₃⟩ := h.inCore_cell_iff hedge d
  simp only [mem_sdiff, ← h.inCore_iff_notMem_productDarts hedge]
  exact ⟨and_congr c₃ e₃, and_congr c₁ e₁, and_congr c₂ e₂⟩

omit hmem hout hinner hrecs hseam in
open scoped Classical in
/-- A corner of the plates lies in the rest, glued into the bundle, and is unmarked. -/
private theorem corner_mem_rest {D : (C.cut P).PlateData}
    (hD : D.IsPlateOf ((C.cut P).keptDarts inner) ((C.cut P).receivedPlates inner))
    (hQ : (C.cut P).IsUngluable ((C.cut P).chainDarts r.out)) {x} {c : Fin (C.cut P).size}
    (hc : D.IsCorner x c) :
    c ∈ r.node \ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
      (C.cut P).glue c ∈ r.node ∧
      (C.cut P).glue c ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
      ((C.cut P).unglue hQ).mark c = false := by
  obtain ⟨i, j⟩ := x
  obtain ⟨e, he, rfl⟩ := hc
  obtain ⟨s, hs, o, ho, rfl⟩ := hD.exists_of_side he
  have hq : (C.cut P).next^[(j : ℕ)] ((C.cut P).glue o) ∈ regionQuad ((C.cut P).glue o) := by
    fin_cases j <;> simp [regionQuad, -next_apply]
  have hn := D.glue_side_not_mem i _ j he
  rw [hD.kept_eq] at hn
  simp only [keptDarts, mem_filter, mem_univ, true_and, not_forall, not_not] at hn
  obtain ⟨t, ht, htd⟩ := hn
  obtain ⟨hgn, hgp⟩ := (hnodes _).1 ⟨t, ht, htd⟩
  have hmemK' : ∀ n, (C.cut P).next^[n] ((C.cut P).glue o) ∈
      r.node \ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := fun n => by
    induction n with
    | zero => exact hinto s hs o ho
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (h.cell_mem_sdiff_iff hedge hr _).1.2 ih
  exact ⟨hmemK' j, hgn, hgp, hmark hQ s hs o ho _ hq⟩

/-- **The rest of a group with inner leaves passes as a node**: its darts outside the bundle with
the plates of the leaves inside, in any order in which both are listed. -/
theorem isNode_record :
    m.isNode recs (((r.node \ (C.cut P).productDarts
        (P.bundleVerticals P.parallelGaps)).toList.map P.cutCode),
      r.out.map P.cutCode, r.lakes) = true := by
  classical
  set PV := (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) with hPV
  have hiff := h.inCore_iff_notMem_productDarts hedge
  have hkept : ∀ s ∈ inner, ∀ o ∈ s.out, (C.cut P).glue o ∈ (C.cut P).keptDarts inner := by
    intro s hs o ho
    simp only [keptDarts, mem_filter, mem_univ, true_and]
    exact fun t ht hd => (mem_sdiff.1 (hinto s hs o ho)).2 ((hnodes _).1 ⟨t, ht, hd⟩).2
  obtain ⟨D, hD⟩ := hinner.exists_plateData hkept hseam
  obtain ⟨hnd, hlist⟩ := D.corners_list
  have hrows := h.innerRows_eq hD hrecs
  have hfst : (m.innerRows recs).filterMap Prod.fst =
      ((List.finRange D.sides).filterMap D.side).map P.cutCode := by
    rw [hrows, List.ofFn_eq_map, List.filterMap_map, List.map_filterMap]
    rfl
  have hQ := hr.choose
  have hU : (m.cutMaps.unglued (m.inChain (r.out.map P.cutCode)) (m.table.length + 1)).IsMapsOf
      ((C.cut P).unglue hQ) P.cutCode :=
    h.isMapsOf_cutMaps.unglued hQ (fun d => h.inChain_cutCode r.out d)
      fun d => by rw [h.table_eq, length_table]; exact P.exists_edgeList d
  set K := r.node \ PV with hK
  have hmemK : ∀ d, P.cutCode d ∈ K.toList.map P.cutCode ↔ d ∈ K := fun d => by
    rw [List.mem_map_of_injective P.cutCode_injective, mem_toList]
  have hchain := fun x => h.notMem_chainDarts hedge hr hmem hout (x := x)
  have hcell := h.cell_mem_sdiff_iff hedge hr
  have hcorner := fun x c (hc : D.IsCorner x c) =>
    h.corner_mem_rest hedge hr hnodes hinto hmark hD hQ hc
  have hkind : ∀ c ∈ r.node, (C.cut P).glue c ∈ r.node →
      ((C.cut P).unglue hQ).kind c = (C.cut P).kind c ∧
        ((C.cut P).unglue hQ).glue c = (C.cut P).glue c := fun c hc hgc =>
    ⟨kind_unglue_of_not_mem hQ (hchain c hc hgc),
      (glue_unglue hQ c).trans (if_neg (hchain c hc hgc))⟩
  simp only [CompressedPattern.isNode, CodeMaps.isPlating, CodeMaps.isClosedOn, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true]
  simp only [PurgeRecord.node, PurgeRecord.out]
  refine ⟨⟨⟨⟨(nodup_toList _).map P.cutCode_injective, fun a ha => ?_⟩, fun a ha => ?_⟩,
    ⟨⟨?_, fun a ha => ?_⟩, fun a ha => ?_⟩⟩, fun a ha => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
    exact (hiff d).2 (mem_sdiff.1 (mem_toList.1 hd)).2
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
    obtain ⟨hK', -⟩ := h.regionQuad_spec hedge hr hmem hout ho List.mem_cons_self
    have hk : (C.cut P).kind o = .glued := by
      by_contra hne
      exact (hmem o ho).2 (((C.cut P).glue_eq_self hne).symm ▸ (hmem o ho).1)
    refine ⟨⟨⟨(hmemK o).2 hK', (h.kindCode_cutCode_eq_zero_iff o).2 hk⟩,
      (h.isQuad_cutCode_iff o).2 (hr.nodup_chain.2 o ho)⟩, ?_⟩
    rw [h.glueCode_cutCode, hmemK]
    exact fun e => (hmem o ho).2 (mem_sdiff.1 e).1
  · rw [hU.corners_eq_map hfst]
    exact hnd.map P.cutCode_injective
  · rw [hfst, List.mem_map] at ha
    obtain ⟨d, hd, rfl⟩ := ha
    obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hd
    obtain ⟨hdK, hgn, -, -⟩ := hcorner (i, 0) d ⟨d, hi, rfl⟩
    refine ⟨⟨(hU.isQuad_iff d).2 (D.rim i d hi), ?_⟩, (hmemK d).2 hdK⟩
    rw [hU.kind d, (hkind d (mem_sdiff.1 hdK).1 hgn).1, D.side_glued i d hi]
    rfl
  · rw [hU.corners_eq_map hfst] at ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x, hx⟩ := (hlist c).1 hc
    obtain ⟨hcK, hgn, hgp, hm⟩ := hcorner x c hx
    refine ⟨(hU.mark c).trans hm, ?_⟩
    rw [hU.glue c, (hkind c (mem_sdiff.1 hcK).1 hgn).2, hmemK]
    exact fun e => (mem_sdiff.1 e).2 hgp
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
    rw [mem_toList] at hd
    obtain ⟨hdn, hdp⟩ := mem_sdiff.1 hd
    refine ⟨⟨(congrArg (· ∈ K.toList.map P.cutCode) (hU.rot d)).mpr
        ((hmemK _).2 ((hcell d).2.1.2 hd)),
      (congrArg (· ∈ K.toList.map P.cutCode) (hU.flip d)).mpr
        ((hmemK _).2 ((hcell d).2.2.2 hd))⟩, ?_⟩
    rw [hU.glue d, hU.corners_eq_map hfst, glue_unglue]
    by_cases hW : d ∈ (C.cut P).chainDarts r.out
    · rw [if_pos hW]
      exact .inl ((hmemK d).2 hd)
    rw [if_neg hW, hmemK]
    have hgn : (C.cut P).glue d ∈ r.node :=
      (hr.glue_mem_or (fun o ho => (hmem o ho).1) hdn).resolve_right fun ⟨o, ho, hq⟩ => hW
        (mem_union_left _ (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨o, ho, hq⟩)))
    by_cases hgp : (C.cut P).glue d ∈ PV
    · refine .inr (List.mem_map_of_mem ((hlist d).2 (by_contra fun hno => ?_)))
      obtain ⟨t, ht, htd⟩ := (hnodes _).2 ⟨hgn, hgp⟩
      have hdk : d ∈ D.kept := by
        rw [hD.kept_eq]
        simp only [keptDarts, mem_filter, mem_univ, true_and]
        exact fun u hu hdu => hdp ((hnodes _).1 ⟨u, hu, hdu⟩).2
      have := D.glue_mem d hdk fun i e j he hje => hno ⟨(i, j), e, he, hje⟩
      rw [hD.kept_eq] at this
      simp only [keptDarts, mem_filter, mem_univ, true_and] at this
      exact this t ht htd
    · exact .inl (mem_sdiff.2 ⟨hgn, hgp⟩)

/-- **The table of the rest of a group with inner leaves is a cap** when its plated complex is
one. -/
theorem isCap_nodeTable
    (hcap : ∀ (hQ : (C.cut P).IsUngluable ((C.cut P).chainDarts r.out))
      (D : ((C.cut P).unglue hQ).PlateData)
      (out : List (Fin (((C.cut P).unglue hQ).plated D).size)),
      D.IsPlateOf (r.node \ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
        ((C.cut P).receivedPlates inner) →
      List.Forall₂ (fun o u => ∃ ho, u = D.dartNumber (.old ⟨o, ho⟩)) r.out out →
      (((C.cut P).unglue hQ).plated D).IsCap out r.lakes) :
    (m.nodeTable recs (((r.node \ (C.cut P).productDarts
        (P.bundleVerticals P.parallelGaps)).toList.map P.cutCode),
      r.out.map P.cutCode, r.lakes)).isCap
      (m.nodeChain recs (((r.node \ (C.cut P).productDarts
        (P.bundleVerticals P.parallelGaps)).toList.map P.cutCode),
      r.out.map P.cutCode, r.lakes)) r.lakes = true := by
  classical
  set r' : CompressedPattern.PurgeRecord := (((r.node \ (C.cut P).productDarts
    (P.bundleVerticals P.parallelGaps)).toList.map P.cutCode), r.out.map P.cutCode, r.lakes)
  obtain ⟨hQ, D, out, C₀, e, hD, hfor, he, htable, -, hchain⟩ :=
    h.exists_node (h.isNode_record hedge hr hmem hout hinner hnodes hinto hrecs hseam hmark)
      (inner' := inner) (r' := ⟨r.node \ (C.cut P).productDarts
        (P.bundleVerticals P.parallelGaps), r.out, r.lakes⟩) hrecs (fun d => by
        show d ∈ _ ↔ P.cutCode d ∈ List.map _ _
        rw [List.mem_map_of_injective P.cutCode_injective, mem_toList]) rfl hedge
  have houts : (out.map e).map Fin.val = m.nodeChain recs r' := by
    rw [List.map_map, ← hchain]
    rfl
  rw [← htable, ← houts, isCap_table]
  exact he.isCap (hcap hQ D out hD hfor)

omit hinner hnodes hinto hrecs hseam hmark

omit hr hmem hout in
open scoped Classical in
/-- A leaf of the bundle passes, written by its chain. -/
private theorem isBundledLeaf_of_isLeafGroup
    (hcap : ∀ d ∈ P.bundleVerticals P.parallelGaps, (C.cut P).kind d ≠ .cap)
    {x : Place P.count} (hx : P.IsParallelGap x) {s : (C.cut P).CapRecord}
    (hs : s.IsLeafGroup (isBundleClosed_parallelGaps.isProductSet hedge) (cutEquiv P (.seg x)))
    (hnode : s.node = (C.cut P).productDarts
      (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y))) :
    m.isBundledLeaf (([] : List CutCode), s.out.map P.cutCode, s.lakes) = true ∧
      P.recordNode m (([] : List CutCode), s.out.map P.cutCode, s.lakes) = s.node ∧ s.out ≠ [] ∧
      ∀ j ∈ m.recordGroup (([] : List CutCode), s.out.map P.cutCode, s.lakes), ∃ y,
        m.portGaps[j]? = some (gapPair y) ∧ cutEquiv P (.seg y) ∈ s.node := by
  obtain ⟨hQ, D, out, hD, hfor, hP, -, hoc, -, hfull, heul, hmarks⟩ :=
    hs.exists_product isBundleClosed_parallelGaps.hasFullEnds hcap
  obtain ⟨hl', he', hports⟩ := h.isBundledLeaf_record hedge
    (fun o ho => ⟨(hs.glue_not_mem ho).1, fun e =>
      (hs.glue_not_mem ho).2 (hs.node_subset e)⟩) hD hfor hx hnode
    (fun o ho => (hs.glue_not_mem ho).2) (fun o ho => hs.not_mem_of_mem_out ho)
    hP hoc hfull heul hmarks
  exact ⟨hl', he', fun e => hoc.ne_nil (List.length_eq_zero_iff.1
    (hfor.length_eq.symm.trans (List.length_eq_zero_iff.2 e))), hports⟩

omit h hedge hmem hout in
/-- A group holds a dart exactly when it holds the segment of its gap. -/
private theorem mem_node_iff_seg_dartGap (u : P.CutDart) :
    cutEquiv P u ∈ r.node ↔ cutEquiv P (.seg (dartGap u)) ∈ r.node := by
  refine iff_of_eq (SameCutCell.apply_eq (f := fun w => cutEquiv P w ∈ r.node)
    (fun w => propext ?_) (fun w => propext ?_) (sameCutCell_seg_dartGap u))
  · have := (cell_iff (p := fun z => z ∈ r.node) hr.closed.1 hr.closed.2 (cutEquiv P w)).2.2
    rwa [cut_next] at this
  · have := (cell_iff (p := fun z => z ∈ r.node) hr.closed.1 hr.closed.2 (cutEquiv P w)).2.1
    rwa [cut_flip] at this

omit h hedge hr hmem hout in
open scoped Classical in
/-- A leaf holds the darts at the gaps of its class. -/
private theorem mem_node_iff_bundleSetoid {x : Place P.count} (hx : P.IsParallelGap x)
    {s : (C.cut P).CapRecord} (hnode : s.node = (C.cut P).productDarts
      (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y)))
    (d : Fin (C.cut P).size) :
    d ∈ s.node ↔ P.bundleSetoid x (dartGap ((cutEquiv P).symm d)) := by
  have hclosed : P.IsBundleClosed (univ.filter fun y => P.bundleSetoid x y) :=
    isBundleClosed_of_mem_bundleClasses
      (mem_image.2 ⟨_, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩)
  rw [hnode, hclosed.mem_productDarts_iff, mem_filter]
  simp

open scoped Classical in
/-- **The leaves inside a group as records**: when each class of the bundle in the group is a
leaf, they are listed apart and passed, glued into the rest of the group. -/
theorem exists_innerRecords
    (hcap : ∀ d ∈ P.bundleVerticals P.parallelGaps, (C.cut P).kind d ≠ .cap)
    (hleaf : ∀ x, P.IsParallelGap x → cutEquiv P (.seg x) ∈ r.node →
      ∃ s : (C.cut P).CapRecord,
        s.IsLeafGroup (isBundleClosed_parallelGaps.isProductSet hedge) (cutEquiv P (.seg x)) ∧
        s.node = (C.cut P).productDarts
          (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y))) :
    ∃ (inner : List (C.cut P).CapRecord) (recs : List CompressedPattern.PurgeRecord),
      (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) inner ∧
      (∀ d, (∃ s ∈ inner, d ∈ s.node) ↔
        d ∈ r.node ∧ d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∧
      (∀ s ∈ inner, ∀ o ∈ s.out,
        (C.cut P).glue o ∈ r.node \ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∧
      (inner.map fun s => (s.out.map P.cutCode, s.lakes)) =
        recs.map (fun s => (s.out, s.lakes)) ∧
      P.capRecords m recs = inner ∧
      ∀ s' ∈ recs, s'.isBundled = true ∧ m.isBundledLeaf s' = true ∧ s'.node = [] ∧
        ∀ j ∈ m.recordGroup s', ∃ y, m.portGaps[j]? = some (gapPair y) ∧
          cutEquiv P (.seg y) ∈ P.recordNode m s' := by
  have hwhole : ∀ {x y}, P.bundleSetoid x y →
      (cutEquiv P (.seg x) ∈ r.node ↔ cutEquiv P (.seg y) ∈ r.node) := fun {x y} hxy =>
    seg_mem_iff_of_bundleSetoid hr.closed.1 hr.closed.2
      (fun d hd hp => h.glue_mem_of_mem_productDarts hedge hr hmem hout hd hp) hxy
  have hgap := mem_node_iff_seg_dartGap hr
  let T := univ.filter fun x => P.IsParallelGap x ∧ cutEquiv P (.seg x) ∈ r.node
  let cls := fun x : Place P.count => univ.filter fun y => P.bundleSetoid x y
  have hrep : ∀ c : T.image cls, ∃ x, (P.IsParallelGap x ∧ cutEquiv P (.seg x) ∈ r.node) ∧
      cls x = c.1 := fun c => by
    obtain ⟨x, hx, e⟩ := mem_image.1 c.2
    exact ⟨x, (mem_filter.1 hx).2, e⟩
  choose rep hrepT hrepC using hrep
  choose leaf hgroup hnode using fun c => hleaf (rep c) (hrepT c).1 (hrepT c).2
  have hgapmem := fun c d => mem_node_iff_bundleSetoid (hrepT c).1 (hnode c) d
  have hsub : ∀ c, ∀ d ∈ (leaf c).node, d ∈ r.node := fun c d hd => by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [hgapmem, Equiv.symm_apply_apply] at hd
    exact (hgap u).2 ((hwhole hd).1 (hrepT c).2)
  have hinto : ∀ c, ∀ o ∈ (leaf c).out,
      (C.cut P).glue o ∈ r.node \ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) :=
    fun c o ho => mem_sdiff.2 ⟨h.glue_mem_of_mem_productDarts hedge hr hmem hout
      (hsub c o ((hgroup c).glue_not_mem ho).1)
      ((hgroup c).node_subset ((hgroup c).glue_not_mem ho).1), ((hgroup c).glue_not_mem ho).2⟩
  let L : List (T.image cls) := (univ : Finset (T.image cls)).toList
  let rec' := fun c => ((([] : List CutCode), (leaf c).out.map P.cutCode, (leaf c).lakes) :
    CompressedPattern.PurgeRecord)
  have hspec : ∀ c, m.isBundledLeaf (rec' c) = true ∧ P.recordNode m (rec' c) = (leaf c).node ∧
      (leaf c).out ≠ [] ∧ ∀ j ∈ m.recordGroup (rec' c), ∃ y,
        m.portGaps[j]? = some (gapPair y) ∧ cutEquiv P (.seg y) ∈ (leaf c).node := fun c =>
    h.isBundledLeaf_of_isLeafGroup hedge hcap (hrepT c).1 (hgroup c) (hnode c)
  have hkeptInner : ∀ c, ∀ o ∈ (leaf c).out,
      (C.cut P).glue o ∈ (C.cut P).keptDarts (L.map leaf) := fun c o ho => by
    simp only [keptDarts, mem_filter, mem_univ, true_and, List.forall_mem_map]
    exact fun c' _ e => ((hgroup c).glue_not_mem ho).2 ((hgroup c').node_subset e)
  refine ⟨L.map leaf, L.map rec', ⟨?_, ?_, ?_, ?_⟩, fun d => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine ((univ : Finset (T.image cls)).nodup_toList).imp fun {a b} hab => ?_
    refine Finset.disjoint_left.2 fun d ha hb => hab (Subtype.ext ?_)
    rw [hgapmem] at ha hb
    rw [← hrepC a, ← hrepC b]
    ext y
    simp only [cls, mem_filter, mem_univ, true_and]
    exact ⟨fun e => P.bundleSetoid.trans' hb (P.bundleSetoid.trans' (P.bundleSetoid.symm' ha) e),
      fun e => P.bundleSetoid.trans' ha (P.bundleSetoid.trans' (P.bundleSetoid.symm' hb) e)⟩
  · simp only [List.forall_mem_map]
    exact fun c _ o ho => ⟨((hgroup c).glue_not_mem ho).1,
      fun e => ((hgroup c).glue_not_mem ho).2 ((hgroup c).node_subset e)⟩
  · simp only [List.forall_mem_map]
    intro c _
    obtain ⟨o, l, hol⟩ := List.exists_cons_of_ne_nil (hspec c).2.2.1
    simp only [CapRecord.isInto, CapRecord.receiver, hol, List.head?_cons, Option.map_some,
      Option.elim_some, decide_eq_true_eq]
    exact hkeptInner c o (hol ▸ List.mem_cons_self)
  · simp only [List.forall_mem_map]
    exact fun c _ => (hgroup c).isCollapsible isBundleClosed_parallelGaps.hasFullEnds hcap
  · rintro ⟨s, hs, hd⟩
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hs
    exact ⟨hsub c d hd, (hgroup c).node_subset hd⟩
  · rintro ⟨hdn, hdp⟩
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [isBundleClosed_parallelGaps.mem_productDarts_iff, Equiv.symm_apply_apply,
      mem_parallelGaps] at hdp
    let c : T.image cls := ⟨cls (dartGap u),
      mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hdp, (hgap u).1 hdn⟩)⟩
    refine ⟨leaf c, List.mem_map.2 ⟨c, mem_toList.2 (mem_univ _), rfl⟩, ?_⟩
    rw [hgapmem, Equiv.symm_apply_apply]
    have : dartGap u ∈ cls (rep c) := by
      rw [hrepC c]
      exact mem_filter.2 ⟨mem_univ _, P.bundleSetoid.refl' _⟩
    exact (mem_filter.1 this).2
  · simp only [List.forall_mem_map]
    exact fun c _ => hinto c
  · simp only [List.map_map]; rfl
  · simp only [capRecords, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_apply, rec', (hspec c).2.1]
    show CapRecord.mk (leaf c).node (P.dartsOf ((leaf c).out.map P.cutCode)) _ = leaf c
    rw [dartsOf_map_cutCode]
    rfl
  · simp only [List.forall_mem_map]
    exact fun c _ => ⟨rfl, (hspec c).1, rfl, (hspec c).2.1.symm ▸ (hspec c).2.2.2⟩

end IsCompressedBy

end Pattern

end PatternedComplex

end NormalSurfaces.Knottedness
