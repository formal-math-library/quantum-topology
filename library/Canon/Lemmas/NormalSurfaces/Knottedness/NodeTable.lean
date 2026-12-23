/-
The table of a collapsed group and its complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutCodes
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.PlateTable

/-!
# The complex of a group outside the bundle

A group outside the parallelity bundle that passes its tests is, with its chain unglued and with
the plates of the groups collapsed into it, a plated complex.  The table written from its codes is
the table of this complex with the darts renumbered, so tests of the table are tests of the group.

## Main results

* `PatternedComplex.Pattern.exists_edgeList`: the edges of a cut are short.
* `PatternedComplex.Pattern.IsCompressedBy.exists_node`: the complex of a tested group.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

namespace PatternedComplex

variable {C : PatternedComplex}

/-- The regions of a chain of four-sided glued regions may be unglued. -/
theorem isUngluable_chainDarts {out : List (Fin C.size)}
    (h : ∀ o ∈ out, C.kind o = .glued ∧ C.next (C.next (C.next (C.next o))) = o) :
    C.IsUngluable (C.chainDarts out) := by
  set W := (out.flatMap fun o => [o, C.next o, C.next (C.next o),
    C.next (C.next (C.next o))]).toFinset with hW
  have hmem : ∀ d, d ∈ W ↔ ∃ o ∈ out, d = o ∨ d = C.next o ∨ d = C.next (C.next o) ∨
      d = C.next (C.next (C.next o)) := fun d => by simp [hW, -next_apply]
  have hk : ∀ d ∈ W, C.kind d = .glued := fun d hd => by
    obtain ⟨o, ho, hd⟩ := (hmem d).1 hd
    rcases hd with e | e | e | e <;> rw [e] <;> simp [C.kind_next, (h o ho).1]
  have hnext : ∀ d ∈ W, C.next d ∈ W := fun d hd => by
    obtain ⟨o, ho, hd⟩ := (hmem d).1 hd
    rcases hd with e | e | e | e <;> rw [e] <;> refine (hmem _).2 ⟨o, ho, ?_⟩ <;>
      simp [(h o ho).2, -next_apply]
  have hprev : ∀ d ∈ W, ∃ c ∈ W, C.next c = d := fun d hd => by
    obtain ⟨o, ho, hd⟩ := (hmem d).1 hd
    have hin : ∀ c, c = o ∨ c = C.next o ∨ c = C.next (C.next o) ∨
        c = C.next (C.next (C.next o)) → c ∈ W := fun c hc => (hmem c).2 ⟨o, ho, hc⟩
    rcases hd with e | e | e | e <;> rw [e]
    · exact ⟨_, hin _ (.inr (.inr (.inr rfl))), (h o ho).2⟩
    · exact ⟨o, hin _ (.inl rfl), rfl⟩
    · exact ⟨_, hin _ (.inr (.inl rfl)), rfl⟩
    · exact ⟨_, hin _ (.inr (.inr (.inl rfl))), rfl⟩
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_⟩ <;>
    simp only [chainDarts, Finset.mem_union, Finset.mem_image, ← hW] at hd ⊢ <;>
    rcases hd with hd | ⟨c, hc, rfl⟩
  · exact hk d hd
  · exact (C.kind_glue c).trans (hk c hc)
  · exact .inl (hnext d hd)
  · obtain ⟨b, hb, rfl⟩ := hprev c hc
    exact .inr ⟨b, hb, (C.next_glue_next b (hk b hb)).symm⟩
  · exact .inr ⟨d, hd, rfl⟩
  · exact .inl (by rwa [C.glue_glue])

/-- A complex with a dart has three at a tail. -/
theorem three_le_size (d : Fin C.size) : 3 ≤ C.size := by
  have h₁ : C.rot (C.rot d) ≠ d := fun e =>
    C.rot_ne d ((congrArg C.rot e).symm.trans (C.rot_rot_rot d))
  have hnd : [d, C.rot d, C.rot (C.rot d)].Nodup := by
    simp [h₁.symm, (C.rot_ne d).symm, (C.rot_ne (C.rot d)).symm]
  simpa using hnd.length_le_card

namespace Pattern

variable (P : C.Pattern)

/-- **An edge of a cut complex has no more darts than the complex has, but one.** -/
theorem exists_edgeList (u : Fin (C.cut P).size) :
    ∃ L : List (Fin (C.cut P).size), L.length ≤ C.size + 1 ∧ u ∈ L ∧
      (∀ x ∈ L, (C.cut P).flip x ∈ L) ∧ ∀ x ∈ L, (C.cut P).glue x ∈ L := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective u
  suffices ∃ S : Finset P.CutDart, S.card ≤ C.size + 1 ∧ u ∈ S ∧
      (∀ x ∈ S, P.cutFlip x ∈ S) ∧ ∀ x ∈ S, P.cutGlue x ∈ S by
    obtain ⟨S, hS, hu, hf, hg⟩ := this
    refine ⟨S.toList.map (cutEquiv P), by simpa using hS, by simpa using hu,
      List.forall_mem_map.2 fun x hx => ?_, List.forall_mem_map.2 fun x hx => ?_⟩
    · rw [cut_flip]
      exact List.mem_map_of_mem (Finset.mem_toList.2 (hf x (Finset.mem_toList.1 hx)))
    · rw [cut_glue]
      exact List.mem_map_of_mem (Finset.mem_toList.2 (hg x (Finset.mem_toList.1 hx)))
  classical
  rcases u with x | p | p
  · obtain ⟨ε, hεf, hεg⟩ := exists_alternating C.flip_flip C.flip_ne C.glue_glue
    let pos : Place P.count → ℕ := fun y => if ε y.1 then y.2 else P.count y.1 - y.2
    let S : Finset P.CutDart := Finset.univ.filter fun v => ∃ y, v = .seg y ∧ pos y = pos x
    have hpos : ∀ (f : Perm (Fin C.size)) (hc : ∀ d, P.count (f d) = P.count d) y,
        ε (f y.1) = !ε y.1 → pos (P.reverseGap f hc y) = pos y := fun f hc y hy => by
      have := y.2.2
      simp only [pos, reverseGap, hy, hc]
      cases ε y.1 <;> simp
      omega
    refine ⟨S, ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, x, rfl, rfl⟩, fun v hv => ?_,
      fun v hv => ?_⟩
    · refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin C.size)))
        (fun v => match v with | .seg y => y.1 | .along q => q.1 | .beside q => q.1)
        (fun v _ => Finset.mem_univ _) fun v hv w hw e => ?_).trans (by simp)
      simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
      obtain ⟨y, rfl, hy⟩ := hv
      obtain ⟨⟨z₁, z₂⟩, rfl, hz⟩ := hw
      change y.1 = z₁ at e
      subst e
      have := y.2.2
      have := z₂.2
      refine congrArg _ (Place.ext_val rfl ?_)
      rw [← hz] at hy
      simp only [pos] at hy
      split_ifs at hy <;> simp only <;> omega
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      obtain ⟨y, rfl, hy⟩ := hv
      exact ⟨_, rfl, (hpos C.flip P.count_flip y (hεf _)).trans hy⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      obtain ⟨y, rfl, hy⟩ := hv
      rw [cutGlue]
      split_ifs with hk
      · exact ⟨_, rfl, (hpos C.glue P.count_glue y (hεg _ ((C.glue_ne_iff _).2 hk))).trans hy⟩
      · exact ⟨y, rfl, hy⟩
  all_goals
    refine ⟨{.along p, .beside p, P.cutGlue (.along p), P.cutFlip (P.cutGlue (.along p))}, ?_,
      by simp, fun v hv => ?_, fun v hv => ?_⟩
    · exact Finset.card_le_four.trans (Nat.succ_le_succ (three_le_size p.1))
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    have hb : P.cutGlue (.beside p) = .beside p := rfl
    have hff : ∀ w, P.cutFlip (P.cutFlip w) = w := fun w =>
      (cutEquiv P).injective (by rw [← cut_flip, ← cut_flip, (C.cut P).flip_flip])
    have hgg : ∀ w, P.cutGlue (P.cutGlue w) = w := fun w =>
      (cutEquiv P).injective (by rw [← cut_glue, ← cut_glue, (C.cut P).glue_glue])
    have hbb : P.cutGlue (P.cutFlip (P.cutGlue (.along p))) =
        P.cutFlip (P.cutGlue (.along p)) := by
      simp only [cutGlue]
      split_ifs <;> rfl
    have hfa : P.cutFlip (.along p) = .beside p := rfl
    have hfb : P.cutFlip (.beside p) = .along p := rfl
    rcases hv with rfl | rfl | rfl | rfl <;> simp [hb, hff, hgg, hbb, hfa, hfb]

namespace IsCompressedBy

variable {P} {m : CompressedPattern} (h : P.IsCompressedBy m)
include h

/-- The maps on codes are those of the cut complex. -/
theorem isMapsOf_cutMaps : m.cutMaps.IsMapsOf (C.cut P) P.cutCode :=
  ⟨P.cutCode_injective, h.rotCode_cutCode, h.flipCode_cutCode, h.glueCode_cutCode,
    h.kindCode_cutCode, h.markCode_cutCode⟩

/-- The test of the regions of a chain and those glued to them. -/
theorem inChain_cutCode (out : List (Fin (C.cut P).size)) (d : Fin (C.cut P).size) :
    m.inChain (out.map P.cutCode) (P.cutCode d) = decide (d ∈ (C.cut P).chainDarts out) := by
  have hlist : m.chainCodes (out.map P.cutCode) =
      (out.flatMap fun o => [o, (C.cut P).next o, (C.cut P).next ((C.cut P).next o),
        (C.cut P).next ((C.cut P).next ((C.cut P).next o))]).map P.cutCode := by
    simp [CompressedPattern.chainCodes, List.flatMap_map, List.map_flatMap,
      h.isMapsOf_cutMaps.quad, -next_apply]
  rw [CompressedPattern.inChain, hlist, h.glueCode_cutCode, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_map_of_injective P.cutCode_injective,
    chainDarts, Finset.mem_union, Finset.mem_image, List.mem_toFinset]
  refine or_congr_right ⟨fun hd => ⟨_, hd, (C.cut P).glue_glue d⟩, ?_⟩
  rintro ⟨c, hc, rfl⟩
  rwa [(C.cut P).glue_glue]

/-- The rows written for the plates of listed groups are those of their received plates. -/
theorem innerRows_eq_plateRows {inner : List CompressedPattern.PurgeRecord}
    {inner' : List (C.cut P).CapRecord}
    (hinner : (inner'.map fun s => (s.out.map P.cutCode, s.lakes)) =
      inner.map fun s => (s.out, s.lakes)) :
    m.innerRows inner =
      plateRows 0 (((C.cut P).receivedPlates inner').map fun p => (p.1.map P.cutCode, p.2)) := by
  rw [CompressedPattern.innerRows]
  congr 1
  have := congrArg (List.map fun q : List CutCode × Fin 3 => (q.1.map m.glueCode, (q.2 : ℕ)))
    hinner
  simp only [List.map_map] at this
  refine this.symm.trans ?_
  simp only [receivedPlates, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply, List.map_map]
  exact Prod.ext (List.map_congr_left fun o _ => h.isMapsOf_cutMaps.glue o) rfl

omit h in
/-- The darts of a plated complex listed by the codes of a group. -/
private theorem exists_plateDartList {inner : List CompressedPattern.PurgeRecord}
    {r : CompressedPattern.PurgeRecord} {out : List (Fin (C.cut P).size)}
    {hQ : (C.cut P).IsUngluable ((C.cut P).chainDarts out)} {D : ((C.cut P).unglue hQ).PlateData}
    {N : List (Fin (C.cut P).size)} (hkeptN : ∀ d, d ∈ D.kept ↔ d ∈ N)
    (hDrows : m.innerRows inner =
      List.ofFn fun i => ((D.side i).map P.cutCode, (D.succ i : ℕ), D.line i))
    (hN : N.map P.cutCode = r.node) (hnd : r.node.Nodup) :
    ∃ L : List (Fin (((C.cut P).unglue hQ).plated D).size), L.Nodup ∧ (∀ u, u ∈ L) ∧
      L.map (fun u => D.plateCode P.cutCode (D.dartNumber.symm u)) = m.nodeCodes inner r := by
  let six : Fin D.sides → List D.PlateDart := fun i =>
    [.side (i, 0), .side (i, 1), .side (i, 2), .side (i, 3), .cover i false, .cover i true]
  let Lp : List D.PlateDart :=
    (N.attach.map fun d => .old ⟨d.1, (hkeptN _).2 d.2⟩) ++ (List.finRange D.sides).flatMap six
  have hmap : Lp.map (D.plateCode P.cutCode) = m.nodeCodes inner r := by
    rw [CompressedPattern.nodeCodes, ← hN, hDrows, List.length_ofFn, List.map_append,
      List.map_map, List.map_map, plateDartCodes, ← List.map_coe_finRange_eq_range,
      List.flatMap_map, List.map_flatMap]
    refine congrArg₂ _ ?_ (congrArg (List.flatMap · _) (funext fun i => rfl))
    exact N.attach_map_val (f := fun d => ((some (P.cutCode d), 0, 0) : PlateCode CutCode))
  have hall : ∀ u, u ∈ Lp := by
    rintro (⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, b⟩)
    · exact List.mem_append_left _ (List.mem_map.2 ⟨⟨d, (hkeptN d).1 hd⟩, List.mem_attach _ _,
        rfl⟩)
    · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩)
      fin_cases j <;> simp [six]
    · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩)
      cases b <;> simp [six]
  have hnd' : Lp.Nodup := by
    refine List.Nodup.of_map (D.plateCode P.cutCode) ?_
    rw [hmap, CompressedPattern.nodeCodes, List.nodup_append]
    refine ⟨hnd.map fun a b e => by simpa using e, ?_, fun a ha b hb e => ?_⟩
    · refine List.nodup_flatMap.2 ⟨fun i _ => (List.nodup_finRange 6).map fun a b e => by
        simpa using e, List.nodup_range.imp fun hij a ha hb => ?_⟩
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨k', -, e⟩ := List.mem_map.1 hb
      simp only [Prod.mk.injEq, true_and] at e
      exact hij e.1.symm
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 ha
      simp [plateDartCodes, ← e] at hb
  exact ⟨Lp.map D.dartNumber, hnd'.map D.dartNumber.injective,
    fun u => List.mem_map.2 ⟨_, hall (D.dartNumber.symm u), D.dartNumber.apply_symm_apply u⟩,
    by rw [List.map_map, ← hmap]; exact List.map_congr_left fun u _ => by simp⟩

/-- **The complex of a tested group outside the bundle**: with the chain unglued and the plates of
the inner groups it has, renumbered along a relabelling, the table of the group. -/
theorem exists_node {inner : List CompressedPattern.PurgeRecord}
    {r : CompressedPattern.PurgeRecord} (hn : m.isNode inner r = true)
    {inner' : List (C.cut P).CapRecord} {r' : (C.cut P).CapRecord}
    (hinner : (inner'.map fun s => (s.out.map P.cutCode, s.lakes)) =
      inner.map fun s => (s.out, s.lakes))
    (hnode : ∀ d, d ∈ r'.node ↔ P.cutCode d ∈ r.node) (hout : r'.out.map P.cutCode = r.out)
    (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) :
    ∃ (hQ : (C.cut P).IsUngluable ((C.cut P).chainDarts r'.out))
      (D : ((C.cut P).unglue hQ).PlateData) (out : List (Fin (((C.cut P).unglue hQ).plated D).size))
      (C₀ : PatternedComplex) (e : Fin (((C.cut P).unglue hQ).plated D).size ≃ Fin C₀.size),
      D.IsPlateOf r'.node ((C.cut P).receivedPlates inner') ∧
      List.Forall₂ (fun o u => ∃ ho, u = D.dartNumber (.old ⟨o, ho⟩)) r'.out out ∧
      IsRelabelling e ∧ C₀.table = m.nodeTable inner r ∧
      (∀ u, (e u : ℕ) =
        (m.nodeCodes inner r).idxOf (D.plateCode P.cutCode (D.dartNumber.symm u))) ∧
      (out.map fun u => (e u : ℕ)) = m.nodeChain inner r := by
  have hM : m.cutMaps.IsMapsOf (C.cut P) P.cutCode := h.isMapsOf_cutMaps
  simp only [CompressedPattern.isNode, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at hn
  obtain ⟨⟨⟨⟨hnd, hcore⟩, hchain⟩, hplating⟩, hclosed⟩ := hn
  have hgood : ∀ o ∈ r'.out, o ∈ r'.node ∧ (C.cut P).kind o = .glued ∧
      (C.cut P).next ((C.cut P).next ((C.cut P).next ((C.cut P).next o))) = o := fun o ho => by
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, -⟩ := hchain (P.cutCode o) (hout ▸ List.mem_map_of_mem ho)
    refine ⟨(hnode o).2 h₁, RegionKind.code_injective ?_, (hM.isQuad_iff o).1 h₃⟩
    rw [← hM.kind]
    exact h₂
  have hQ := isUngluable_chainDarts fun o ho => (hgood o ho).2
  obtain ⟨N, hN⟩ : ∃ N : List (Fin (C.cut P).size), N.map P.cutCode = r.node := by
    have hr : r.node ∈ Set.range (List.map P.cutCode) := by
      rw [Set.range_list_map]
      exact fun a ha => h.exists_cutCode_of_inCore hedge (hcore a ha)
    exact hr
  have hmemN : ∀ d, P.cutCode d ∈ r.node ↔ d ∈ N := fun d => by
    rw [← hN, List.mem_map_of_injective hM.injective]
  have hU : (m.cutMaps.unglued (m.inChain r.out) (m.table.length + 1)).IsMapsOf
      ((C.cut P).unglue hQ) P.cutCode :=
    hM.unglued hQ (fun d => by rw [← hout]; exact h.inChain_cutCode r'.out d)
      fun d => by rw [h.table_eq, length_table]; exact P.exists_edgeList d
  have hclosed' : (m.cutMaps.unglued (m.inChain r.out) (m.table.length + 1)).isClosedOn
      (N.map P.cutCode) (fun a => decide (a ∈ r.node))
      ((m.cutMaps.unglued (m.inChain r.out) (m.table.length + 1)).corners
        (m.innerRows inner)) = true := by
    rw [hN]
    exact hclosed
  have hrows := h.innerRows_eq_plateRows hinner
  obtain ⟨D, hD, hDrows⟩ := hU.exists_plateData (K := N)
    (inKept := fun a => decide (a ∈ r.node)) (fun d => decide_eq_decide.2 (hmemN d)) hrows hplating
    hclosed'
  have hkeptN : ∀ d, d ∈ D.kept ↔ d ∈ N := fun d => by
    rw [hD.kept_eq]
    exact List.mem_toFinset
  have hDnode : D.IsPlateOf r'.node ((C.cut P).receivedPlates inner') := by
    refine ⟨hD.kept_eq.trans (Finset.ext fun d => ?_), hD.rows_eq⟩
    exact List.mem_toFinset.trans ((hmemN d).symm.trans (hnode d).symm)
  have hP := hU.plated hDrows
  set pc := fun u => D.plateCode P.cutCode (D.dartNumber.symm u) with hpc
  obtain ⟨L, hLnd, hLall, hLmap⟩ := exists_plateDartList hkeptN hDrows hN hnd
  have hL : (((C.cut P).unglue hQ).plated D).IsClosedList L :=
    ⟨hLnd, fun _ _ => hLall _, fun _ _ => hLall _, fun _ _ => hLall _⟩
  let e : Fin (((C.cut P).unglue hQ).plated D).size ≃
      Fin ((((C.cut P).unglue hQ).plated D).restrict L hL).size :=
    (hLnd.getEquivOfForallMemList L hLall).symm
  have hget : ∀ u, L.get (e u) = u := fun u =>
    (hLnd.getEquivOfForallMemList L hLall).apply_symm_apply u
  have hplace : ∀ u, (e u : ℕ) = (L.map pc).idxOf (pc u) := fun u => by
    have hlt : (e u : ℕ) < (L.map pc).length := by
      rw [List.length_map]
      exact (e u).isLt
    have hidx := (hLnd.map hP.injective).idxOf_getElem _ hlt
    rw [List.getElem_map] at hidx
    exact hidx.symm.trans (congrArg (fun a => List.idxOf a (L.map pc)) (congrArg pc (hget u) :))
  refine ⟨hQ, D, r'.out.attach.map fun o =>
      D.dartNumber (.old ⟨o.1, hDnode.kept_eq ▸ (hgood o.1 o.2).1⟩),
    _, e, hDnode, ?_, ⟨fun u => hL.get_injective ?_, fun u => hL.get_injective ?_,
      fun u => hL.get_injective ?_, fun u => ?_, fun u => ?_⟩, ?_, fun u => ?_, ?_⟩
  · refine List.forall₂_map_right_iff.2 ?_
    refine List.forall₂_iff_get.2 ⟨List.length_attach.symm, fun i h₁ h₂ =>
      ⟨hDnode.kept_eq ▸ (hgood _ (List.get_mem _ _)).1, ?_⟩⟩
    refine congrArg (fun v => D.dartNumber (.old v)) (Subtype.ext ?_)
    exact (congrArg Subtype.val (List.getElem_attach h₂) :)
  · exact (get_restrict_rot hL _).trans
      ((congrArg _ (hget u)).trans (hget _).symm)
  · exact (get_restrict_flip hL _).trans
      ((congrArg _ (hget u)).trans (hget _).symm)
  · exact (get_restrict_glue hL _).trans
      ((congrArg _ (hget u)).trans (hget _).symm)
  · exact (restrict_kind hL _).trans (congrArg _ (hget u))
  · exact (restrict_mark hL _).trans (congrArg _ (hget u))
  · rw [← hP.ofCodes_eq hL, hLmap]
    rfl
  · exact (congrArg (fun l => List.idxOf (pc u) l) hLmap) ▸ hplace u
  · rw [CompressedPattern.nodeChain, ← hout, ← hLmap, List.map_map, List.map_map]
    refine ((List.map_congr_left fun o _ => ?_).trans (r'.out.attach_map_val
      (f := fun o => (L.map pc).idxOf (some (P.cutCode o), 0, 0))))
    exact (hplace _).trans (congrArg (fun a => List.idxOf a (L.map pc))
      (congrArg (D.plateCode P.cutCode) (D.dartNumber.symm_apply_apply _)))

end IsCompressedBy

end Pattern

end PatternedComplex

end NormalSurfaces.Knottedness
