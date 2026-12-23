/-
The plates of a list of groups to be collapsed.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.NodeHeights
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LeafGroup
import Canon.Lemmas.NormalSurfaces.Knottedness.PlateTable

/-!
# Plates of a collapse list

A group that passes the test of a collapse is closed under the maps but at the regions of its
chain, which are four-sided and listed once. Hence the plates of listed groups, each collapsed into
darts outside all of them along its whole chain, fit the darts outside the groups: they are plate
data.

## Main results

* `IsCollapsible.glue_mem_or`, `IsCollapsible.nodup_chain`: the node and the chain of one group.
* `IsCollapseList.exists_plateData`: the plates of a collapse list.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

/-- The glued sides of plates are the listed darts. -/
theorem filterMap_fst_plateRows {α : Type*} : ∀ (start : ℕ) (plates : List (List α × ℕ)),
    (plateRows start plates).filterMap Prod.fst = plates.flatMap Prod.fst := by
  intro start plates
  induction plates generalizing start with
  | nil => rfl
  | cons p l ih =>
    simp only [plateRows, List.filterMap_append, ih, List.flatMap_cons]
    congr 1
    rw [capRows, List.filterMap_map, List.range_add, List.filterMap_append]
    have h₁ : ∀ g : List α, (List.range g.length).filterMap (fun i => g[i]?) = g := fun g => by
      induction g with
      | nil => rfl
      | cons a g ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
        exact congrArg (a :: ·) ih
    have h₂ : ((List.range p.2).map (p.1.length + ·)).filterMap (fun i => p.1[i]?) = [] := by
      simp
    exact (congrArg₂ (· ++ ·) (h₁ p.1) h₂).trans (List.append_nil _)

namespace PatternedComplex

variable {C : PatternedComplex} {V : Finset (Fin C.size)}

/-- The regions glued to a four-sided region have the glued edges. -/
theorem perm_regionQuad_glue {o : Fin C.size} (hk : C.kind o = .glued)
    (hrim : C.next (C.next (C.next (C.next o))) = o) :
    ((regionQuad o).map C.glue).Perm (regionQuad (C.glue o)) := by
  have key : ∀ d, C.kind d = .glued → C.next (C.glue (C.next d)) = C.glue d := C.next_glue_next
  have k₁ : C.kind (C.next o) = .glued := (C.kind_next o).trans hk
  have k₂ : C.kind (C.next (C.next o)) = .glued := (C.kind_next _).trans k₁
  have k₃ : C.kind (C.next (C.next (C.next o))) = .glued := (C.kind_next _).trans k₂
  have e₀ := key _ k₃
  rw [hrim] at e₀
  simp only [regionQuad, List.map_cons, List.map_nil, e₀, key _ k₂, key _ k₁]
  exact (List.reverse_perm [C.glue (C.next (C.next (C.next o))), C.glue (C.next (C.next o)),
    C.glue (C.next o)]).cons _

/-- A chain read along an injection that commutes with the maps along rims. -/
theorem nodup_regionQuad_of_map {X Y : PatternedComplex} {f : Fin X.size → Fin Y.size}
    (hinj : Function.Injective f) (hnext : ∀ u, Y.next (f u) = f (X.next u))
    {out : List (Fin X.size)} {l : List (Fin Y.size)} (hmap : out.map f = l)
    (hn : (out.flatMap regionQuad).Nodup)
    (hrim : ∀ u ∈ out, X.next (X.next (X.next (X.next u))) = u) :
    (l.flatMap regionQuad).Nodup ∧ ∀ o ∈ l, Y.next (Y.next (Y.next (Y.next o))) = o := by
  subst hmap
  refine ⟨?_, fun o ho => ?_⟩
  · have := hn.map hinj
    rw [List.map_flatMap] at this
    rw [List.flatMap_map]
    simpa only [regionQuad, List.map_cons, List.map_nil, hnext] using this
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ho
    simp only [hnext, hrim u hu]

namespace IsCollapsible

variable {r : C.CapRecord} (h : C.IsCollapsible V r)
include h

/-- The regions of the chain are in the node with their first edges. -/
theorem regionQuad_subset {o d : Fin C.size} (ho : o ∈ r.node) (hd : d ∈ regionQuad o) :
    d ∈ r.node := by
  simp only [regionQuad, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  exacts [ho, h.next_mem ho, h.next_mem (h.next_mem ho), h.next_mem (h.next_mem (h.next_mem ho))]

/-- Off the regions of the chain the node is closed under the gluing. -/
theorem glue_mem_or (hout : ∀ o ∈ r.out, o ∈ r.node) {d : Fin C.size} (hd : d ∈ r.node) :
    C.glue d ∈ r.node ∨ ∃ o ∈ r.out, d ∈ regionQuad o := by
  have hsub := fun o ho => h.regionQuad_subset (d := C.glue d) (hout o ho)
  obtain ⟨hQ, D, out, hD, -⟩ := h
  have hkept : D.kept = r.node := hD.kept_eq
  have hk : hQ.keptGlue d ∈ r.node := hkept ▸ D.glue_mem d (hkept.symm ▸ hd) fun i => by
    exact absurd i.2 (by simp [hD.sides_eq_zero])
  rw [IsUngluable.keptGlue_apply] at hk
  split_ifs at hk with hQd
  · simp only [chainDarts, Finset.mem_union, Finset.mem_image, List.mem_toFinset,
      List.mem_flatMap] at hQd
    rcases hQd with ⟨o, ho, hd'⟩ | ⟨x, ⟨o, ho, hx⟩, rfl⟩
    · exact .inr ⟨o, ho, hd'⟩
    · rw [C.glue_glue] at hsub
      exact .inl ((C.glue_glue x).symm ▸ hsub o ho hx)
  · exact .inl hk

/-- **The chain consists of four-sided regions, listed once.** -/
theorem nodup_chain : (r.out.flatMap regionQuad).Nodup ∧
    ∀ o ∈ r.out, C.next (C.next (C.next (C.next o))) = o := by
  obtain ⟨hQ, D, out, hD, hout, htest⟩ := h
  have hchain : ((C.unglue hQ).plated D).IsOuterChain out (decide (r.lakes = 0)) := by
    rcases htest with h | ⟨-, -, h, -⟩
    exacts [h.chain, h]
  obtain ⟨f, hf, -, -, hold⟩ := D.exists_isPartMap_nil hD
  have hmap : ∀ l m, List.Forall₂ (fun o u => ∃ h, u = D.dartNumber (.old ⟨o, h⟩)) l m →
      m.map f = l := by
    intro l m hl
    induction hl with
    | nil => rfl
    | cons ho _ ih =>
      obtain ⟨ho, rfl⟩ := ho
      rw [List.map_cons, hold, ih]
  exact nodup_regionQuad_of_map (X := (C.unglue hQ).plated D) (Y := C) hf.injective
    (fun u => hf.next u) (hmap _ _ hout) hchain.nodup hchain.rim

end IsCollapsible

/-- **The plates of a collapse list**: when every region of a chain is glued to a dart outside all
groups and marks are at lakes only, the plates of the groups fit the darts outside them. -/
theorem IsCollapseList.exists_plateData {rs : List C.CapRecord} (h : C.IsCollapseList V rs)
    (hkept : ∀ r ∈ rs, ∀ o ∈ r.out, C.glue o ∈ C.keptDarts rs)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake) :
    ∃ D : C.PlateData, D.IsPlateOf (C.keptDarts rs) (C.receivedPlates rs) := by
  classical
  set K := C.keptDarts rs with hK
  have hmemK : ∀ d, d ∈ K ↔ ∀ r ∈ rs, d ∉ r.node := fun d => by simp [hK, keptDarts]
  let M : CodeMaps (Fin C.size) := ⟨C.rot, C.flip, C.glue, fun d => (C.kind d).code, C.mark⟩
  have hM : M.IsMapsOf C id :=
    ⟨Function.injective_id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hkind : ∀ r ∈ rs, ∀ o ∈ r.out, C.kind o = .glued := fun r hr o ho => by
    obtain ⟨hn, hg⟩ := h.out_mem r hr o ho
    by_contra hk
    exact hg (by rwa [C.glue_eq_self hk])
  have hnext : ∀ d ∈ K, C.next d ∈ K ∧ C.rot d ∈ K ∧ C.flip d ∈ K := fun d hd => by
    have hrot : ∀ r ∈ rs, C.rot d ∉ r.node := fun r hr e =>
      (hmemK d).1 hd r hr (C.rot_rot_rot d ▸
        (h.collapsible r hr).closed.1 _ ((h.collapsible r hr).closed.1 _ e))
    have hflip : ∀ r ∈ rs, C.flip d ∉ r.node := fun r hr e =>
      (hmemK d).1 hd r hr (C.flip_flip d ▸ (h.collapsible r hr).closed.2 _ e)
    refine ⟨(hmemK _).2 fun r hr e => ?_, (hmemK _).2 hrot, (hmemK _).2 hflip⟩
    rw [next_apply] at e
    exact hflip r hr (C.rot_rot_rot (C.flip d) ▸
      (h.collapsible r hr).closed.1 _ ((h.collapsible r hr).closed.1 _ e))
  set outs := rs.flatMap CapRecord.out with houts
  have hperm : ((outs.flatMap regionQuad).map C.glue).Perm
      ((outs.map C.glue).flatMap regionQuad) := by
    rw [List.map_flatMap, List.flatMap_map]
    refine List.Perm.flatMap_left _ fun o ho => ?_
    obtain ⟨r, hr, ho⟩ := List.mem_flatMap.1 ho
    exact perm_regionQuad_glue (hkind r hr o ho) ((h.collapsible r hr).nodup_chain.2 o ho)
  have hnd : (outs.flatMap regionQuad).Nodup := by
    rw [houts, List.flatMap_assoc, List.nodup_flatMap]
    refine ⟨fun r hr => (h.collapsible r hr).nodup_chain.1,
      h.disjoint.imp_of_mem fun {r s} hr hs hd x hx hy => ?_⟩
    obtain ⟨o, ho, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨o', ho', hy⟩ := List.mem_flatMap.1 hy
    exact Finset.disjoint_left.1 hd
      ((h.collapsible r hr).regionQuad_subset (h.out_mem r hr o ho).1 hx)
      ((h.collapsible s hs).regionQuad_subset (h.out_mem s hs o' ho').1 hy)
  set rows := plateRows 0 (C.receivedPlates rs) with hrows
  have hfst : rows.filterMap Prod.fst = outs.map C.glue := by
    rw [hrows, filterMap_fst_plateRows]
    simp [receivedPlates, houts, List.flatMap_map, List.map_flatMap]
  have hcorners : M.corners rows = (outs.map C.glue).flatMap regionQuad := by
    rw [M.corners_eq, hfst]
    refine List.flatMap_congr fun d _ => ?_
    exact (hM.quad d).trans (List.map_id _)
  have hcmem : ∀ c, c ∈ M.corners rows ↔
      ∃ r ∈ rs, ∃ o ∈ r.out, ∃ x ∈ regionQuad o, C.glue x = c := fun c => by
    rw [hcorners, ← hperm.mem_iff, houts]
    simp only [List.mem_map, List.mem_flatMap]
    constructor
    · rintro ⟨x, ⟨o, ⟨r, hr, ho⟩, hx⟩, rfl⟩
      exact ⟨r, hr, o, ho, x, hx, rfl⟩
    · rintro ⟨r, hr, o, ho, x, hx, rfl⟩
      exact ⟨x, ⟨o, ⟨r, hr, ho⟩, hx⟩, rfl⟩
  have hin : ∀ r ∈ rs, ∀ o ∈ r.out, ∀ x ∈ regionQuad o, x ∈ r.node := fun r hr o ho x hx =>
    (h.collapsible r hr).regionQuad_subset (h.out_mem r hr o ho).1 hx
  have hplating : M.isPlating rows (fun d => decide (d ∈ K)) = true := by
    simp only [CodeMaps.isPlating, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, hfst, List.mem_map, hcmem]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hcorners, ← hperm.nodup_iff]
      exact hnd.map C.glue.injective
    · rintro c ⟨o, ho, rfl⟩
      obtain ⟨r, hr, ho⟩ := List.mem_flatMap.1 ho
      have hk : C.kind (C.glue o) = .glued := (C.kind_glue o).trans (hkind r hr o ho)
      refine ⟨⟨(hM.isQuad_iff (C.glue o)).2 ?_, ?_⟩, hkept r hr o ho⟩
      · have key : ∀ d, C.kind d = .glued → C.next (C.glue (C.next d)) = C.glue d :=
          C.next_glue_next
        have k₁ : C.kind (C.next o) = .glued := (C.kind_next o).trans (hkind r hr o ho)
        have k₂ : C.kind (C.next (C.next o)) = .glued := (C.kind_next _).trans k₁
        have k₃ : C.kind (C.next (C.next (C.next o))) = .glued := (C.kind_next _).trans k₂
        have e₀ := key _ k₃
        rw [(h.collapsible r hr).nodup_chain.2 o ho] at e₀
        rw [e₀, key _ k₂, key _ k₁, key _ (hkind r hr o ho)]
      · show (C.kind (C.glue o)).code = 0
        rw [hk]
        rfl
    · rintro c ⟨r, hr, o, ho, x, hx, rfl⟩
      refine ⟨?_, ?_⟩
      · show C.mark (C.glue x) = false
        have hkx : C.kind x = .glued := by
          have k₀ := hkind r hr o ho
          have k₁ := (C.kind_next o).trans k₀
          have k₂ := (C.kind_next _).trans k₁
          simp only [regionQuad, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          exacts [k₀, k₁, k₂, (C.kind_next _).trans k₂]
        by_contra hm
        have := hseam _ (Bool.not_eq_false _ |>.mp hm)
        rw [C.kind_glue, hkx] at this
        cases this
      · show C.glue (C.glue x) ∉ K
        rw [C.glue_glue]
        exact fun e => (hmemK x).1 e r hr (hin r hr o ho x hx)
  have hclosed : M.isClosedOn (K.toList.map id) (fun d => decide (d ∈ K)) (M.corners rows) =
      true := by
    simp only [CodeMaps.isClosedOn, List.map_id, List.all_eq_true, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Finset.mem_toList, hcmem]
    intro d hd
    refine ⟨⟨(hnext d hd).2.1, (hnext d hd).2.2⟩, ?_⟩
    by_cases hg : C.glue d ∈ K
    · exact .inl hg
    simp only [hmemK, not_forall, not_not] at hg
    obtain ⟨r, hr, hg⟩ := hg
    rcases (h.collapsible r hr).glue_mem_or (fun o ho => (h.out_mem r hr o ho).1) hg with e |
      ⟨o, ho, hx⟩
    · rw [C.glue_glue] at e
      exact absurd e ((hmemK d).1 hd r hr)
    · exact .inr ⟨r, hr, o, ho, _, hx, C.glue_glue d⟩
  obtain ⟨D, hD, -⟩ := hM.exists_plateData (K := K.toList) (inKept := fun d => decide (d ∈ K))
    (fun d => by simp) (plates := C.receivedPlates rs) (rows := rows) (by simp [hrows]) hplating
    hclosed
  exact ⟨D, by rwa [Finset.toList_toFinset] at hD⟩

end PatternedComplex

end NormalSurfaces.Knottedness
