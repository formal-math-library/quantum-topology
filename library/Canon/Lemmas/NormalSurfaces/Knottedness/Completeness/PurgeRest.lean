/-
Receivers and the rest of a purge.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.CollapsePlates

/-!
# Receivers and the rest of a purge

A group holds what is glued to it inside a closed set without receivers; groups inside a set added
to given ones keep all receivers outside the list; and the darts off the product part of the
plated complex form a list after cutting along its frontier.

## Main results

* `IsCollapsible.glue_mem_of_mem_set`, `IsCollapseList.glue_mem_keptDarts_append`,
  `PlateData.exists_frontierRest`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles Finset

variable {C : PatternedComplex}

/-- A group into which a dart of a closed set leads holds the whole region glued to it, when no
receiver is in the set. -/
theorem IsCollapsible.glue_mem_of_mem_set {V S : Finset (Fin C.size)}
    {r : C.CapRecord} (h : C.IsCollapsible V r)
    (hS : ∀ x, C.next x ∈ S ↔ x ∈ S) (hout : ∀ o ∈ r.out, o ∈ r.node ∧ C.glue o ∉ S)
    {d : Fin C.size} (hd : d ∈ r.node) (hg : C.glue d ∈ S) :
    C.glue d ∈ r.node := by
  refine (h.glue_mem_or (fun o ho => (hout o ho).1) hd).resolve_right ?_
  rintro ⟨o, ho, hdo⟩
  have hk : C.kind o = .glued := by
    by_contra hk
    refine (hout o ho).2 ?_
    rw [C.glue_eq_self hk]
    have hkd : C.kind d ≠ .glued := by
      simp only [regionQuad, List.mem_cons, List.not_mem_nil, or_false] at hdo
      rcases hdo with rfl | rfl | rfl | rfl <;> simpa [next_apply, C.kind_next] using hk
    rw [C.glue_eq_self hkd] at hg
    simp only [regionQuad, List.mem_cons, List.not_mem_nil, or_false] at hdo
    rcases hdo with rfl | rfl | rfl | rfl <;> simpa only [hS] using hg
  refine (hout o ho).2 ?_
  have hmem : C.glue d ∈ regionQuad (C.glue o) :=
    (perm_regionQuad_glue hk (h.nodup_chain.2 o ho)).mem_iff.1 (List.mem_map_of_mem hdo)
  generalize C.glue d = e at hg hmem
  simp only [regionQuad, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> simpa only [hS] using hg

/-- The darts glued to plates are the receivers. -/
theorem PlateData.IsPlateOf.exists_of_side {D : C.PlateData} {S : Finset (Fin C.size)}
    {rs : List C.CapRecord} (hD : D.IsPlateOf S (C.receivedPlates rs)) {i : Fin D.sides}
    {e : Fin C.size} (he : D.side i = some e) : ∃ r ∈ rs, ∃ o ∈ r.out, C.glue o = e := by
  have h : e ∈ (plateRows 0 (C.receivedPlates rs)).filterMap Prod.fst :=
    List.mem_filterMap.2 ⟨_, hD.rows_eq ▸ List.mem_ofFn.2 ⟨i, rfl⟩, he⟩
  rw [filterMap_fst_plateRows, List.mem_flatMap] at h
  obtain ⟨p, hp, he⟩ := h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
  obtain ⟨o, ho, e⟩ := List.mem_map.1 he
  exact ⟨r, hr, o, ho, e⟩

/-- A group with receivers, all of them in a set, is received into it. -/
theorem CapRecord.isInto_of_forall {S : Finset (Fin C.size)} {r : C.CapRecord} (h : r.out ≠ [])
    (hS : ∀ o ∈ r.out, C.glue o ∈ S) : r.isInto S := by
  simp only [CapRecord.isInto, CapRecord.receiver, List.head?_eq_some_head h, Option.map_some,
    Option.elim_some, decide_eq_true_eq]
  exact hS _ (List.head_mem h)

/-- The rest of a purge: the frontier of the product part with plates and the list of the other
darts. -/
theorem PlateData.exists_frontierRest {V : Finset (Fin C.size)} (hV : C.IsProductSet V)
    (D : C.PlateData) :
    ∃ (W : Finset (Fin (C.plated D).size)) (hW : (C.plated D).IsUngluable W)
      (L : List (Fin ((C.plated D).unglue hW).size)) (_ : ((C.plated D).unglue hW).IsClosedList L),
      (∀ d, d ∈ W ↔ (C.plated D).kind d = .glued ∧
        ¬ (d ∈ (C.plated D).productDarts
              ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) ↔
            (C.plated D).glue d ∈ (C.plated D).productDarts
              ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding))) ∧
      (∀ d, d ∈ L ↔ d ∉ (C.plated D).productDarts
        ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding)) := by
  classical
  obtain ⟨W, hW, hWmem, hclosed⟩ := D.exists_frontier (P := C.productDarts V) hV
  let L : List (Fin (C.plated D).size) :=
    (Finset.univ.filter fun d => d ∉ (C.plated D).productDarts
      ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding)).toList
  have hLmem : ∀ d, d ∈ L ↔ d ∉ (C.plated D).productDarts
      ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) := fun d => by simp [L]
  exact ⟨W, hW, L, hclosed L (Finset.nodup_toList _) hLmem, hWmem, hLmem⟩

/-- Groups inside a set, each closed under turning, disjoint from given groups and receiving none
of them, with their receivers outside the set, keep all receivers outside the enlarged list. -/
theorem IsCollapseList.glue_mem_keptDarts_append {V U : Finset (Fin C.size)}
    {es ls : List C.CapRecord} (hes : C.IsCollapseList V es)
    (heskept : ∀ r ∈ es, ∀ o ∈ r.out, C.glue o ∈ C.keptDarts es)
    (hls : ∀ r ∈ ls, (∀ u, C.next u ∈ r.node ↔ u ∈ r.node) ∧ r.node ⊆ U ∧
      (∀ o ∈ r.out, o ∈ r.node ∧ C.glue o ∉ U) ∧ (∀ s ∈ es, Disjoint s.node r.node) ∧
      ∀ s ∈ es, ∀ o ∈ s.out, C.glue o ∉ r.node) :
    ∀ r ∈ es ++ ls, ∀ o ∈ r.out, o ∈ r.node ∧ C.glue o ∉ r.node ∧
      C.glue o ∈ C.keptDarts (es ++ ls) := by
  intro r hr o ho
  simp only [keptDarts, mem_filter, mem_univ, true_and]
  rcases List.mem_append.1 hr with h | hl
  · refine ⟨(hes.out_mem r h o ho).1, (hes.out_mem r h o ho).2, fun s hs e => ?_⟩
    rcases List.mem_append.1 hs with hse | hsl
    · have := heskept r h o ho
      simp only [keptDarts, mem_filter, mem_univ, true_and] at this
      exact this s hse e
    · exact (hls s hsl).2.2.2.2 r h o ho e
  · obtain ⟨hnext, hsub, hro, hdisj, hnorec⟩ := hls r hl
    obtain ⟨hon, hgU⟩ := hro o ho
    refine ⟨hon, fun e => hgU (hsub e), fun s hs e => ?_⟩
    rcases List.mem_append.1 hs with hse | hsl
    · have hg := (hes.collapsible s hse).glue_mem_of_mem_set (S := r.node) hnext
        (fun o' ho' => ⟨(hes.out_mem s hse o' ho').1, hnorec s hse o' ho'⟩) e
        ((C.glue_glue o).symm ▸ hon)
      rw [C.glue_glue] at hg
      exact Finset.disjoint_left.1 (hdisj s hse) hg hon
    · exact hgU ((hls s hsl).2.1 e)

end NormalSurfaces.Knottedness.PatternedComplex
