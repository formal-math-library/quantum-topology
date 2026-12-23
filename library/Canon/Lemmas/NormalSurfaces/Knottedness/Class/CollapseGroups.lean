/-
The chains of the groups in a collapse list.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.NodeHeights

/-!
# The groups of a collapse list

The groups of a collapse list are apart and closed, so each is named by its place, and all regions
of the chain of a group are glued to kept cells.

## Main results

* `PatternedComplex.IsCollapseList.eq_of_mem_node`, `PatternedComplex.IsCollapseList.glue_out_mem`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

/-- The kept darts are those of no group. -/
theorem mem_keptDarts {rs : List C.CapRecord} {d : Fin C.size} :
    d ∈ C.keptDarts rs ↔ ∀ r ∈ rs, d ∉ r.node := by
  simp [keptDarts]

/-- A group is collapsed where the first region of its chain is glued. -/
theorem CapRecord.isInto_iff {r : C.CapRecord} {S : Finset (Fin C.size)} :
    r.isInto S = true ↔ ∃ o ∈ r.out.head?, C.glue o ∈ S := by
  cases h : r.out.head? <;> simp [CapRecord.isInto, CapRecord.receiver, h]

/-- A set closed along rims is closed backwards too. -/
theorem mem_of_next_mem {S : Finset (Fin C.size)} (hS : ∀ d ∈ S, C.next d ∈ S) {d : Fin C.size}
    (hd : C.next d ∈ S) : d ∈ S := by
  have himage : S.image C.next = S :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hS)
      (by rw [Finset.card_image_of_injective S C.next.injective])
  rw [← himage, Finset.mem_image] at hd
  obtain ⟨e, he, h⟩ := hd
  exact C.next.injective h ▸ he

variable {V : Finset (Fin C.size)} {rs : List C.CapRecord}

/-- Of groups apart only one holds a dart. -/
theorem eq_of_mem_node (hdisj : rs.Pairwise fun r s => Disjoint r.node s.node)
    {k l : Fin rs.length} {d : Fin C.size} (hk : d ∈ rs[k].node) (hl : d ∈ rs[l].node) : k = l :=
  by_contra fun hkl => by
    have hp := List.pairwise_iff_getElem.1 hdisj
    rcases Nat.lt_or_gt_of_ne (fun h => hkl (Fin.ext h)) with h | h
    · exact Finset.disjoint_left.1 (hp k l k.2 l.2 h) hk hl
    · exact Finset.disjoint_left.1 (hp l k l.2 k.2 h) hl hk

namespace IsCollapseList

variable (h : C.IsCollapseList V rs)
include h

/-- A group is closed under the rotation, the flip and along rims both ways. -/
theorem node_closed {k : ℕ} (hk : k < rs.length) :
    (∀ d ∈ rs[k].node, C.rot d ∈ rs[k].node) ∧ (∀ d ∈ rs[k].node, C.flip d ∈ rs[k].node) ∧
      ∀ d, C.next d ∈ rs[k].node ↔ d ∈ rs[k].node :=
  ⟨(h.collapsible _ (List.getElem_mem hk)).closed.1,
    (h.collapsible _ (List.getElem_mem hk)).closed.2, fun _ =>
    ⟨mem_of_next_mem fun _ he => (h.collapsible _ (List.getElem_mem hk)).next_mem he,
      fun hd => (h.collapsible _ (List.getElem_mem hk)).next_mem hd⟩⟩

/-- A dart is in one group only. -/
theorem eq_of_mem_node {k m : ℕ} (hk : k < rs.length) (hm : m < rs.length) {d : Fin C.size}
    (h₁ : d ∈ rs[k].node) (h₂ : d ∈ rs[m].node) : k = m :=
  congrArg Fin.val
    (PatternedComplex.eq_of_mem_node h.disjoint (k := ⟨k, hk⟩) (l := ⟨m, hm⟩) h₁ h₂)

/-- The chain of a group has a region. -/
theorem out_ne_nil {k : ℕ} (hk : k < rs.length) : rs[k].out ≠ [] := by
  intro e
  have hr := h.receiver _ (List.getElem_mem hk)
  simp [CapRecord.isInto_iff, e] at hr

omit h in
/-- **All regions of the chain of a group are glued to kept cells.** -/
theorem glue_out_mem {D : C.PlateData}
    (hD : D.IsPlateOf (C.keptDarts rs) (C.receivedPlates rs)) {r : C.CapRecord} (hr : r ∈ rs)
    {o : Fin C.size} (ho : o ∈ r.out) : C.glue o ∈ C.keptDarts rs := by
  have hp : (r.out.map C.glue, (r.lakes : ℕ)) ∈ C.receivedPlates rs := List.mem_map_of_mem hr
  obtain ⟨i, hall, -⟩ := hD.exists_cycle hp
    (List.ne_nil_of_mem (List.mem_map_of_mem ho))
  obtain ⟨m, -, hm⟩ := hall _ (List.mem_map_of_mem ho)
  exact hD.kept_eq ▸ D.side_mem m _ hm

/-- The regions of a chain are four-sided and glued, with lakes beyond their end edges, each in its
group and glued out of it. -/
theorem chain_region (hs : C.HasSteadyBridges)
    (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hV : C.IsProductSet V) {k : ℕ} (hk : k < rs.length) {o : Fin C.size} (ho : o ∈ rs[k].out) :
    C.kind o = .glued ∧ C.next (C.next (C.next (C.next o))) = o ∧
      (C.kind (C.flip o) = .lake ∧ C.kind (C.flip (C.next (C.next o))) = .lake) ∧
      ∀ x ∈ C.quadDarts [o], x ∈ rs[k].node ∧ C.glue x ∉ rs[k].node := by
  obtain ⟨m, hm', rfl⟩ := List.mem_iff_getElem.1 ho
  obtain ⟨hg, hrim, he₀, he₂, -⟩ :=
    (h.collapsible _ (List.getElem_mem hk)).kinds_beyond hs hm hV hm'
  obtain ⟨g₁, g₂, g₃, -⟩ := glue_quad hg hrim
  obtain ⟨hmem, hout⟩ := h.out_mem _ (List.getElem_mem hk) _ ho
  have hn := (h.node_closed hk).2.2
  refine ⟨hg, hrim, ⟨he₀, he₂⟩, fun x hx => ?_⟩
  simp only [mem_quadDarts, List.mem_singleton, exists_eq_left] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨hmem, hout⟩
  · rw [g₁, hn, hn, hn, hn]
    exact ⟨hmem, hout⟩
  · rw [g₂, hn, hn, hn, hn]
    exact ⟨hmem, hout⟩
  · rw [g₃, hn, hn, hn, hn]
    exact ⟨hmem, hout⟩

end IsCollapseList

end NormalSurfaces.Knottedness.PatternedComplex
