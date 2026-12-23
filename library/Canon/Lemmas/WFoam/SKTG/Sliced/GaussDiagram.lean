/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Sliced.Planar

/-!
# The Gauss diagrams of a sliced diagram

Every sliced diagram of a framed trivalent graph with one or two ends has a Gauss diagram.  This is
the diagram of a graph in the plane, and its vertices are those of the sliced diagram.

## Main results

* `WFoamB.SKTG.Sliced.exists_draws_of_nodes`, `WFoamB.SKTG.Sliced.Draws.isDiagram`,
  `WFoamB.SKTG.Sliced.Draws.nodes_perm`.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {bot top : ℕ → List (TangleEnd I)} {n : ℕ} {vs : List Bool} {c : List I}
  {s t : List (TangleEnd I)} {σ : ℕ → Bool} {W : List (SimpleTangle I ℕ × ℕ)}
  {T : SlicedTangle bot top s t} {D d : Diagram Bool}

/-- The Gauss diagram of a sliced diagram has its vertices and ends. -/
theorem Marked.hasSkeleton (h : Marked n vs c s σ W D) (hW : Fits (start s) W)
    (hv : (nodes W).Perm (List.range vs.length)) (hn : s.length + (row (start s) W).length = n)
    (cs : List ℕ) : (without cs D).HasSkeleton := by
  show (without cs D).strandEnds.Perm (without cs D).skeletonEnds
  rw [without, strandEnds_reword]
  refine (h.strandEnds_perm hW).trans ?_
  rw [hn, skeletonEnds]
  show List.Perm _ (List.map _ (List.range D.ends) ++
    List.flatMap _ (List.range D.vertices.length) ++ List.map _ (List.range D.caps))
  rw [h.vertices, h.caps, h.ends]
  simpa using (hv.flatMap_right _).append_left _

/-- Every crossing has a sign. -/
theorem exists_signs (h : (W.map Prod.snd).Nodup) : ∃ σ : ℕ → Bool, ∀ a ∈ signs W, σ a.1 = a.2 := by
  refine ⟨fun i => ((signs W).find? fun a => a.1 = i).elim true Prod.snd, fun a ha => ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome (p := fun b : ℕ × Bool => decide (b.1 = a.1)).2 ⟨a, ha, decide_eq_true rfl⟩)
  have h1 := List.inj_on_of_nodup_map (nodup_crossings h) (List.mem_of_find?_eq_some hb) ha
    (of_decide_eq_true (List.find?_some (p := fun b : ℕ × Bool => decide (b.1 = a.1)) hb))
  simp only [hb, Option.elim_some, h1]

/-- The nodes of a word. -/
theorem nodes_eq (W : List (SimpleTangle I ℕ × ℕ)) :
    nodes W = (W.map Prod.fst).filterMap fun l => l.2.1.getLeft? := by
  rw [nodes, List.filterMap_map]
  rfl

/-- The vertices of a sliced diagram are those of its Gauss diagram. -/
theorem Draws.nodes_perm (h : Draws vs c T d) (hbot : ∀ v, (bot v).length = 3)
    (htop : ∀ v, top v = []) :
    (T.1.filterMap fun l => l.2.1.getLeft?).Perm (List.range vs.length) := by
  obtain ⟨W, σ, D, f, hW, hD, hf⟩ := h
  rw [← hW, ← nodes_eq]
  refine hD.nodes_perm (fits_of_isPath hbot htop (hW ▸ T.2) (map_snd_start s)).1 ?_
  have h1 : d.HasSkeleton := hf.valid.1
  rwa [← hf.relabel_eq, HasSkeleton, Diagram.relabel, without, strandEnds_reword,
    strandEnds_reword] at h1

/-- The Gauss diagram of a sliced diagram is that of a diagram in the plane. -/
theorem Draws.isDiagram (h : Draws vs c T d) (hbot : ∀ v, (bot v).length = 3)
    (htop : ∀ v, top v = []) (ht : s.length + t.length = 1 ∨ s.length + t.length = 2) :
    IsDiagram d := by
  have hv := h.nodes_perm hbot htop
  obtain ⟨W, σ, D, f, hW, hD, hf⟩ := h
  obtain ⟨hF, hr⟩ := fits_of_isPath hbot htop (hW ▸ T.2) (map_snd_start s)
  exact hD.isDiagram hF (by rwa [nodes_eq, hW]) (by rw [length_eq_of_map hr]) ht hf

/-- **Every sliced diagram has a Gauss diagram.** -/
theorem exists_draws_of_nodes (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = [])
    (hv : (T.1.filterMap fun l => l.2.1.getLeft?).Perm (List.range vs.length)) :
    ∃ c d, Draws vs c T d := by
  have hW : T.1.zipIdx.map Prod.fst = T.1 := List.zipIdx_map_fst ..
  have hn : (T.1.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  obtain ⟨σ, hσ⟩ := exists_signs hn
  obtain ⟨hF, hr⟩ := fits_of_isPath hbot htop (hW ▸ T.2) (map_snd_start s)
  have hv' : (nodes T.1.zipIdx).Perm (List.range vs.length) := by rwa [nodes_eq, hW]
  obtain ⟨c, D, hD, -⟩ := exists_marked hF hn hv' hσ (s.length + t.length) vs []
  obtain ⟨f, d, hf⟩ := exists_numbers (nodup_crossings hn) (marks_without_minima hD hF)
    (hD.hasSkeleton hF hv' (by rw [length_eq_of_map hr]) _) σ
  exact ⟨c, d, _, σ, D, f, hW, hD, hf⟩

end WFoamB.SKTG.Sliced
