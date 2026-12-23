/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Sliced.Colours

/-!
# The Gauss diagram of a sliced diagram is unique

When the closed components have different colours, a sliced diagram has one Gauss diagram up to
isotopy.

## Main results

* `WFoamB.SKTG.Sliced.Marked.relisted`, `WFoamB.SKTG.Sliced.Marked.leads`.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {bot top : ℕ → List (TangleEnd I)} {n : ℕ} {vs : List Bool} {c : List I}
  {s t : List (TangleEnd I)} {σ : ℕ → Bool} {W : List (SimpleTangle I ℕ × ℕ)} {D D' : Diagram Bool}

/-- A diagram whose edges have different ends has different edges. -/
theorem nodup_strands (h : D.strandEnds.Nodup) : D.strands.Nodup :=
  (List.nodup_flatMap.1 h).2.imp fun {s s'} h e => by
    subst e
    exact h (a := s.1) (by simp) (by simp)

/-- The Gauss diagram is unique up to the starting points of its closed components. -/
theorem Marked.relisted (h : Marked n vs c s σ W D) (h' : Marked n vs c s σ W D')
    (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = [])
    (hW : IsPath TangleEnd.flip bot top s (W.map Prod.fst) t) {k : ℕ}
    (hv : (nodes W).Perm (List.range k)) (hc : c.Nodup) :
    Relisted D (D'.setChords D.chords) := by
  have hF := (fits_of_isPath hbot htop hW (map_snd_start s)).1
  have hn := nodup_places hF h.nodup hv
  have h1 := (perm_places h.links).nodup_iff.2 hn
  have h2 := (perm_places h'.links).nodup_iff.2 hn
  have h3 := h.links.trans h'.links.symm
  have h4 := h.forall_mem hbot htop hW
  have h5 := h'.forall_mem hbot htop hW
  refine (ChordRel.relisted_iff _ _).2 ⟨h'.ends.trans h.ends.symm,
    h'.vertices.trans h.vertices.symm, h'.caps.trans h.caps.symm, rfl, ?_, ?_⟩
  · have h6 : ∀ {D : Diagram Bool}, (places (SKTG.links D)).Nodup → D.strands.Nodup := fun h =>
      nodup_strands (List.Nodup.of_map _ (List.nodup_append.1
        ((links_places_perm _).nodup_iff.1 h)).1)
    exact (List.perm_ext_iff_of_nodup (h6 h2) (h6 h1)).2 fun s =>
      ⟨fun hs => strands_subset_of_links h3.symm.subset h1 hs,
        fun hs => strands_subset_of_links h3.subset h2 hs⟩
  · refine List.ext_getElem ?_ fun i hi hi' => ?_
    · rw [List.length_map, List.length_map]
      exact h5.length_eq.trans h4.length_eq.symm
    · rw [List.length_map] at hi hi'
      have hi : i < D'.loops.length := hi
      obtain ⟨h6, h7⟩ := (List.forall₂_iff_get.1 h4).2 i hi' (h4.length_eq ▸ hi')
      obtain ⟨w, hw, hr⟩ := exists_loop_of_links h3.subset h2 (nodup_marks_of_places h1)
        (List.getElem_mem hi') h6
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨-, h8⟩ := (List.forall₂_iff_get.1 h5).2 j hj (h5.length_eq ▸ hj)
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h6
      have h9 := List.inj_on_of_nodup_map (nodup_coloured h.nodup) (h7 x hx)
        (h8 x (hr.mem_iff.1 hx)) rfl
      obtain rfl : i = j := (hc.getElem_inj_iff).1 (congrArg Prod.snd h9)
      rw [List.getElem_map, List.getElem_map]
      exact Cycle.coe_eq_coe.2 hr.symm

/-- Two Gauss diagrams of one sliced diagram are isotopic. -/
theorem Marked.leads (h : Marked n vs c s σ W D) (h' : Marked n vs c s σ W D')
    (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = [])
    (hW : IsPath TangleEnd.flip bot top s (W.map Prod.fst) t) {k : ℕ}
    (hv : (nodes W).Perm (List.range k)) (hc : c.Nodup) :
    Leads σ (without (minima W) D) (without (minima W) D') := fun f e hf he => by
  obtain ⟨f', e', hf', h1⟩ := leads_of_relisted
    (relisted_without (h.relisted h' hbot htop hW hv hc) (minima W)) f e hf he
  exact ⟨f', e', ⟨hf'.valid, hf'.relabel_eq, hf'.injOn, hf'.sgn_eq⟩, h1⟩

end WFoamB.SKTG.Sliced
