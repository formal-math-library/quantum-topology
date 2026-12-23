/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Sliced.AlikeMoves
import Canon.Lemmas.WFoam.SKTG.Sliced.Unique

/-!
# Isotopic sliced diagrams have isotopic Gauss diagrams

A sliced diagram of a framed trivalent graph with one or two ends has one Gauss diagram, up to
isotopy, when its closed components have different colours, and isotopic sliced diagrams have
isotopic Gauss diagrams.

## Main results

* `WFoamB.SKTG.Sliced.Draws.isotopic_of_draws`: the Gauss diagram is unique.
* `WFoamB.SKTG.Sliced.Draws.exists_isotopic`, `WFoamB.SKTG.Sliced.Draws.isotopic_of_isotopic`: it is
  invariant.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {bot top : ℕ → List (TangleEnd I)} {vs : List Bool} {c : List I}
  {s t : List (TangleEnd I)} {T T' : SlicedTangle bot top s t} {B C M M' : List (SimpleTangle I ℕ)}
  {p q : List (TangleEnd I)} {d d' : Diagram Bool}

/-- The Gauss diagram of a sliced diagram is unique up to isotopy. -/
theorem Draws.isotopic_of_draws (h : Draws vs c T d) (h' : Draws vs c T d')
    (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = []) (hc : c.Nodup)
    (ht : s.length + t.length = 1 ∨ s.length + t.length = 2) : Isotopic d d' := by
  have hv := h.nodes_perm hbot htop
  have hW : T.1.zipIdx.map Prod.fst = T.1 := List.zipIdx_map_fst ..
  have hn : (T.1.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  obtain ⟨σ, hσ⟩ := exists_signs hn
  obtain ⟨D, f, hD, hf⟩ := h.exists hbot htop hW hn hσ
  obtain ⟨D', f', hD', hf'⟩ := h'.exists hbot htop hW hn hσ
  have hp := hW ▸ T.2
  have hv' : (nodes T.1.zipIdx).Perm (List.range vs.length) := by rwa [nodes_eq, hW]
  obtain ⟨hF, hr⟩ := fits_of_isPath hbot htop hp (map_snd_start s)
  have hr' := length_eq_of_map hr
  exact ((hD.leads hD' hbot htop hp hv' hc).isotopic hf
    (hD.isDiagram hF hv' (by rw [hr']) ht hf) hf').2

/-- Sliced diagrams that are alike have the same Gauss diagrams. -/
theorem Alike.exists_isotopic (h : Alike vs s t T.1 T'.1) (hbot : ∀ v, (bot v).length = 3)
    (htop : ∀ v, top v = []) (ht : s.length + t.length = 1 ∨ s.length + t.length = 2) :
    (∀ d, Draws vs c T d → ∃ d', Draws vs c T' d' ∧ Isotopic d d') ∧
      ∀ d', Draws vs c T' d' → ∃ d, Draws vs c T d ∧ Isotopic d' d := by
  obtain ⟨W, W', σ, hT, hT', hn, hn', hσ, hσ', hv, h⟩ := h
  refine ⟨fun d hd => (h c).exists_isotopic hbot htop hT hT' hn hσ hv ht hd, fun d' hd' => ?_⟩
  obtain ⟨d, hd, h'⟩ := (h c).exists_isotopic' hbot htop hT hT' hn' hσ' hv ht hd'
  exact ⟨d, hd, h'.symm⟩

/-- A move does not change the vertices. -/
theorem nodes_perm_of_isotopyMove (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = [])
    (h : LocalStep (IsotopyMove bot top) T.1 T'.1) :
    (T.1.filterMap fun l => l.2.1.getLeft?).Perm (T'.1.filterMap fun l => l.2.1.getLeft?) := by
  obtain ⟨B, C, M, M', p, q, h, hT, hT'⟩ := h
  have e : ∀ M : List (SimpleTangle I ℕ), (M.map (Layer.whisker p q)).filterMap
      (fun l => l.2.1.getLeft?) = M.filterMap fun l => l.2.1.getLeft? := fun M => by
    rw [List.filterMap_map]
    rfl
  rw [hT, hT']
  simp only [List.filterMap_append, e]
  refine .append_right _ (.append_left _ ?_)
  rcases h with (⟨h, -⟩ | ⟨a, o, rfl, rfl⟩) | ⟨z, v, o, rfl, rfl⟩ | ⟨v, rfl, rfl⟩
  · rcases h with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
      ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨z, v, o, rfl, rfl⟩
    · rcases g with g | g <;> rcases h with h | h
      exacts [.swap _ _ _, .refl _, .refl _, .refl _]
    iterate 6 exact .refl _
    obtain ⟨x, y, z, hx⟩ := List.length_eq_three.1 (hbot v)
    rw [htop, hx]
    exact .refl _
  · exact .refl _
  · obtain ⟨x, y, z, hx⟩ := List.length_eq_three.1 (hbot v)
    rw [htop, hx]
    exact .refl _
  · obtain ⟨x, y, z, hx⟩ := List.length_eq_three.1 (hbot v)
    simp [couponTurnedLeft, couponTurnedRight, hx, htop, SlicedTangle.cupsWord,
      SlicedTangle.capsWord, dualEnds]
    exact .refl _

/-- Every Gauss diagram of a sliced diagram is isotopic to one of each isotopic sliced diagram. -/
theorem Draws.exists_isotopic (h : Draws vs c T d) (hbot : ∀ v, (bot v).length = 3)
    (htop : ∀ v, top v = []) (ht : s.length + t.length = 1 ∨ s.length + t.length = 2)
    (hT : T.Isotopic T') : ∃ d', Draws vs c T' d' ∧ Isotopic d d' := by
  have key : ∀ {T T' : SlicedTangle bot top s t},
      (T.1.filterMap fun l => l.2.1.getLeft?).Perm (List.range vs.length) →
      LocalStep (IsotopyMove bot top) T.1 T'.1 →
      (∀ d, Draws vs c T d → ∃ d', Draws vs c T' d' ∧ Isotopic d d') ∧
        ∀ d', Draws vs c T' d' → ∃ d, Draws vs c T d ∧ Isotopic d' d := fun hv h => by
    rcases alike_of_isotopyMove hbot htop hv
      ((nodes_perm_of_isotopyMove hbot htop h).symm.trans hv) h with h | h
    · exact h.exists_isotopic hbot htop ht
    · exact (h.exists_isotopic hbot htop ht).symm
  rw [SlicedTangle.Isotopic, SlicedTangle.LocallyEquivalent,
    ← Relation.EqvGen.reflTransGen_symmGen] at hT
  induction hT with
  | refl => exact ⟨d, h, .refl _⟩
  | tail _ h' ih =>
    obtain ⟨d', hd', h1⟩ := ih
    have hv' := hd'.nodes_perm hbot htop
    obtain ⟨d'', hd'', h2⟩ := h'.elim (fun h' => (key hv' h').1 d' hd') fun h' =>
      (key ((nodes_perm_of_isotopyMove hbot htop h').trans hv') h').2 d' hd'
    exact ⟨d'', hd'', h1.trans _ _ _ h2⟩

/-- **Isotopic sliced diagrams have isotopic Gauss diagrams.** -/
theorem Draws.isotopic_of_isotopic (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = [])
    (ht : s.length + t.length = 1 ∨ s.length + t.length = 2) (hc : c.Nodup) (h : T.Isotopic T')
    (hd : Draws vs c T d) (hd' : Draws vs c T' d') : Isotopic d d' := by
  obtain ⟨e, he, h1⟩ := hd.exists_isotopic hbot htop ht h
  exact h1.trans _ _ _ (he.isotopic_of_draws hd' hbot htop hc ht)

end WFoamB.SKTG.Sliced
