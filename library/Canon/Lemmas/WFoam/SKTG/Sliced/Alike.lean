/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Sliced.ErasesMoves
import Canon.Lemmas.WFoam.SKTG.Sliced.GaussDiagram
import Canon.Lemmas.WFoam.SKTG.Sliced.Rename
import Canon.Lemmas.WFoam.SKTG.Sliced.Steps

/-!
# Sliced diagrams with the same Gauss diagrams

When some slices of a diagram are replaced by others with the same pieces, or without some of the
marks, and the effect on the Gauss diagram is a sequence of Reidemeister moves, the two sliced
diagrams have the same Gauss diagrams, up to isotopy.

## Main definitions

* `WFoamB.SKTG.Sliced.Linked`, `WFoamB.SKTG.Sliced.Alike`: sliced diagrams with the same Gauss
  diagrams, with and without numbers for their simple tangles.

## Main results

* `WFoamB.SKTG.Sliced.Linked.exists_isotopic`, `WFoamB.SKTG.Sliced.Linked.exists_isotopic'`.
* `WFoamB.SKTG.Sliced.alike_of_changes`, `WFoamB.SKTG.Sliced.alike_of_erases`.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {bot top : ℕ → List (TangleEnd I)} {n : ℕ} {vs : List Bool} {c : List I}
  {s t : List (TangleEnd I)} {σ : ℕ → Bool} {W W' B C M M' : List (SimpleTangle I ℕ × ℕ)}
  {D D' : Diagram Bool} {p q u : List (TangleEnd I)}

/-- The sliced diagrams `W` and `W'` have the same Gauss diagrams, up to isotopy. -/
def Linked (n : ℕ) (vs : List Bool) (c : List I) (s : List (TangleEnd I)) (σ : ℕ → Bool)
    (W W' : List (SimpleTangle I ℕ × ℕ)) : Prop :=
  (∀ D, Marked n vs c s σ W D → ∃ D', Marked n vs c s σ W' D' ∧
    Leads σ (without (minima W) D) (without (minima W') D')) ∧
  ∀ D', Marked n vs c s σ W' D' → ∃ D, Marked n vs c s σ W D ∧
    Leads σ (without (minima W) D) (without (minima W') D')

theorem mapMarks_id (D : Diagram Bool) : D.mapMarks id = D :=
  mapWords_eq_self (φ := List.map id) fun w _ => List.map_id w

/-- Slices are replaced by others with the same pieces. -/
theorem linked_of_changes {ρ : Mark → Mark} (hF : Fits (start s) (B ++ (whisk p q M ++ C)))
    (hF' : Fits (start s) (B ++ (whisk p q M' ++ C)))
    (hL : (row (start s) B).map Prod.snd = (p ++ (u ++ q)).map Prod.snd) (hM : Changes ρ u M M')
    (hρ : ∀ x, ρ (ρ x) = x)
    (h : ∀ D, Marked n vs c s σ (B ++ (whisk p q M ++ C)) D →
      Leads σ (without (minima (B ++ (whisk p q M ++ C))) D)
        (without (minima (B ++ (whisk p q M ++ C))) (D.mapMarks ρ))) :
    Linked n vs c s σ (B ++ (whisk p q M ++ C)) (B ++ (whisk p q M' ++ C)) := by
  have h0 : ∀ D, without (minima (B ++ (whisk p q M' ++ C))) D =
      without (minima (B ++ (whisk p q M ++ C))) D := without_congr fun k => List.Perm.mem_iff (by
    rw [minima_append, minima_append, minima_append, minima_append, minima_whisk, minima_whisk]
    exact (hM.minima.append_right _).append_left _)
  unfold Linked
  simp only [h0]
  refine ⟨fun D hD => ⟨_, hD.change hF hL hM, h D hD⟩, fun D' hD' => ?_⟩
  have h1 := hD'.change hF' hL (hM.symm hρ)
  refine ⟨_, h1, ?_⟩
  have h2 := h _ h1
  rwa [mapMarks_mapMarks, show ρ ∘ ρ = id from funext hρ, mapMarks_id] at h2

/-- Slices are replaced by others without some of the marks. -/
theorem linked_of_erases {xs : List Mark} (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = [])
    (hW : IsPath TangleEnd.flip bot top s (W.map Prod.fst) t) {k : ℕ}
    (hv : (nodes W).Perm (List.range k)) (hn : (W.map Prod.snd).Nodup)
    (hσ : ∀ a ∈ signs W, σ a.1 = a.2)
    (hE : Erases xs (rest s.length (start s) W) (rest s.length (start s) W'))
    (hc : ∀ a ∈ W.flatMap coloured, a.1 ∉ xs → a ∈ W'.flatMap coloured)
    (hc' : W'.flatMap coloured ⊆ W.flatMap coloured)
    (hn' : (W'.map Prod.snd).Nodup) (hs : signs W' ⊆ signs W)
    (h : ∀ D, Marked n vs c s σ W D →
      Leads σ (without (minima W) D) (without (minima W') (erase xs D))) :
    Linked n vs c s σ W W' := by
  refine ⟨fun D hD => ⟨_, hD.erase hbot htop hW hv hE hc hn' hs, h D hD⟩, fun D' hD' => ?_⟩
  obtain ⟨D, rfl, h1⟩ := hD'.exists_of_erases (fits_of_isPath hbot htop hW (map_snd_start s)).1
    hn hv hσ hE hc'
  exact ⟨D, h1, h D h1⟩

/-- Every Gauss diagram of the first sliced diagram is isotopic to one of the second. -/
theorem Linked.exists_isotopic {T T' : SlicedTangle bot top s t} {d : Diagram Bool}
    (h : Linked (s.length + t.length) vs c s σ W W') (hbot : ∀ v, (bot v).length = 3)
    (htop : ∀ v, top v = []) (hT : W.map Prod.fst = T.1) (hT' : W'.map Prod.fst = T'.1)
    (hn : (W.map Prod.snd).Nodup) (hσ : ∀ a ∈ signs W, σ a.1 = a.2)
    (hv : (nodes W).Perm (List.range vs.length))
    (ht : s.length + t.length = 1 ∨ s.length + t.length = 2) (hd : Draws vs c T d) :
    ∃ d', Draws vs c T' d' ∧ Isotopic d d' := by
  obtain ⟨D, f, hD, hf⟩ := hd.exists hbot htop hT hn hσ
  obtain ⟨D', hD', h1⟩ := h.1 D hD
  obtain ⟨hF, hr⟩ := fits_of_isPath hbot htop (hT ▸ T.2) (map_snd_start s)
  have hr' := length_eq_of_map hr
  obtain ⟨f', d', hf', -, h2⟩ := h1 f d hf (hD.isDiagram hF hv (by rw [hr']) ht hf)
  exact ⟨d', ⟨W', σ, D', f', hT', hD', hf'⟩, h2⟩

/-- Every Gauss diagram of the second sliced diagram is isotopic to one of the first. -/
theorem Linked.exists_isotopic' {T T' : SlicedTangle bot top s t} {d' : Diagram Bool}
    (h : Linked (s.length + t.length) vs c s σ W W') (hbot : ∀ v, (bot v).length = 3)
    (htop : ∀ v, top v = []) (hT : W.map Prod.fst = T.1) (hT' : W'.map Prod.fst = T'.1)
    (hn' : (W'.map Prod.snd).Nodup) (hσ' : ∀ a ∈ signs W', σ a.1 = a.2)
    (hv : (nodes W).Perm (List.range vs.length))
    (ht : s.length + t.length = 1 ∨ s.length + t.length = 2) (hd : Draws vs c T' d') :
    ∃ d, Draws vs c T d ∧ Isotopic d d' := by
  obtain ⟨D', f', hD', hf'⟩ := hd.exists hbot htop hT' hn' hσ'
  obtain ⟨D, hD, h1⟩ := h.2 D' hD'
  obtain ⟨hF, hr⟩ := fits_of_isPath hbot htop (hT ▸ T.2) (map_snd_start s)
  have hr' := length_eq_of_map hr
  obtain ⟨f, d, hf⟩ := exists_numbers (nodup_crossings hD.nodup) (marks_without_minima hD hF)
    (hD.hasSkeleton hF hv (by rw [hr']) _) σ
  exact ⟨d, ⟨W, σ, D, f, hT, hD, hf⟩,
    (h1.isotopic hf (hD.isDiagram hF hv (by rw [hr']) ht hf) hf').2⟩

/-- Some simple tangles, numbered from `0` to `3`, between others. -/
def between (p q : List (TangleEnd I)) (B C : List (SimpleTangle I ℕ))
    (M : List (SimpleTangle I ℕ × ℕ)) : List (SimpleTangle I ℕ × ℕ) :=
  B.zipIdx 4 ++ (whisk p q M ++ C.zipIdx (4 + B.length))

theorem between_fst (p q : List (TangleEnd I)) (B C : List (SimpleTangle I ℕ))
    (M : List (SimpleTangle I ℕ × ℕ)) : (between p q B C M).map Prod.fst =
      B ++ (M.map Prod.fst).map (Layer.whisker p q) ++ C := by
  rw [between, List.map_append, List.map_append, List.zipIdx_map_fst, List.zipIdx_map_fst, whisk,
    List.map_map, List.map_map, List.append_assoc]
  rfl

/-- The simple tangles have different numbers. -/
theorem nodup_between {B C : List (SimpleTangle I ℕ)} (h : (M.map Prod.snd).Nodup)
    (h' : ∀ j ∈ M.map Prod.snd, j < 4) : ((between p q B C M).map Prod.snd).Nodup := by
  rw [between, List.map_append, List.map_append, names_whisk, List.zipIdx_map_snd,
    List.zipIdx_map_snd]
  refine List.nodup_append.2 ⟨List.nodup_range', List.nodup_append.2 ⟨h, List.nodup_range',
    fun i hi j hj => ?_⟩, fun i hi j hj => ?_⟩
  · have := h' i hi
    have := List.mem_range'_1.1 hj
    omega
  · have := List.mem_range'_1.1 hi
    rcases List.mem_append.1 hj with hj | hj
    · have := h' j hj
      omega
    · have := List.mem_range'_1.1 hj
      omega

/-- Two words of simple tangles have the same Gauss diagrams, up to isotopy. -/
def Alike (vs : List Bool) (s t : List (TangleEnd I)) (w w' : List (SimpleTangle I ℕ)) : Prop :=
  ∃ (W W' : List (SimpleTangle I ℕ × ℕ)) (σ : ℕ → Bool), W.map Prod.fst = w ∧ W'.map Prod.fst = w' ∧
    (W.map Prod.snd).Nodup ∧ (W'.map Prod.snd).Nodup ∧ (∀ a ∈ signs W, σ a.1 = a.2) ∧
      (∀ a ∈ signs W', σ a.1 = a.2) ∧ (nodes W).Perm (List.range vs.length) ∧
        ∀ c, Linked (s.length + t.length) vs c s σ W W'

/-- **Slices are replaced by others with the same pieces.** -/
theorem alike_of_changes {ρ : Mark → Mark} {T T' : SlicedTangle bot top s t}
    {l : SimpleTangle I ℕ × ℕ} (hM : Changes ρ u (l :: M) M') (hu : l.1.dom TangleEnd.flip bot = u)
    (hρ : ∀ x, ρ (ρ x) = x) (hn : ((l :: M).map Prod.snd).Nodup)
    (hn' : ∀ j ∈ (l :: M).map Prod.snd, j < 4) (hbot : ∀ v, (bot v).length = 3)
    (htop : ∀ v, top v = []) {B C : List (SimpleTangle I ℕ)}
    (hT : T.1 = B ++ ((l :: M).map Prod.fst).map (Layer.whisker p q) ++ C)
    (hT' : T'.1 = B ++ (M'.map Prod.fst).map (Layer.whisker p q) ++ C)
    (hv : (T.1.filterMap fun l => l.2.1.getLeft?).Perm (List.range vs.length))
    (h : ∀ (B C : List (SimpleTangle I ℕ × ℕ)) (σ : ℕ → Bool) (c : List I) (D : Diagram Bool),
      Marked (s.length + t.length) vs c s σ (B ++ (whisk p q (l :: M) ++ C)) D →
      (row (start s) B).map Prod.snd = (p ++ (u ++ q)).map Prod.snd →
      ((B ++ (whisk p q (l :: M) ++ C)).map Prod.snd).Nodup → (places (SKTG.links D)).Nodup →
      Leads σ (without (minima (B ++ (whisk p q (l :: M) ++ C))) D)
        (without (minima (B ++ (whisk p q (l :: M) ++ C))) (D.mapMarks ρ))) :
    Alike vs s t T.1 T'.1 := by
  have h1 := nodup_between (p := p) (q := q) (B := B) (C := C) hn hn'
  obtain ⟨σ, hσ⟩ := exists_signs h1
  refine ⟨between p q B C (l :: M), between p q B C M', σ, ?_, ?_, h1, ?_, hσ, ?_, ?_, fun c => ?_⟩
  · rw [between_fst, hT]
  · rw [between_fst, hT']
  · exact nodup_between (hM.names.nodup_iff.2 hn) fun j hj => hn' j (hM.names.subset hj)
  · intro a ha
    refine hσ a (List.Perm.subset ?_ ha)
    rw [between, between, signs_append, signs_append, signs_append, signs_append, signs_whisk,
      signs_whisk]
    exact (hM.signs.append_right _).append_left _
  · rwa [nodes_eq, between_fst, ← hT]
  · have hp := T.2
    have hp' := T'.2
    rw [hT, ← between_fst] at hp
    rw [hT', ← between_fst] at hp'
    obtain ⟨u', -, hL, hu', -⟩ := exists_row hbot htop hp
    rw [hu'] at hL
    have hF := (fits_of_isPath hbot htop hp (map_snd_start s)).1
    have hL' : (row (start s) (B.zipIdx 4)).map Prod.snd =
        (p ++ (u ++ q)).map Prod.snd := hL.trans (by
      simp [← hu, Layer.dom, Layer.whisker])
    refine linked_of_changes hF (fits_of_isPath hbot htop hp' (map_snd_start s)).1 hL' hM hρ
      fun D hD => h _ _ σ c D hD hL' h1 ?_
    refine (perm_places hD.links).nodup_iff.2 (nodup_places hF h1 (k := vs.length) ?_)
    rwa [nodes_eq, ← between, between_fst, ← hT]

/-- **Slices are replaced by others without some of the marks.** -/
theorem alike_of_erases {xs : List Mark} {T T' : SlicedTangle bot top s t}
    {l : SimpleTangle I ℕ × ℕ} (hM : (M'.map Prod.snd).Sublist ((l :: M).map Prod.snd))
    (hu : l.1.dom TangleEnd.flip bot = u) (hn : ((l :: M).map Prod.snd).Nodup)
    (hn' : ∀ j ∈ (l :: M).map Prod.snd, j < 4)
    (hc : ∀ a ∈ (l :: M).flatMap coloured, a.1 ∉ xs → a ∈ M'.flatMap coloured)
    (hc' : M'.flatMap coloured ⊆ (l :: M).flatMap coloured) (hs : signs M' ⊆ signs (l :: M))
    (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = []) {B C : List (SimpleTangle I ℕ)}
    (hT : T.1 = B ++ ((l :: M).map Prod.fst).map (Layer.whisker p q) ++ C)
    (hT' : T'.1 = B ++ (M'.map Prod.fst).map (Layer.whisker p q) ++ C)
    (hv : (T.1.filterMap fun l => l.2.1.getLeft?).Perm (List.range vs.length))
    (hE : ∀ B C : List (SimpleTangle I ℕ × ℕ),
      IsPath TangleEnd.flip bot top s ((B ++ (whisk p q (l :: M) ++ C)).map Prod.fst) t →
      ((B ++ (whisk p q (l :: M) ++ C)).map Prod.snd).Nodup → Erases xs
        (rest s.length (start s) (B ++ (whisk p q (l :: M) ++ C)))
        (rest s.length (start s) (B ++ (whisk p q M' ++ C))))
    (h : ∀ (B C : List (SimpleTangle I ℕ × ℕ)) (σ : ℕ → Bool) (c : List I) (D : Diagram Bool),
      Marked (s.length + t.length) vs c s σ (B ++ (whisk p q (l :: M) ++ C)) D →
      (row (start s) B).map Prod.snd = (p ++ (u ++ q)).map Prod.snd →
      ((B ++ (whisk p q (l :: M) ++ C)).map Prod.snd).Nodup → (places (SKTG.links D)).Nodup →
      D.marks.Perm (((B ++ (whisk p q (l :: M) ++ C)).flatMap coloured).map Prod.fst) →
      (nodes (B ++ (whisk p q (l :: M) ++ C))).Perm (List.range vs.length) →
      Leads σ (without (minima (B ++ (whisk p q (l :: M) ++ C))) D)
        (without (minima (B ++ (whisk p q M' ++ C))) (erase xs D))) :
    Alike vs s t T.1 T'.1 := by
  have h1 := nodup_between (p := p) (q := q) (B := B) (C := C) hn hn'
  obtain ⟨σ, hσ⟩ := exists_signs h1
  have h2 := nodup_between (p := p) (q := q) (B := B) (C := C) (hn.sublist hM)
    fun j hj => hn' j (hM.subset hj)
  have h3 : signs (between p q B C M') ⊆ signs (between p q B C (l :: M)) := by
    rw [between, between, signs_append, signs_append, signs_append, signs_append, signs_whisk,
      signs_whisk]
    intro a ha
    simp only [List.mem_append] at ha ⊢
    exact ha.imp_right (Or.imp_left fun h => hs h)
  have hv' : (nodes (between p q B C (l :: M))).Perm (List.range vs.length) := by
    rwa [nodes_eq, between_fst, ← hT]
  have hp := T.2
  rw [hT, ← between_fst] at hp
  have hF := (fits_of_isPath hbot htop hp (map_snd_start s)).1
  refine ⟨between p q B C (l :: M), between p q B C M', σ, ?_, ?_, h1, h2, hσ,
    fun a ha => hσ a (h3 ha), hv', fun c =>
      linked_of_erases hbot htop hp hv' h1 hσ (hE _ _ hp h1) ?_ ?_ h2 h3 fun D hD => ?_⟩
  · rw [between_fst, hT]
  · rw [between_fst, hT']
  · intro a ha ha'
    rw [between, List.flatMap_append, List.flatMap_append, coloured_whisk] at ha ⊢
    simp only [List.mem_append] at ha ⊢
    exact ha.imp_right (Or.imp_left fun h => hc a h ha')
  · intro a ha
    rw [between, List.flatMap_append, List.flatMap_append, coloured_whisk] at ha ⊢
    simp only [List.mem_append] at ha ⊢
    exact ha.imp_right (Or.imp_left fun h => hc' h)
  · obtain ⟨u', -, hL, hu', -⟩ := exists_row hbot htop hp
    rw [hu'] at hL
    exact h _ _ σ c D hD (hL.trans (by simp [← hu, Layer.dom, Layer.whisker])) h1
      ((perm_places hD.links).nodup_iff.2 (nodup_places hF h1 hv'))
      (marks_perm_of_links hD.links hF) hv'

end WFoamB.SKTG.Sliced
