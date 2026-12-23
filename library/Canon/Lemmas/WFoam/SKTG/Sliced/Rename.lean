/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Sliced.Erases

/-!
# The numbers of the simple tangles of a sliced diagram

The Gauss diagram of a sliced diagram does not depend on the numbers that its simple tangles have.

## Main results

* `WFoamB.SKTG.Sliced.Marked.rename`: the Gauss diagram for other numbers.
* `WFoamB.SKTG.Sliced.Draws.exists`: the simple tangles may have any numbers.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {g : ℕ → ℕ} {W : List (SimpleTangle I ℕ × ℕ)}

/-- The simple tangles with other numbers have the pieces with other numbers. -/
theorem pieces_rename (g : ℕ → ℕ) (L : List Foot) (W : List (SimpleTangle I ℕ × ℕ)) :
    row (L.map (Prod.map (portMark (Mark.map g)) id)) (W.map (Prod.map id g)) =
        (row L W).map (Prod.map (portMark (Mark.map g)) id) ∧
      pieces (L.map (Prod.map (portMark (Mark.map g)) id)) (W.map (Prod.map id g)) =
        (pieces L W).map (Prod.map (portMark (Mark.map g)) (portMark (Mark.map g))) := by
  set φ := portMark (Mark.map g) with hφ
  have key : ∀ (j : ℕ) (e : ElementaryTangle I ℕ) (L : List Foot),
      feet (g j) e (L.map (Prod.map φ id)) = (feet j e L).map (Prod.map φ id) ∧
        ending (g j) e (L.map (Prod.map φ id)) = (ending j e L).map (Prod.map φ φ) := by
    intro j e L
    have h : ∀ o i, φ (.inl (pieceMark o j, i)) = .inl (pieceMark o (g j), i) := fun o i =>
      congrArg (fun x => Sum.inl (x, i)) (map_pieceMark g o j)
    rcases e with v | x | x | ⟨x, y, o⟩
    · rcases L with - | ⟨a, - | ⟨b, - | ⟨c, L⟩⟩⟩ <;> simp [feet, ending, map_piece]
      exact ⟨rfl, rfl, rfl⟩
    · rcases L with - | ⟨a, - | ⟨b, L⟩⟩ <;> simp [feet, ending, map_piece]
    · exact ⟨congrArg₂ (fun a b => a :: b :: _) rfl rfl, rfl⟩
    · rcases L with - | ⟨a, - | ⟨b, L⟩⟩ <;> simp [feet, ending, map_piece, h]
  induction W generalizing L with
  | nil => exact ⟨rfl, rfl⟩
  | cons l W ih =>
    have h1 : next (L.map (Prod.map φ id)) (Prod.map id g l) = (next L l).map (Prod.map φ id) := by
      rw [next, next, List.map_append, List.map_take, ← (key _ _ _).1, List.map_drop]
      rfl
    have h2 := ih (next L l)
    rw [List.map_cons, row, List.foldl_cons, h1, ← row, h2.1, pieces, h1, h2.2, pieces,
      List.map_append, ← (key _ _ _).2, List.map_drop]
    exact ⟨rfl, rfl⟩

theorem coloured_rename (g : ℕ → ℕ) (l : SimpleTangle I ℕ × ℕ) :
    coloured (Prod.map id g l) = (coloured l).map (Prod.map (Mark.map g) id) := by
  obtain ⟨⟨p, v | x | x | ⟨x, y, o⟩, q⟩, j⟩ := l
  exacts [rfl, rfl, rfl, congrArg₂ (fun a b => [(a, x.1), (b, y.1)]) (map_pieceMark g _ _).symm
    (map_pieceMark g _ _).symm]

theorem minima_rename (g : ℕ → ℕ) (W : List (SimpleTangle I ℕ × ℕ)) :
    minima (W.map (Prod.map id g)) = (minima W).map g := by
  rw [minima, minima, List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun l _ => ?_
  obtain ⟨⟨p, v | x | x | x, q⟩, j⟩ := l <;> rfl

theorem signs_rename (g : ℕ → ℕ) (W : List (SimpleTangle I ℕ × ℕ)) :
    signs (W.map (Prod.map id g)) = (signs W).map (Prod.map g id) := by
  rw [signs, signs, List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun l _ => ?_
  obtain ⟨⟨p, v | x | x | x, q⟩, j⟩ := l <;> rfl

variable {n : ℕ} {vs : List Bool} {c : List I} {s : List (TangleEnd I)} {σ σ' : ℕ → Bool}
  {D : Diagram Bool}

/-- The Gauss diagram of a sliced diagram whose simple tangles get other numbers. -/
theorem Marked.rename (h : Marked n vs c s σ W D)
    (hg : ((W.map (Prod.map id g)).map Prod.snd).Nodup) (hσ : ∀ a ∈ signs W, σ' (g a.1) = a.2) :
    Marked n vs c s σ' (W.map (Prod.map id g)) (D.mapMarks (Mark.map g)) := by
  set φ := portMark (Mark.map g) with hφ
  have h1 : (start s).map (Prod.map φ id) = start s := by
    rw [start, List.map_map]
    rfl
  obtain ⟨h2, h3⟩ := pieces_rename g (start s) W
  rw [h1] at h2 h3
  refine ⟨h.ends, h.vertices, h.caps, ?_, ?_, hg, ?_⟩
  · rw [links_mapMarks, h2, h3, finish_map fun _ => rfl, ← List.map_append]
    exact h.links.map _
  · refine List.forall₂_map_left_iff.2 (h.loops.imp fun w i hw => ?_)
    obtain ⟨x, hx, hi⟩ := hw
    refine ⟨x.map g, List.mem_map_of_mem hx, ?_⟩
    obtain ⟨l, hl, hi⟩ := List.mem_flatMap.1 hi
    exact List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hl,
      coloured_rename g l ▸ List.mem_map_of_mem hi⟩
  · rw [signs_rename]
    exact List.forall_mem_map.2 hσ

/-- Different numbers can be replaced by as many other ones. -/
theorem exists_map_eq {l l' : List ℕ} (hl : l.Nodup) (h : l.length = l'.length) :
    ∃ g : ℕ → ℕ, l.map g = l' :=
  ⟨fun x => l'.getD (l.idxOf x) 0, List.ext_getElem (by simpa using h) fun i h1 h2 => by
    rw [List.length_map] at h1
    simp [hl.idxOf_getElem, h2]⟩

/-- Erasing crossings before or after they get other names. -/
theorem without_mapMarks_map {cs : List ℕ} {d : Diagram Bool}
    (h : ∀ c ∈ cs, ∀ k ∈ names d, g c = g k → c = k) :
    without (cs.map g) (d.mapMarks (Mark.map g)) = (without cs d).mapMarks (Mark.map g) := by
  rw [mapMarks_eq_reword, mapMarks_eq_reword, without, without, reword_reword, reword_reword]
  refine reword_congr (fun w hw => ?_) d.chords
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun x hx => decide_eq_decide.2 ?_
  have key : ∀ k ∈ names d, (∀ c ∈ cs.map g, some (g k) ≠ some c) ↔ ∀ c ∈ cs, some k ≠ some c :=
    fun k hk => ⟨fun h' c hc e => h' _ (List.mem_map_of_mem hc) (congrArg (Option.map g) e),
      fun h' c hc e => by
        obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
        exact h' c hc' (congrArg some (h c hc' k hk (Option.some.inj e).symm).symm)⟩
  rcases mark_cases (mem_marks_of_mem_words hw hx) with ⟨k, hk, rfl | rfl⟩ | rfl
  exacts [key k hk, key k hk, iff_of_true (fun _ _ => nofun) fun _ _ => nofun]

variable {bot top : ℕ → List (TangleEnd I)} {t : List (TangleEnd I)} {T : SlicedTangle bot top s t}
  {d : Diagram Bool}

/-- **The simple tangles may have any numbers.** -/
theorem Draws.exists (h : Draws vs c T d) (hbot : ∀ v, (bot v).length = 3)
    (htop : ∀ v, top v = []) (hW : W.map Prod.fst = T.1) (hn : (W.map Prod.snd).Nodup)
    (hσ : ∀ a ∈ signs W, σ a.1 = a.2) :
    ∃ D f, Marked (s.length + t.length) vs c s σ W D ∧ Numbers f σ (without (minima W) D) d := by
  obtain ⟨V, τ, D, f, hV, hD, hf⟩ := h
  obtain ⟨g, hg⟩ := exists_map_eq hD.nodup (l' := W.map Prod.snd) (by
    simpa using congrArg List.length (hV.trans hW.symm))
  have hVW : V.map (Prod.map id g) = W := by
    have h1 := List.zip_of_prod (xs := V.map (Prod.map id g)) (l := T.1) (l' := W.map Prod.snd)
      (by rw [List.map_map, ← hV]; rfl) (by rw [List.map_map, ← hg, List.map_map]; rfl)
    exact h1.trans (List.zip_of_prod hW rfl).symm
  subst hVW
  have hF := (fits_of_isPath hbot htop (hV ▸ T.2) (map_snd_start s)).1
  have h1 : ∀ k ∈ names (without (minima V) D), ∃ b, (k, b) ∈ signs V := fun k hk => by
    have : k ∈ crossings V := by
      rcases hk with hk | hk <;> obtain ⟨j, hj, e⟩ :=
        List.mem_flatMap.1 ((marks_without_minima hD hF).subset hk) <;>
          rcases List.mem_pair.1 e with e | e <;> cases e <;> exact hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 this
    exact ⟨a.2, ha⟩
  have h2 : ∀ k ∈ names D, k ∈ V.map Prod.snd := fun k hk => by
    have key : ∀ x ∈ D.marks, x.chord = some k → k ∈ V.map Prod.snd := fun x hx e => by
      by_contra h
      exact notMem_coloured h e ((marks_perm_of_links hD.links hF).subset hx)
    exact hk.elim (fun h => key _ h rfl) fun h => key _ h rfl
  have hD' := hD.rename (σ' := σ) (g := g) hn fun a ha => hσ _ (by
    rw [signs_rename]
    exact List.mem_map_of_mem ha)
  have hin := List.inj_on_of_nodup_map (f := g) (l := V.map Prod.snd) (by rwa [hg])
  obtain ⟨f', hf'⟩ := hf.rename (g := g) (s' := σ)
    (fun a ha b hb e => hin (h2 a (mem_names_without.1 ha).1) (h2 b (mem_names_without.1 hb).1) e)
    fun k hk => by
      obtain ⟨b, hb⟩ := h1 k hk
      rw [hD.sign _ hb]
      exact hσ _ (signs_rename g V ▸ List.mem_map_of_mem hb)
  refine ⟨_, f', hD', ?_⟩
  rw [minima_rename, without_mapMarks_map]
  · exact hf'
  · refine fun a ha b hb e => hin ?_ (h2 b hb) e
    obtain ⟨l, hl, e⟩ := List.mem_filterMap.1 ha
    obtain ⟨⟨p, v | x | x | x, q⟩, j⟩ := l <;> cases e
    exact List.mem_map_of_mem hl

end WFoamB.SKTG.Sliced
