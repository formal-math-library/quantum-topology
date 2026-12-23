import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Step

/-!
# The matrix of a truncated graph

A truncation of a weighted graded graph is given by `T`, whose entry `n` lists, for the vertices
of depth `n + 1`, the rows of edge numbers to the vertices of depth `n`; depth `0` is the base
alone, or any single vertex of the graph. Its adjacency matrix is computed from `T`.

## Main results

* `SmallIndexSubfactors.Enumeration.pieceMatrix`: the adjacency matrix of a truncation.
* `SmallIndexSubfactors.Enumeration.exists_embedding_pieceMatrix_from`: it is a piece of the
  graph, also when recorded from a single vertex of any depth `m` in place of the base.
* `SmallIndexSubfactors.Enumeration.exists_embedding_pieceMatrix_next`: whole levels with a
  partly built further depth form a piece, so tests on pieces may prune the generator.
-/

namespace SmallIndexSubfactors

/-- The entry of a matrix given by rows; `0` outside it. -/
def entry (M : List (List ℕ)) (i j : ℕ) : ℕ :=
  (M.getD i []).getD j 0

namespace Enumeration

open Subfactor.Gap

/-- The pairs (depth, position) of the vertices of a truncation, depth by depth from `j` on. -/
def labelsFrom : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | j, s :: ss => (List.range s).map (fun i => (j, i)) ++ labelsFrom (j + 1) ss

/-- The pairs (depth, position) of the vertices of the truncation `T`. -/
def pieceLabels (T : List (List (List ℕ))) : List (ℕ × ℕ) :=
  labelsFrom 0 (1 :: T.map List.length)

/-- The number of edges between two labelled vertices of the truncation `T`. -/
def pieceEntry (T : List (List (List ℕ))) (a b : ℕ × ℕ) : ℕ :=
  if b.1 = a.1 + 1 then ((T.getD a.1 []).getD b.2 []).getD a.2 0
  else if a.1 = b.1 + 1 then ((T.getD b.1 []).getD a.2 []).getD b.2 0
  else 0

/-- The adjacency matrix of the truncation `T`, rows in the order of `pieceLabels`. -/
def pieceMatrix (T : List (List (List ℕ))) : List (List ℕ) :=
  (pieceLabels T).map fun a => (pieceLabels T).map fun b => pieceEntry T a b

/-- The labels from depth `j` on are the positions within the levels. -/
theorem mem_labelsFrom : ∀ {j : ℕ} {ss : List ℕ} {a : ℕ × ℕ},
    a ∈ labelsFrom j ss → j ≤ a.1 ∧ a.2 < ss.getD (a.1 - j) 0
  | j, [], a, h => by simp [labelsFrom] at h
  | j, s :: ss, a, h => by
    rw [labelsFrom, List.mem_append, List.mem_map] at h
    rcases h with ⟨i, hi, rfl⟩ | h
    · simpa using List.mem_range.1 hi
    · obtain ⟨h1, h2⟩ := mem_labelsFrom h
      refine ⟨by omega, ?_⟩
      rw [show a.1 - j = a.1 - (j + 1) + 1 by omega, List.getD_cons_succ]
      exact h2

/-- All pairs of a depth and a position within that depth are labels. -/
theorem mem_labelsFrom_of_lt : ∀ {j : ℕ} {ss : List ℕ} {a : ℕ × ℕ},
    j ≤ a.1 → a.2 < ss.getD (a.1 - j) 0 → a ∈ labelsFrom j ss
  | j, [], a, _, h => by simp at h
  | j, s :: ss, a, hj, h => by
    rw [labelsFrom, List.mem_append, List.mem_map]
    rcases Nat.eq_or_lt_of_le hj with hja | hja
    · rw [← hja, Nat.sub_self, List.getD_cons_zero] at h
      exact .inl ⟨a.2, List.mem_range.2 h, Prod.ext hja rfl⟩
    · rw [show a.1 - j = a.1 - (j + 1) + 1 by omega, List.getD_cons_succ] at h
      exact .inr (mem_labelsFrom_of_lt hja h)

/-- No label occurs twice. -/
theorem nodup_labelsFrom : ∀ (j : ℕ) (ss : List ℕ), (labelsFrom j ss).Nodup
  | _, [] => List.nodup_nil
  | j, s :: ss => by
    rw [labelsFrom, List.nodup_append]
    refine ⟨List.nodup_range.map fun _ _ h => (Prod.ext_iff.1 h).2, nodup_labelsFrom _ ss, ?_⟩
    intro a ha b hb
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    rintro rfl
    have := (mem_labelsFrom hb).1
    simp at this

/-- An entry of the matrix in terms of the labels. -/
theorem entry_pieceMatrix (T : List (List (List ℕ))) {i j : ℕ} (hi : i < (pieceLabels T).length)
    (hj : j < (pieceLabels T).length) :
    entry (pieceMatrix T) i j = pieceEntry T (pieceLabels T)[i] (pieceLabels T)[j] := by
  simp [entry, pieceMatrix, hi, hj]

variable {V : Type*} {G : WGraph V} {d : ℝ}

/-- Levels recorded from the vertex `b` of depth `m`, possibly with vertices left out, form a
piece of the graph. -/
theorem exists_embedding_pieceMatrix_from (hG : G.IsGraded d) {T : List (List (List ℕ))} {m : ℕ}
    {b : V} (lv : ℕ → List V) (hbase : lv 0 = [b])
    (hlv : ∀ i, i ≤ T.length → (lv i).Nodup ∧ ∀ v ∈ lv i, G.depth v = m + i)
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow G (lv i))) :
    ∃ f : Fin (pieceMatrix T).length ↪ V, b ∈ Set.range f ∧
      ∀ i j : Fin (pieceMatrix T).length,
        entry (pieceMatrix T) i j ≤ nearAdj G (f i) (f j) := by
  have hlen : (pieceMatrix T).length = (pieceLabels T).length := List.length_map _
  let P : ℕ × ℕ → Prop := fun a => a.1 ≤ T.length ∧ a.2 < (lv a.1).length
  have hP : ∀ a ∈ pieceLabels T, P a := by
    intro a ha
    obtain ⟨-, h2⟩ := mem_labelsFrom ha
    rw [Nat.sub_zero] at h2
    rcases Nat.eq_zero_or_pos a.1 with h0 | hpos
    · rw [h0, List.getD_cons_zero] at h2
      exact ⟨by omega, by rw [h0, hbase]; simpa using h2⟩
    · obtain ⟨n, hn⟩ : ∃ n, a.1 = n + 1 := ⟨a.1 - 1, by omega⟩
      rw [hn, List.getD_cons_succ] at h2
      have hnlt : n < T.length := by
        by_contra hge
        rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega)] at h2
        omega
      refine ⟨by omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map,
        ← List.getD_eq_getElem T [] hnlt, hrows n hnlt, List.length_map] at h2
      rwa [hn]
  let vert : ℕ × ℕ → V := fun a => (lv a.1).getD a.2 b
  have hdepth : ∀ a, P a → G.depth (vert a) = m + a.1 := fun a ha => by
    rw [show vert a = (lv a.1)[a.2]'ha.2 from List.getD_eq_getElem _ _ ha.2]
    exact (hlv _ ha.1).2 _ (List.getElem_mem ha.2)
  have hup : ∀ a c, P a → P c → c.1 = a.1 + 1 →
      pieceEntry T a c = nearAdj G (vert a) (vert c) := by
    intro a c ha hc hac
    have hc2 : c.2 < (lv (a.1 + 1)).length := hac ▸ hc.2
    rw [pieceEntry, if_pos hac, hrows a.1 (by have := hc.1; omega),
      nearAdj_of_succ (by rw [hdepth a ha, hdepth c hc, hac, Nat.add_assoc]),
      List.getD_eq_getElem ((lv (a.1 + 1)).map _) [] (n := c.2)
        (by rw [List.length_map]; exact hc2), List.getElem_map]
    simp only [vert, hac]
    rw [levelRow, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact ha.2),
      List.getElem_map, List.getD_eq_getElem _ _ ha.2, List.getD_eq_getElem _ _ hc2]
  have hinj : ∀ a c, P a → P c → vert a = vert c → a = c := by
    intro a c ha hc hac
    have h1 : a.1 = c.1 := by
      have := congrArg G.depth hac
      rw [hdepth a ha, hdepth c hc] at this
      omega
    have hc2 : c.2 < (lv a.1).length := h1 ▸ hc.2
    simp only [vert, ← h1] at hac
    rw [List.getD_eq_getElem _ _ ha.2, List.getD_eq_getElem _ _ hc2] at hac
    exact Prod.ext h1 ((List.Nodup.getElem_inj_iff (hlv _ ha.1).1).1 hac)
  have hmem : ∀ i : Fin (pieceMatrix T).length,
      P ((pieceLabels T)[(i : ℕ)]'(hlen ▸ i.isLt)) := fun i => hP _ (List.getElem_mem _)
  refine ⟨⟨fun i => vert ((pieceLabels T)[(i : ℕ)]'(hlen ▸ i.isLt)), fun i j hij => Fin.ext
    ((List.Nodup.getElem_inj_iff (nodup_labelsFrom _ _)).1
      (hinj _ _ (hmem i) (hmem j) hij))⟩, ?_, fun i j => ?_⟩
  · exact ⟨⟨0, by simp [hlen, pieceLabels, labelsFrom]⟩,
      by simp [vert, pieceLabels, labelsFrom, hbase]⟩
  rw [entry_pieceMatrix T (hlen ▸ i.isLt) (hlen ▸ j.isLt)]
  change _ ≤ nearAdj G (vert ((pieceLabels T)[(i : ℕ)]'(hlen ▸ i.isLt)))
    (vert ((pieceLabels T)[(j : ℕ)]'(hlen ▸ j.isLt)))
  set a := (pieceLabels T)[(i : ℕ)]'(hlen ▸ i.isLt)
  set c := (pieceLabels T)[(j : ℕ)]'(hlen ▸ j.isLt)
  by_cases h1 : c.1 = a.1 + 1
  · exact (hup a c (hmem i) (hmem j) h1).le
  by_cases h2 : a.1 = c.1 + 1
  · rw [nearAdj_comm hG, ← hup c a (hmem j) (hmem i) h2, pieceEntry, pieceEntry, if_neg h1,
      if_pos h2, if_pos h2]
  · rw [pieceEntry, if_neg h1, if_neg h2]
    exact Nat.zero_le _

/-- Whole levels recorded from a single vertex `b` of depth `m`, with some vertices of the next
depth, form a piece of the graph. -/
theorem exists_embedding_pieceMatrix_next (hG : G.IsGraded d) {T : List (List (List ℕ))} {m : ℕ}
    {b : V} (lv : ℕ → List V) (hb : lv 0 = [b])
    (hlv : ∀ i, i ≤ T.length → IsLevelList G (m + i) (lv i))
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow G (lv i)))
    {ws : List V} (hws : ws.Nodup) (hw : ∀ w ∈ ws, G.depth w = m + T.length + 1) :
    ∃ f : Fin (pieceMatrix (T ++ [ws.map (levelRow G (lv T.length))])).length ↪ V,
      b ∈ Set.range f ∧ ∀ i j : Fin (pieceMatrix (T ++ [ws.map (levelRow G (lv T.length))])).length,
        entry (pieceMatrix (T ++ [ws.map (levelRow G (lv T.length))])) i j ≤
        nearAdj G (f i) (f j) := by
  refine exists_embedding_pieceMatrix_from hG (m := m) (b := b)
    (fun i => if i ≤ T.length then lv i else ws) (by simp [hb]) (fun i hi => ?_) fun i hi => ?_
  · rw [List.length_append, List.length_singleton] at hi
    by_cases hiT : i ≤ T.length
    · simp only [if_pos hiT]
      exact ⟨(hlv i hiT).1, fun v hv => ((hlv i hiT).2 v).1 hv⟩
    · simp only [if_neg hiT]
      exact ⟨hws, fun v hv => by rw [hw v hv]; omega⟩
  · rw [List.length_append, List.length_singleton] at hi
    simp only [if_pos (show i ≤ T.length by omega)]
    by_cases hiT : i < T.length
    · rw [List.getD_append _ _ _ _ hiT, if_pos (show i + 1 ≤ T.length by omega)]
      exact hrows i hiT
    · obtain rfl : i = T.length := by omega
      rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero,
        if_neg (by omega)]

end Enumeration

end SmallIndexSubfactors
