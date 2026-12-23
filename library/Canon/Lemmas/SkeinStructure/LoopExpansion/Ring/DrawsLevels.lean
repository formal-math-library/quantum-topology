/-
Levels with any brackets that draw a given word of slabs.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.BundleCrossing

/-!
# Levels that draw a word

Levels with any brackets draw a word of slabs between two words of signs when, level by level,
each draws one slab of the word or is a move of brackets.  A closed tangle that reads the word is
then drawn by a diagram with exactly these levels, whatever the brackets.

* `SkeinStructure.LoopExpansion.DrawsLevels`: the levels draw the slabs, listed from the top down.
* `SkeinStructure.LoopExpansion.draws₁_crossing`, `draws₁_cap`, `draws₁_cup`,
  `draws₁_move'`: single levels in any brackets.
* `SkeinStructure.LoopExpansion.drawsLevels_leftNormed`: every word has left-normed levels.
* `SkeinStructure.LoopExpansion.exists_draws_of_cuts`, `exists_draws_of_drawsLevels`: the diagram
  with given levels.
-/

open Set Autonomous.WordCat TangleB
open Diagram (Elementary)
open Diagram.Sliced (orientedRow)
open Kontsevich (Level)

namespace SkeinStructure.LoopExpansion

/-- The levels `ls` draw the slabs `ss`, both listed from the top down, between the words of
signs `Y` above and `X` below. -/
inductive DrawsLevels :
    List Level.Shape → List (Slab RibbonCat.sig) → List Bool → List Bool → Prop
  | nil (Y : List Bool) : DrawsLevels [] [] Y Y
  | cons {l : Level.Shape} {o : Option (Slab RibbonCat.sig)} {ls : List Level.Shape}
      {ss : List (Slab RibbonCat.sig)} {Y Z X : List Bool} (h : l.Draws₁ o Y Z)
      (t : DrawsLevels ls ss Z X) : DrawsLevels (l :: ls) (o.toList ++ ss) Y X

/-- Runs of levels that draw follow one another. -/
theorem DrawsLevels.append {ls ls' : List Level.Shape} {ss ss' : List (Slab RibbonCat.sig)}
    {Y Z X : List Bool} (h : DrawsLevels ls ss Y Z) (h' : DrawsLevels ls' ss' Z X) :
    DrawsLevels (ls ++ ls') (ss ++ ss') Y X := by
  induction h with
  | nil => exact h'
  | cons h _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .cons h (ih h')

/-- One level. -/
theorem DrawsLevels.single {l : Level.Shape} {o : Option (Slab RibbonCat.sig)} {Y X : List Bool}
    (h : l.Draws₁ o Y X) : DrawsLevels [l] o.toList Y X := by
  simpa using DrawsLevels.cons h (.nil X)

/-- A crossing draws its slab in any brackets. -/
theorem draws₁_crossing (pos u v : Bool) (t : FreeMagma Unit) (L R : List Bool) {i : ℕ}
    (hi : i < t.length) (hL : L.length = i) (ht : t.length = L.length + R.length + 1) :
    (Level.Shape.crossing pos t i (hi := hi)).Draws₁
      (some ⟨L, .box (pos, u, v), R⟩) (L ++ v :: u :: R) (L ++ u :: v :: R) := by
  subst hL
  obtain ⟨e1, e2⟩ := Level.Shape.width_crossing pos t L.length hi
  have hR : t.length - 1 - L.length = R.length := by omega
  refine ⟨?_, ?_, ⟨rfl, rfl⟩, ?_, ?_, fun D j hY hX => ?_⟩
  · simp only [e1, List.length_append, List.length_cons]
    omega
  · simp only [e2, List.length_append, List.length_cons]
    omega
  · cases pos <;> simp [Level.Shape.row, hR, Kontsevich.CutWalk.slabRow, Kontsevich.CutWalk.piece]
  · have h := Kontsevich.orientedRow_replicate (R.map not)
    rw [List.length_map] at h
    cases pos <;> simp [Level.Shape.row, hR] <;>
      rw [← List.length_map (f := not) (as := L), Kontsevich.orientedRow_replicate_append] <;>
      simp [orientedRow, h]
  · have h0 := Kontsevich.ParenthesizedDiagram.not_isUp D hX (i := L.length) (by simp)
    have h1 := Kontsevich.ParenthesizedDiagram.not_isUp D hX (i := L.length + 1) (by simp)
    rw [(Kontsevich.getElem_node rfl (by simp) (by simp)).1] at h0
    rw [(Kontsevich.getElem_node rfl (by simp) (by simp)).2] at h1
    simp [Kontsevich.ParenthesizedDiagram.slab, hY, h0, h1, List.drop_append]

/-- A maximum draws its slab in any brackets. -/
theorem draws₁_cap (x : Bool) (t : FreeMagma Unit) (L R : List Bool) {i : ℕ} (hi : i < t.length)
    (hL : L.length = i) (ht : t.length = L.length + R.length + 1) :
    (Level.Shape.cap t i (hi := hi)).Draws₁
      (some ⟨L, .cap x, R⟩) (L ++ R) (L ++ (!x) :: x :: R) := by
  subst hL
  obtain ⟨e1, e2⟩ := Level.Shape.width_cap t L.length hi
  have hR : t.length - 1 - L.length = R.length := by omega
  refine ⟨?_, ?_, ⟨rfl, rfl⟩, ?_, ?_, fun D j hY hX => ?_⟩
  · simp only [List.length_append]
    omega
  · simp only [e2, List.length_append, List.length_cons]
    omega
  · simp [Level.Shape.row, hR, Kontsevich.CutWalk.slabRow, Kontsevich.CutWalk.piece]
  · have h := Kontsevich.orientedRow_replicate (R.map not)
    rw [List.length_map] at h
    simp [Level.Shape.row, hR]
    rw [← List.length_map (f := not) (as := L), Kontsevich.orientedRow_replicate_append]
    simp [orientedRow, h]
  · have h0 := Kontsevich.ParenthesizedDiagram.not_isUp D hX (i := L.length) (by simp)
    rw [(Kontsevich.getElem_node rfl (by simp) (by simp)).1] at h0
    simp only [Bool.not_inj_iff] at h0
    simp [Kontsevich.ParenthesizedDiagram.slab, hY, h0]

/-- A minimum draws its slab in any brackets. -/
theorem draws₁_cup (x : Bool) (t : FreeMagma Unit) (L R : List Bool) {i : ℕ} (hi : i < t.length)
    (hL : L.length = i) (ht : t.length = L.length + R.length + 1) :
    (Level.Shape.cup t i (hi := hi)).Draws₁
      (some ⟨L, .cup x, R⟩) (L ++ x :: (!x) :: R) (L ++ R) := by
  subst hL
  obtain ⟨e1, e2⟩ := Level.Shape.width_cup t L.length hi
  have hR : t.length - 1 - L.length = R.length := by omega
  refine ⟨?_, ?_, ⟨rfl, rfl⟩, ?_, ?_, fun D j hY hX => ?_⟩
  · simp only [e1, List.length_append, List.length_cons]
    omega
  · simp only [List.length_append]
    omega
  · simp [Level.Shape.row, hR, Kontsevich.CutWalk.slabRow, Kontsevich.CutWalk.piece]
  · have h := Kontsevich.orientedRow_replicate (R.map not)
    rw [List.length_map] at h
    simp [Level.Shape.row, hR]
    rw [← List.length_map (f := not) (as := L), Kontsevich.orientedRow_replicate_append]
    simp [orientedRow, h]
  · have h0 := Kontsevich.ParenthesizedDiagram.not_isUp D hY (i := L.length) (by simp)
    rw [(Kontsevich.getElem_node rfl (by simp) (by simp)).1] at h0
    simp [Kontsevich.ParenthesizedDiagram.slab, hX, h0]

/-- A move of brackets draws nothing. -/
theorem draws₁_move' (rev : Bool) (t : FreeMagma Unit) (A B C : FreeMagma Unit) {i : ℕ}
    (hi : i < t.length) (Z : List Bool)
    (hZ : Z.length + 1 = t.length + (A.length + B.length + C.length)) :
    (Level.Shape.move rev t i A B C (hi := hi)).Draws₁ none Z Z := by
  obtain ⟨e1, e2⟩ := Level.Shape.width_move rev t i A B C hi
  have hrow : (Level.Shape.move rev t i A B C (hi := hi)).row =
      List.replicate Z.length .id :=
    congrArg (fun n => List.replicate n _)
      (show (Level.Shape.move rev t i A B C (hi := hi)).above.length = _ by omega)
  refine ⟨by omega, by omega, rfl, hrow, ?_, fun D j _ _ => rfl⟩
  rw [hrow, ← List.length_map (f := not) (as := Z)]
  exact Kontsevich.orientedRow_replicate _

/-- Levels with the word of the cut above each that draw a word, as a run of drawing levels. -/
theorem DrawsLevels.of_forall :
    ∀ (st : List (Level.Shape × Option (Slab RibbonCat.sig) × List Bool)) (X : List Bool),
      (∀ j (hj : j < st.length), (st[j].1).Draws₁ st[j].2.1 st[j].2.2
        (((st.map fun x => x.2.2) ++ [X]).getD (j + 1) [])) →
      DrawsLevels (st.map Prod.fst) (st.filterMap fun x => x.2.1)
        (((st.map fun x => x.2.2) ++ [X]).getD 0 []) X
  | [], X, _ => .nil X
  | ⟨l, o, Y⟩ :: st, X, hd => by
    have h := DrawsLevels.cons (hd 0 (Nat.succ_pos _))
      (DrawsLevels.of_forall st X fun j hj => hd (j + 1) (Nat.succ_lt_succ hj))
    cases o <;> simpa using h

/-- **Left-normed levels for every word of slabs.** -/
theorem drawsLevels_leftNormed {w : List (Slab RibbonCat.sig)} {X Y : List Bool}
    (h : IsPath (S := RibbonCat.sig) X w Y) :
    ∃ ls, DrawsLevels ls w.reverse Y X ∧
      IsChain (Kontsevich.leftNormed Y.length) ls (Kontsevich.leftNormed X.length) := by
  obtain ⟨st, hf, hb, h0, hd⟩ := Kontsevich.exists_bracketed_levels h
  refine ⟨st.map Prod.fst, hf ▸ h0 ▸ DrawsLevels.of_forall st X hd, ?_⟩
  simpa [IsChain, List.map_map, Function.comp_def] using hb

/-- The words of the cuts of levels that draw. -/
theorem DrawsLevels.exists_cuts {ls : List Level.Shape} {ss : List (Slab RibbonCat.sig)}
    {Y X : List Bool} (h : DrawsLevels ls ss Y X) :
    ∃ st : List (Level.Shape × Option (Slab RibbonCat.sig) × List Bool),
      st.map Prod.fst = ls ∧ (st.filterMap fun x => x.2.1) = ss ∧
      ((st.map fun x => x.2.2) ++ [X]).getD 0 [] = Y ∧
      ∀ j (hj : j < st.length), (st[j].1).Draws₁ st[j].2.1 st[j].2.2
        (((st.map fun x => x.2.2) ++ [X]).getD (j + 1) []) := by
  induction h with
  | nil Y => exact ⟨[], rfl, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | @cons l o ls ss Y Z X h _ ih =>
    obtain ⟨st, h1, h2, h3, h4⟩ := ih
    refine ⟨(l, o, Y) :: st, by simp [h1], by cases o <;> simp [h2], rfl, fun j hj => ?_⟩
    rcases j with _ | j
    · show l.Draws₁ o Y _
      simp only [List.map_cons, List.cons_append, List.getD_cons_succ]
      rw [h3]
      exact h
    · exact h4 j (Nat.lt_of_succ_lt_succ hj)

/-- **The diagram with given levels and cuts.**  A closed tangle whose diagram reads as a word is
drawn by a diagram with any levels and words of cuts that draw this word, provided the brackets of
the levels join up. -/
theorem exists_draws_of_cuts {k : ℕ} {T : TangleB 0 k} {w : List (Slab RibbonCat.sig)}
    (hW : T.IsMorseWord w)
    {st : List (Kontsevich.Level.Shape × Option (Slab RibbonCat.sig) × List Bool)}
    (hslabs : (st.filterMap fun x => x.2.1) = w.reverse)
    (hfirst : ((st.map fun x => x.2.2) ++ [([] : List Bool)]).getD 0 ([] : List Bool) = [])
    (hd : ∀ j (hj : j < st.length), (st[j].1).Draws₁ st[j].2.1 st[j].2.2
      (((st.map fun x => x.2.2) ++ [([] : List Bool)]).getD (j + 1) []))
    (hchain : IsChain 1 (st.map Prod.fst) 1) :
    ∃ D : Kontsevich.ParenthesizedDiagram k, D.levels = st.map Prod.fst ∧
      (∀ j, D.signs j = ((st.map fun x => x.2.2) ++ [([] : List Bool)]).getD j []) ∧ D.Draws T := by
  open Kontsevich in
  set cuts : List (List Bool) := (st.map fun x => x.2.2) ++ [[]] with hcuts
  set rows := st.map fun x => x.1.row with hrows
  set dirs := cuts.map fun Z => Z.map not with hdirs
  have hsigns : ∀ j, (dirs.getD j []).map not = cuts.getD j [] := fun j => by
    simp only [hdirs, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases cuts[j]? <;> simp [List.map_map, Function.comp_def]
  obtain ⟨z, hlt, hout, hlev, hwin⟩ : ∃ z : ℕ → ℝ, (∀ j < st.length, z (j + 1) < z j) ∧
      (∀ p ∈ T.carrier, z st.length < p.2.2 ∧ p.2.2 < z 0) ∧
      (∀ j < st.length, T.IsLevelWord 0 T.width (z j) (cuts.getD j [])) ∧
      ∀ j (hj : j < st.length), T.IsWordIn 0 T.width (z (j + 1)) (z j) [] st[j].2.1.toList := by
    by_cases hne : st = []
    · subst hne
      obtain rfl : w = [] := by simpa using hslabs.symm
      obtain rfl := ParenthesizedDiagram.eq_zero_of_isMorseWord_nil hW
      refine ⟨fun _ => 0, by simp, fun p hp => ?_, by simp, by simp⟩
      rw [carrier_eq_image_jets] at hp
      obtain ⟨j, hj, -⟩ := hp
      obtain ⟨κ, -⟩ := CutWalk.exists_circle_of_mem_jets hj
      exact κ.elim0
    · obtain ⟨z, h1, h2, h3, h4⟩ := exists_bracketed_heights hW st hne hslabs hfirst hd
      exact ⟨z, h1, h2, fun j hj => h3 j hj.le, h4⟩
  have hlen : rows.length = st.length := List.length_map _
  have hcut : ∀ j (hj : j < st.length), cuts.getD j [] = st[j].2.2 := fun j hj => by
    simp [hcuts, List.getD_eq_getElem?_getD, List.getElem?_append, hj]
  have hrow : ∀ j (hj : j < st.length), Diagram.Sliced.layer rows j = st[j].1.row := fun j hj => by
    simp [Diagram.Sliced.layer, hrows, List.getD_eq_getElem?_getD, hj]
  have hwidth : ∀ j (hj : j < st.length), (dirs.getD j []).length = st[j].2.2.length :=
    fun j hj => by rw [← List.length_map (f := not), hsigns, hcut j hj]
  have hC : CutWalk.IsCutBy T z rows dirs := by
    refine ⟨hlen.symm ▸ hlt, hlen.symm ▸ hout, fun j hj => hsigns j ▸ hlev j (hlen ▸ hj),
      fun j hj => ?_, fun j hj => ?_⟩
    · have hj' := hlen ▸ hj
      have h := hd j hj'
      rw [hrow j hj', hwidth j hj', h.row_eq]
      have he := h.ends
      cases hs : st[j].2.1 with
      | none => exact (CutWalk.simpleEnds_replicate_id _ _).symm
      | some s =>
        rw [hs] at he
        rw [← he.1]
        have hp := CutWalk.ends_piece_true s.gen
        simp [CutWalk.slabRow, Diagram.simpleEnds, Slab.tgt, Elementary.ends] at hp ⊢
        omega
    · have hj' := hlen ▸ hj
      have h := hwin j hj'
      rw [hrow j hj', (hd j hj').row_eq, hwidth j hj']
      cases hs : st[j].2.1 with
      | none =>
        rw [hs] at h
        exact Or.inl ⟨h.forall_isLevelWord_of_nil, rfl⟩
      | some s =>
        rw [hs] at h
        obtain ⟨ζ, h1, h2, h3, h4⟩ := h.exists_layer_of_singleton
        exact Or.inr ⟨ζ, s, h1, h2, h3, h4, rfl⟩
  obtain ⟨walk, hne, hst, hwalk, hcovers, hon⟩ := hC.exists_walk
  obtain ⟨D, hDl, hDd, hDw⟩ := ParenthesizedDiagram.exists_of_shapes (st.map Prod.fst) dirs walk
    hchain
    (by simpa [hdirs, hcuts, List.map_map, Function.comp_def] using isOrientation_rows st [] hd)
    (by simp [hdirs, hcuts, List.getD_eq_getElem?_getD])
    (by simpa [hrows, List.map_map, Function.comp_def] using hwalk)
    (by simpa [hrows] using hcovers) hne hst
  have hDs : ∀ j, D.signs j = cuts.getD j [] := fun j => by
    rw [ParenthesizedDiagram.signs, hDd, hsigns j]
  refine ⟨D, hDl, hDs, z, ?_, ?_, fun j => ?_⟩
  · simpa [hDl] using hlt
  · simpa [hDl] using hout
  · have hj : (j : ℕ) < st.length := by simpa [hDl] using j.2
    have hl : D.levels[(j : ℕ)] = st[(j : ℕ)].1 := by simp [hDl]
    have hslab : D.slab j (st[(j : ℕ)].1) = st[(j : ℕ)].2.1 :=
      (hd j hj).slab_eq D j ((hDs j).trans (hcut j hj)) (hDs _)
    refine ⟨hDs j ▸ hlev j hj, ?_, fun c i hi => hon j (hlen.symm ▸ hj) c i (hDw ▸ hi)⟩
    rw [Fin.getElem_fin, hl, hslab]
    exact hwin j hj

open Kontsevich in
/-- **The diagram with given levels.**  A closed tangle whose diagram reads as a word is drawn by
a diagram with any levels, of whatever brackets, that join up and draw this word. -/
theorem exists_draws_of_drawsLevels {k : ℕ} {T : TangleB 0 k} {w : List (Slab RibbonCat.sig)}
    (hW : T.IsMorseWord w) {ls : List Level.Shape} (hdraw : DrawsLevels ls w.reverse [] [])
    (hchain : IsChain 1 ls 1) :
    ∃ D : ParenthesizedDiagram k, D.levels = ls ∧ D.Draws T := by
  obtain ⟨st, rfl, hslabs, hfirst, hd⟩ := hdraw.exists_cuts
  obtain ⟨D, hl, -, hT⟩ := exists_draws_of_cuts hW hslabs hfirst hd hchain
  exact ⟨D, hl, hT⟩

end SkeinStructure.LoopExpansion
