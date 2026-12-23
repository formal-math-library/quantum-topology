/-
The levels of a diagram as levels that draw, and runs of such levels put one after another.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.Redraw
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.DrawsLevels

/-!
# The cuts of runs of levels

Every level of a diagram draws its slab between the words of the two cuts next to it.  Runs of
levels that draw may be put one after another; the cuts of the result between two runs carry the
words between them.

* `SkeinStructure.LoopExpansion.draws₁_level`: a level of a diagram draws its slab.
* `SkeinStructure.LoopExpansion.exists_cuts_flatten`: the cuts of runs put one after another.
* `SkeinStructure.LoopExpansion.DrawsLevels.isPath`: the slabs of a run form a path.
-/

open Autonomous.WordCat TangleB
open Diagram.Sliced (orientedRow)

namespace SkeinStructure.LoopExpansion

open Kontsevich Kontsevich.ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- **A level of a diagram draws its slab** between the signs of the two cuts next to it. -/
theorem draws₁_level {j : ℕ} (hj : j < D.levels.length) :
    D.levels[j].Draws₁ (D.slab j D.levels[j]) (D.signs j) (D.signs (j + 1)) := by
  have hp := D.isPath_window hj
  have hw : D.window j = (D.slab j D.levels[j]).toList := by
    simp [ParenthesizedDiagram.window, List.getElem?_eq_getElem hj]
  rw [hw] at hp
  have hlY : D.levels[j].above.length = (D.signs j).length := by
    rw [signs, List.length_map, D.length_dirs hj, Level.Shape.cutWidth_eq hj]
  have hmap : ∀ m, (D.signs m).map not = D.dirs.getD m [] := fun m => by
    simp [signs, List.map_map, Function.comp_def]
  refine ⟨hlY, ?_, ?_, ?_, ?_, fun D' j' hY hX => ?_⟩
  · rw [signs, List.length_map, (Level.Shape.dirs_of_orientedRow (D.oriented hj)).2.1]
  · cases hs : D.slab j D.levels[j] with
    | none => rw [hs] at hp; exact hp.symm
    | some s =>
      rw [hs] at hp
      simp only [Option.toList_some, IsPath] at hp
      exact ⟨hp.2, hp.1.symm⟩
  · generalize hl : D.levels[j] = l at hlY
    cases l with
    | @crossing pos t i hi =>
      have hi' : i < t.length := hi
      obtain ⟨e1, -⟩ := Level.Shape.width_crossing pos t i hi
      have h1 : min i (D.signs j).length = i := by omega
      have h2 : (D.signs j).length - (i + 2) = t.length - 1 - i := by omega
      cases pos <;>
        simp [slab, Level.Shape.row, CutWalk.slabRow, CutWalk.piece, h1, h2]
    | @cap t i hi =>
      have hi' : i < t.length := hi
      obtain ⟨e1, -⟩ := Level.Shape.width_cap t i hi
      have h1 : min i (D.signs j).length = i := by omega
      have h2 : (D.signs j).length - i = t.length - 1 - i := by omega
      simp [slab, Level.Shape.row, CutWalk.slabRow, CutWalk.piece, h1, h2]
    | @cup t i hi =>
      have hi' : i < t.length := hi
      have e : (D.signs (j + 1)).length = t.length - 1 := by
        rw [signs, List.length_map, (Level.Shape.dirs_of_orientedRow (D.oriented hj)).2.1, hl]
        have := (Level.Shape.width_cup t i hi).2
        omega
      have h1 : min i (D.signs (j + 1)).length = i := by omega
      have h2 : (D.signs (j + 1)).length - i = t.length - 1 - i := by omega
      simp [slab, Level.Shape.row, CutWalk.slabRow, CutWalk.piece, h1, h2]
    | @move rev t i A B C hi =>
      show List.replicate _ _ = List.replicate _ _
      exact congrArg (fun n => List.replicate n _) hlY
  · rw [hmap, hmap]
    exact D.oriented hj
  · have h1 : D'.dirs.getD j' [] = D.dirs.getD j [] :=
      (List.map_injective_iff.2 Bool.not_injective) hY
    have h2 : D'.dirs.getD (j' + 1) [] = D.dirs.getD (j + 1) [] :=
      (List.map_injective_iff.2 Bool.not_injective) hX
    cases D.levels[j] <;> simp only [slab, isUp, h1, h2, hY, hX]

end SkeinStructure.LoopExpansion

open Kontsevich (Level)

namespace SkeinStructure.LoopExpansion

/-- The slabs of a run, from the bottom up, form a path. -/
theorem DrawsLevels.isPath {ls : List Level.Shape} {ss : List (Slab RibbonCat.sig)}
    {Y X : List Bool} (h : DrawsLevels ls ss Y X) : IsPath (S := RibbonCat.sig) X ss.reverse Y := by
  induction h with
  | nil Y => rfl
  | @cons l o ls ss Y Z X h _ ih =>
    have he := h.ends
    cases o with
    | none =>
      obtain rfl : Y = Z := he
      simpa using ih
    | some s =>
      rw [Option.toList_some, List.singleton_append, List.reverse_cons]
      exact ih.append ⟨he.2.symm, he.1⟩

/-- A chain that begins with a level. -/
theorem IsChain.uncons {l : List Level.Shape} {a : Level.Shape} {y z : NonAssocWord Unit}
    (h : IsChain y (a :: l) z) : a.above = y ∧ IsChain a.below l z := by
  unfold IsChain at h ⊢
  simpa using h

/-- **The cuts of runs put one after another.**  Each run is given with its slabs and with the
word above it. -/
theorem exists_cuts_flatten :
    ∀ (cs : List (List Level.Shape × List (Slab RibbonCat.sig) × List Bool)) (X : List Bool),
      (∀ i (hi : i < cs.length), DrawsLevels cs[i].1 cs[i].2.1 cs[i].2.2
        (((cs.map fun c => c.2.2) ++ [X]).getD (i + 1) [])) →
      ∃ st : List (Level.Shape × Option (Slab RibbonCat.sig) × List Bool),
        st.map Prod.fst = (cs.map fun c => c.1).flatten ∧
        (st.filterMap fun x => x.2.1) = (cs.map fun c => c.2.1).flatten ∧
        (∀ j (hj : j < st.length), (st[j].1).Draws₁ st[j].2.1 st[j].2.2
          (((st.map fun x => x.2.2) ++ [X]).getD (j + 1) [])) ∧
        (∀ i ≤ cs.length,
          ((st.map fun x => x.2.2) ++ [X]).getD ((cs.take i).map fun c => c.1).flatten.length [] =
            ((cs.map fun c => c.2.2) ++ [X]).getD i []) ∧
        ∀ i (hi : i < cs.length),
          (((st.drop ((cs.take i).map fun c => c.1).flatten.length).take cs[i].1.length).filterMap
            fun x => x.2.1) = cs[i].2.1
  | [], X, _ => ⟨[], rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun i hi => by
      obtain rfl : i = 0 := Nat.le_zero.1 hi
      rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | c :: cs, X, h => by
    obtain ⟨st, h1, h2, h3, h4, h5⟩ := exists_cuts_flatten cs X fun i hi => by
      simpa using h (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨s₁, g1, g2, g3, g4⟩ := (h 0 (Nat.succ_pos _)).exists_cuts
    have hZ : ((c :: cs).map (fun c => c.2.2) ++ [X]).getD (0 + 1) [] =
        ((st.map fun x => x.2.2) ++ [X]).getD 0 [] := by
      have := h4 0 (Nat.zero_le _)
      simp only [List.take_zero, List.map_nil, List.flatten_nil, List.length_nil] at this
      simpa using this.symm
    simp only [List.getElem_cons_zero] at g1 g2 g3 g4
    rw [hZ] at g3 g4
    set Z := ((st.map fun x => x.2.2) ++ [X]).getD 0 []
    have hlen : c.1.length = s₁.length := by rw [← g1, List.length_map]
    have key : ∀ m, (((s₁ ++ st).map fun x => x.2.2) ++ [X]).getD m [] =
        if m < s₁.length then ((s₁.map fun x => x.2.2) ++ [Z]).getD m []
        else ((st.map fun x => x.2.2) ++ [X]).getD (m - s₁.length) [] := fun m => by
      rw [List.map_append, List.append_assoc]
      split_ifs with hm
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append, hm]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append, hm]
    refine ⟨s₁ ++ st, by simp [g1, h1], by simp [g2, h2], fun j hj => ?_, fun i hi => ?_,
      fun i hi => ?_⟩
    · rw [key]
      by_cases hj1 : j < s₁.length
      · rw [List.getElem_append_left hj1]
        have := g4 j hj1
        split_ifs with hj2
        · exact this
        · obtain hj3 : j + 1 = s₁.length := by omega
          rw [hj3, Nat.sub_self]
          simpa [List.getD_eq_getElem?_getD, hj3, Z] using this
      · rw [if_neg (by omega), List.getElem_append_right (by omega),
          show j + 1 - s₁.length = j - s₁.length + 1 by omega]
        exact h3 _ (by simp at hj; omega)
    · rw [key]
      rcases i with _ | i
      · simp only [List.take_zero, List.map_nil, List.flatten_nil, List.length_nil]
        split_ifs with h0
        · rw [g3]
          simp
        · have e : s₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst e
          simpa [Z] using g3
      · simp only [List.take_succ_cons, List.map_cons, List.flatten_cons, List.length_append,
          List.cons_append, List.getD_cons_succ]
        rw [if_neg (by omega), hlen, Nat.add_sub_cancel_left]
        exact h4 i (by simpa using hi)
    · rcases i with _ | i
      · simp only [List.take_zero, List.map_nil, List.flatten_nil, List.length_nil, List.drop_zero,
          List.getElem_cons_zero, hlen, List.take_left]
        exact g2
      · simp only [List.take_succ_cons, List.map_cons, List.flatten_cons, List.length_append,
          List.getElem_cons_succ, hlen, List.drop_length_add_append]
        exact h5 i (by simpa using hi)

end SkeinStructure.LoopExpansion
