/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Sliced.Exists

/-!
# The crossings of a sliced diagram

When the marks at the minima are erased from the Gauss diagram of a sliced diagram, its crossings
are left, and they can be numbered.

## Main definitions

* `WFoamB.SKTG.Sliced.crossings`: the numbers of the crossings.

## Main results

* `WFoamB.SKTG.Sliced.marks_without_minima`: the marks that are left.
* `WFoamB.SKTG.Sliced.exists_numbers`: the crossings of a diagram can be numbered.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {L : List Foot} {W : List (SimpleTangle I ℕ × ℕ)}

/-- The crossings of a diagram in which they have names can be numbered. -/
theorem exists_numbers {X : Diagram Bool} {L : List ℕ} (hL : L.Nodup)
    (hX : X.marks.Perm (L.flatMap fun c => [Mark.over c, Mark.under c])) (hS : X.HasSkeleton)
    (σ : ℕ → Bool) : ∃ f e, Numbers f σ X e := by
  have hn : ∀ c ∈ names X, c ∈ L := fun c hc => by
    rcases hc with hc | hc <;> obtain ⟨k, hk, h⟩ := List.mem_flatMap.1 (hX.subset hc) <;>
      rcases List.mem_pair.1 h with h | h <;> cases h <;> exact hk
  have hm : ∀ l, (X.relabel L.idxOf l).marks = X.marks.map (Mark.map L.idxOf) := fun l =>
    marks_mapMarks _ X
  refine ⟨L.idxOf, X.relabel L.idxOf (L.map σ), ⟨?_, ?_⟩, rfl,
    fun a ha b hb h => (List.idxOf_inj (hn a ha)).1 h, fun c hc => ?_⟩
  · rw [Diagram.relabel, strandEnds_reword]
    exact hS
  · have hr : L.map L.idxOf = List.range L.length := List.ext_getElem (by simp) fun i h _ => by
      rw [List.length_map] at h
      simp [hL.idxOf_getElem]
    rw [hm]
    refine ((hX.map _).filter _).trans (.of_eq ?_)
    show _ = (List.range (L.map σ).length).flatMap _
    rw [List.length_map, ← hr, List.flatMap_map, List.map_flatMap]
    exact List.filter_eq_self.2 fun x hx => by
      obtain ⟨c, -, h⟩ := List.mem_flatMap.1 hx
      rcases List.mem_pair.1 h with rfl | rfl <;> rfl
  · have := List.idxOf_lt_length_of_mem (hn c hc)
    show (L.map σ).getD _ true = _
    simp [this]

/-- The numbers of the crossings. -/
def crossings (W : List (SimpleTangle I ℕ × ℕ)) : List ℕ :=
  (signs W).map Prod.fst

/-- The crossings have different numbers. -/
theorem nodup_crossings (h : (W.map Prod.snd).Nodup) : (crossings W).Nodup := by
  refine h.sublist ?_
  unfold crossings
  clear h
  induction W with
  | nil => exact .refl _
  | cons l W ih =>
    obtain ⟨⟨p, v | x | x | x, q⟩, j⟩ := l
    exacts [ih.cons _, ih.cons _, ih.cons _, ih.cons_cons _]

/-- A crossing is not a minimum. -/
theorem notMem_minima (hn : (W.map Prod.snd).Nodup) {a : ℕ × Bool} (ha : a ∈ signs W) :
    a.1 ∉ minima W := fun h => by
  obtain ⟨l, hl, e⟩ := List.mem_filterMap.1 ha
  obtain ⟨l', hl', e'⟩ := List.mem_filterMap.1 h
  obtain ⟨⟨p, v | x | x | x, q⟩, j⟩ := l <;> cases e
  obtain ⟨⟨p', v | x' | x' | x', q'⟩, j'⟩ := l' <;> cases e'
  cases List.inj_on_of_nodup_map hn hl hl' rfl

variable {n : ℕ} {vs : List Bool} {c : List I} {s : List (TangleEnd I)} {σ : ℕ → Bool}
  {D : Diagram Bool}

/-- The marks that are left when those at the minima are erased. -/
theorem marks_without_minima (h : Marked n vs c s σ W D) (hW : Fits (start s) W) :
    (without (minima W) D).marks.Perm
      ((crossings W).flatMap fun c => [Mark.over c, Mark.under c]) := by
  rw [marks_without]
  refine ((marks_perm_of_links h.links hW).filter _).trans ?_
  have key : ∀ V ⊆ W, (((V.flatMap coloured).map Prod.fst).filter fun x => decide
      (∀ c ∈ minima W, x.chord ≠ some c)).Perm
        ((crossings V).flatMap fun c => [Mark.over c, Mark.under c]) := by
    intro V hV
    induction V with
    | nil => exact .refl _
    | cons l V ih =>
      obtain ⟨hl, hV'⟩ := List.cons_subset.1 hV
      rw [List.flatMap_cons, List.map_append, List.filter_append]
      obtain ⟨⟨p, v | x | x | ⟨x, y, o⟩, q⟩, j⟩ := l
      · exact ih hV'
      · exact ih hV'
      · have hj : j ∈ minima W := List.mem_filterMap.2 ⟨_, hl, rfl⟩
        rw [List.filter_eq_nil_iff.2 fun y hy => ?_]
        · exact ih hV'
        · cases List.mem_singleton.1 hy
          exact fun h => of_decide_eq_true h j hj rfl
      · have hj : j ∉ minima W :=
          notMem_minima h.nodup (a := (j, _)) (List.mem_filterMap.2 ⟨_, hl, rfl⟩)
        rw [List.filter_eq_self.2 fun z hz => ?_]
        · refine List.Perm.append (l₂ := [Mark.over j, Mark.under j]) ?_ (ih hV')
          cases o
          exacts [.swap .., .refl _]
        · refine decide_eq_true fun c hc e => hj ?_
          rcases List.mem_pair.1 hz with rfl | rfl <;> rw [chord_pieceMark] at e <;> cases e <;>
            exact hc
  exact key W (List.Subset.refl _)

end WFoamB.SKTG.Sliced
