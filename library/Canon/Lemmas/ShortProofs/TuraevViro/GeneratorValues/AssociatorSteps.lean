/-
The steps along the two words that differ by the slide of a branch.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorTransport
import Canon.Lemmas.StringNet.EdgeErase

/-!
# Steps along slid words

A decomposition has a triangle with the sides `L'`, `P`, `Q` and a 2-cell that runs from `L`
through the branches `a`, `r` and `c`.  With `L` or `Q` erased the merged 2-cell runs through the
same branches, and the steps along it are read off from the lists of sides.

## Main results

* `iterate_eq_of_list_eq`: steps from a list of sides.
* `TreeShape.branch_steps`: the segments of the three branches.
* `EraseCompatible.iterate_new_eq`: the list of sides of the merged 2-cell.
-/

universe v u t

open StringNet

namespace ShortProofs.TuraevViroExtended

variable {ι : Type t} {σ s : ι → ι}

/-- Two successors that run through the same list from two points agree along it. -/
theorem iterate_eq_of_list_eq {x y : ι} {N : ℕ}
    (h : List.iterate σ x N = List.iterate s y N) {m : ℕ} (hm : m < N) : σ^[m] x = s^[m] y := by
  have := List.getElem_of_eq h (i := m) (by simpa using hm)
  simpa using this

namespace TreeShape

/-- A branch and the darts after it, for two successors that agree along them. -/
theorem branch_steps (a : TreeShape) {n : ℕ} {x y : ι}
    (h : ∀ m < a.len (n + 1), σ^[m] x = s^[m] y) :
    (∀ m < a.len 0, σ^[m] x = s^[m] y) ∧ a.last σ x = a.last s y ∧
      ∀ m < n, σ^[m] (σ (a.last σ x)) = s^[m] (s (a.last s y)) := by
  have hN := a.len_eq_add (n + 1)
  have hs : ∀ m < n + 1, σ^[m] (a.last σ x) = s^[m] (a.last s y) := fun m hm => by
    have := h (a.len m) (by rw [a.len_eq_add m]; omega)
    rwa [a.iterate_len σ, a.iterate_len s] at this
  exact ⟨fun m hm => h m (by omega), hs 0 (by omega), fun m hm => hs (m + 1) (by omega)⟩

/-- A branch and the darts after it, as a list. -/
theorem iterate_branch (a : TreeShape) (n : ℕ) (x : ι) :
    List.iterate s x (a.len (n + 1)) = List.iterate s x (a.len 0) ++
      a.last s x :: List.iterate s (s (a.last s x)) n := by
  rw [a.len_eq_add (n + 1), List.iterate_add, a.iterate_len s 0]
  rfl

end TreeShape

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {i : D' → D}
  {d : D} {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The sides of the merged 2-cell, along a successor that follows them. -/
theorem EraseCompatible.iterate_new_eq (hc : EraseCompatible M M' i d o o' base base') (f' : F')
    (hx : i (base' f') = (M.rot⁻¹ * M.flip) d) {σ : D → D}
    (hσ : ∀ x, σ (i x) = i ((M'.rot⁻¹ * M'.flip) x)) {N : ℕ}
    (hN : ((walk M d).tail ++ (walk M (M.flip d)).tail).length = N) :
    List.iterate σ ((M.rot⁻¹ * M.flip) d) N = (walk M d).tail ++ (walk M (M.flip d)).tail ∧
      σ^[N] ((M.rot⁻¹ * M.flip) d) = (M.rot⁻¹ * M.flip) d := by
  have h := hc.map_walk_new f' hx
  have hs : ∀ (m : ℕ) (x : D'), i ((⇑(M'.rot⁻¹ * M'.flip))^[m] x) = σ^[m] (i x) := fun m x =>
    Function.Semiconj.iterate_right (fun y => (hσ y).symm) m x
  have hp : Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' f') = N := by
    have := congrArg List.length h
    rwa [List.length_map, List.length_iterate, hN] at this
  refine ⟨?_, ?_⟩
  · rw [← h, ← hx]
    refine List.ext_getElem (by rw [List.length_map, List.length_iterate, List.length_iterate, hp])
      fun m hm _ => ?_
    simp only [List.getElem_map, List.getElem_iterate, hs]
  · have := hs N (base' f')
    rw [← hp, Function.iterate_minimalPeriod, hx] at this
    rw [← hp]
    exact this.symm

end ShortProofs.TuraevViroExtended
