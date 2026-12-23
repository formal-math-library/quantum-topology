/-
Lists of fields of one letter in front of other variables.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphFront

/-!
# Fields of one letter in front of other variables

The states of the pieces are evaluated on fields of one letter on the seam followed by the outer
variables.

## Main definitions

* `QuantisationTheory.BVBFV.frontList`: the variables.

## Main results

* `QuantisationTheory.BVBFV.boundaryCount_frontList`
* `QuantisationTheory.BVBFV.isFront_frontList`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (G : GaugeData n M N) {k : ℕ}

/-- Fields `β` of the letter `inA`, the components `i` and the degrees `q`, then the
variables `a`. -/
def frontList (inA : Bool) (i : Fin k → ι) (a : List (G.variables ι).Point) (q : Fin k → ℕ)
    (β : ∀ r, sideForms n N (bif inA then G.aPart else G.aPartᶜ) (q r)) :
    List (G.variables ι).Point :=
  List.ofFn (fun r => ⟨Sum.inr (inA, ⟨[i r], List.cons_ne_nil _ _⟩, q r), β r⟩) ++ a

variable {G} (inA : Bool) (i : Fin k → ι) (a : List (G.variables ι).Point) (q : Fin k → ℕ)
  (β : ∀ r, sideForms n N (bif inA then G.aPart else G.aPartᶜ) (q r))

/-- The list with zero fields of degree zero in front. -/
abbrev frontRef : List (G.variables ι).Point :=
  frontList G inA i a (fun _ => 0) 0

/-- The length of the list. -/
theorem length_frontList : (frontList G inA i a q β).length = k + a.length := by
  simp [frontList]

/-- The variable at a position in front. -/
theorem get_frontList_front (p : Fin (frontList G inA i a q β).length) (r : Fin k)
    (hp : (p : ℕ) = r) : (frontList G inA i a q β).get p =
      ⟨Sum.inr (inA, ⟨[i r], List.cons_ne_nil _ _⟩, q r), β r⟩ := by
  obtain ⟨p, h⟩ := p
  obtain rfl : p = (r : ℕ) := hp
  exact (List.getElem_append_left (by simp)).trans (List.getElem_ofFn (by simp))

/-- The variable at a later position. -/
theorem get_frontList_behind (p : Fin (frontList G inA i a q β).length) (j : Fin a.length)
    (hp : (p : ℕ) = k + j) : (frontList G inA i a q β).get p = a.get j := by
  obtain ⟨p, h⟩ := p
  obtain rfl : p = k + (j : ℕ) := hp
  exact (List.getElem_append_right (by simp)).trans (by simp)

/-- The positions of the boundary vertices. -/
theorem map_val_boundaryPositions_frontList :
    (boundaryPositions G (frontList G inA i a q β)).map Fin.val =
      List.range k ++ (boundaryPositions G a).map fun p : Fin a.length => k + (p : ℕ) := by
  have e : List.finRange (frontList G inA i a q β).length =
      ((List.finRange k).map (Fin.castAdd a.length) ++
        (List.finRange a.length).map (Fin.natAdd k)).map
          (Fin.cast (length_frontList inA i a q β).symm) := by
    refine List.ext_getElem (by simp [length_frontList]) fun j h₁ h₂ => Fin.ext ?_
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_append, List.length_map,
      List.length_finRange, Fin.val_cast]
    split_ifs with h
    · simp
    · simp only [Fin.val_natAdd, Fin.val_cast]
      omega
  rw [boundaryPositions, e, List.filter_map, List.filter_append, List.map_map, List.map_append]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [List.filter_eq_self.2, List.map_map, ← List.map_coe_finRange_eq_range]
    · rfl
    · intro z hz
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hz
      simp only [Function.comp_apply]
      rw [get_frontList_front inA i a q β _ r rfl]
      rfl
  · rw [List.filter_map, List.map_map, boundaryPositions]
    refine congrArg₂ List.map rfl (List.filter_congr fun j _ => ?_)
    simp only [Function.comp_apply]
    rw [get_frontList_behind inA i a q β _ j rfl]

/-- The fields in front are boundary vertices before those of the other variables. -/
theorem boundaryCount_frontList :
    boundaryCount G (frontList G inA i a q β) = k + boundaryCount G a := by
  have h := congrArg List.length (map_val_boundaryPositions_frontList inA i a q β)
  simpa [boundaryCount] using h

/-- The positions of the first boundary vertices. -/
theorem get_boundaryPositions_frontList (b : Fin (boundaryCount G (frontList G inA i a q β)))
    (hb : (b : ℕ) < k) :
    ((boundaryPositions G (frontList G inA i a q β)).get b : ℕ) = b := by
  have h := List.getElem_of_eq (map_val_boundaryPositions_frontList inA i a q β) (i := (b : ℕ))
    (by simp only [List.length_map]; exact b.2)
  simp only [List.getElem_map] at h
  rw [List.getElem_append_left (by simpa using hb), List.getElem_range] at h
  exact h

/-- **The fields are in front.** -/
theorem isFront_frontList : IsFront (frontList G inA i a q β) k inA where
  le := by rw [boundaryCount_frontList]; omega
  position b hb := get_boundaryPositions_frontList inA i a q β b hb
  block b hb := ⟨i ⟨b, hb⟩, by
    rw [blockAt, get_frontList_front inA i a q β _ ⟨b, hb⟩
      (get_boundaryPositions_frontList inA i a q β b hb)]
    rfl⟩

end QuantisationTheory.BVBFV
