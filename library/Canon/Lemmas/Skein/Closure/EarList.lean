import Canon.Lemmas.Skein.Closure.EarWord
import Canon.Lemmas.QuantumTrace.TrianglePresentation

/-!
# The word of an ear of a closure pattern

The strands which meet the ear `x = (b, j)` of a closure pattern are the strand `j` of the ear
itself, which turns at the corner `1` of the triangle, and the strands `i` with `j < i`, which
run through the ear at the corner `2`.  Listed from the lowest strand upwards and read in the
opposite order, their corner generators form the word of the ear: the generator of the strand
`j` followed by the generators of the later strands in increasing order, whose states are listed
by `Surface.ClosurePattern.earTail`.

## Main results

* `List.reverse_ofFn_sub_eq_cons_filterMap`: the values of a function on `Fin N` at the indices
  `N - 1, …, j`, read backwards, are the value at `j` followed by the values at the later
  indices in increasing order.
* `Surface.ClosurePattern.earGen`: the corner generator of a strand in an ear.
* `Surface.ClosurePattern.wordProd_earGen`: the product along the word of an ear is the
  generator of the strand of the ear times the product of the generators of the later strands.
-/

universe u t

/-- The values of `f` at `N - 1, N - 2, …, j`, listed and reversed, are `f j` followed by the
values of `f` at the indices after `j`, in increasing order. -/
theorem List.reverse_ofFn_sub_eq_cons_filterMap {α : Type*} {N : ℕ} (j : Fin N) (f : Fin N → α) :
    (List.ofFn fun k : Fin (N - j) => f ⟨N - 1 - k, by omega⟩).reverse =
      f j :: (List.finRange N).filterMap fun i => if j < i then some (f i) else none := by
  have hfm : ∀ l : List (Fin N),
      (l.filterMap fun i => if j < i then some (f i) else none) =
        (l.filter fun i => decide (j < i)).map f := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases h : j < a <;> simp [h, ih]
  have hidx : (List.ofFn fun k : Fin (N - j) => (⟨N - 1 - k, by omega⟩ : Fin N)).reverse =
      j :: (List.finRange N).filter fun i => decide (j < i) := by
    refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ ?_ fun a => ?_
    · rw [List.pairwise_reverse, List.pairwise_ofFn]
      intro k k' hkk'
      have h1 := k.2
      have h2 := k'.2
      have h3 : (k : ℕ) < k' := hkk'
      exact Fin.lt_def.2 (by change N - 1 - (k' : ℕ) < N - 1 - (k : ℕ); omega)
    · rw [List.pairwise_cons]
      exact ⟨fun a ha => by simpa using (List.mem_filter.1 ha).2,
        (List.pairwise_lt_finRange N).filter _⟩
    · rw [List.mem_reverse, List.mem_ofFn, List.mem_cons, List.mem_filter]
      constructor
      · rintro ⟨k, rfl⟩
        have h1 := k.2
        have h2 := j.2
        by_cases h : (⟨N - 1 - k, by omega⟩ : Fin N) = j
        · exact Or.inl h
        · refine Or.inr ⟨List.mem_finRange _, ?_⟩
          have h3 : (j : ℕ) ≠ N - 1 - k := fun h' => h (Fin.ext h'.symm)
          simpa using Fin.lt_def.2 (show (j : ℕ) < N - 1 - k by omega)
      · intro h
        have hja : (j : ℕ) ≤ a := by
          rcases h with rfl | ⟨-, h⟩
          · exact le_rfl
          · exact (Fin.lt_def.1 (by simpa using h)).le
        have h1 := a.2
        exact ⟨⟨N - 1 - a, by omega⟩, Fin.ext (by change N - 1 - (N - 1 - (a : ℕ)) = a; omega)⟩
  rw [hfm, ← List.map_cons, ← hidx, List.map_reverse, List.map_ofFn]
  rfl

namespace Surface.ClosurePattern

open Skein

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)

/-- The corner generator of the strand `i` in the ear `x`, for the states `κ` on the wall: the
strand of the ear itself turns at the corner `1`, from the base to the final side; a later
strand runs at the corner `2`, from the spine to the base. -/
def earGen (κ : P.Crossing → ℤˣ) (x : P.End) (i : Fin (P.num x.1)) : TriangleGen :=
  if hi : x.2 < i then (2, κ (Sum.inr (Sum.inl ⟨x, ⟨i, hi⟩⟩)), P.baseState κ x i)
  else (1, P.baseState κ x x.2, κ (Sum.inr (Sum.inr (P.pair x))))

/-- The word of the strands of an ear, the lowest strand `num - 1` first in the list and the
list reversed, is the argument of the ear forms. -/
theorem wordProd_earGen (R : Type*) [CommRing R] (r : Rˣ) (κ : P.Crossing → ℤˣ) (x : P.End) :
    TriangleAlgebra.wordProd R r (List.ofFn fun k : Fin (P.num x.1 - x.2) =>
        P.earGen κ x ⟨P.num x.1 - 1 - k, by omega⟩).reverse =
      TriangleAlgebra.gen R r (1, P.baseState κ x x.2, κ (Sum.inr (Sum.inr (P.pair x)))) *
        ((P.earTail κ x).map fun p => TriangleAlgebra.gen R r (2, p.1, p.2)).prod := by
  rw [List.reverse_ofFn_sub_eq_cons_filterMap x.2 (P.earGen κ x), TriangleAlgebra.wordProd_cons]
  congr 1
  · rw [earGen, dif_neg (lt_irrefl _)]
  · rw [TriangleAlgebra.wordProd, earTail, List.map_filterMap, List.map_filterMap]
    congr 2
    funext i
    by_cases hi : x.2 < i
    · rw [if_pos hi, dif_pos hi, earGen, dif_pos hi]
      rfl
    · rw [if_neg hi, dif_neg hi]
      rfl

end Surface.ClosurePattern
