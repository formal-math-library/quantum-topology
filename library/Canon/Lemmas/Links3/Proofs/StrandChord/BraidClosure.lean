import Canon.Lemmas.Jacobi.ChordSubstitution.BraidClosure
import Canon.Lemmas.Links3.StrandChord.Closure

/-!
# Closing strands to a circle

The proofs on substitutions for chords close a series of chord diagrams on `n` strands along a
permutation, started at some strand, and read the result as a series of Jacobi diagrams on a circle.
This is the part on one loop of the official closure, whose values are series of chord diagrams on
loops, read in the same way.

## Main results

* `Published3.Links.BraidClosure.component_braidClosure`: the closure along a permutation.
* `Published3.Links.BraidClosure.component_closedOfStrand`: the closure of one strand.
-/

open Jacobi ChordDiagram StrandChord Published3.strandClosure GradedCompletion

namespace Published3.Links.BraidClosure

variable {n : ℕ}

/-- A permutation whose closed curve through one strand runs through all of them has one loop. -/
theorem card_leftmost {s : Equiv.Perm (Fin n)} {x₀ : Fin n}
    (h : ∀ a, a ∈ List.iterate (⇑s⁻¹) x₀ n) : (leftmost s).card = 1 := by
  have hc : ∀ a, s.SameCycle x₀ a := fun a => by
    obtain ⟨m, -, rfl⟩ := List.mem_iterate.1 (h a)
    exact Equiv.Perm.sameCycle_inv.1 ⟨m, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩
  have : Subsingleton (Fin (leftmost s).card) := ⟨fun c c' =>
    (existsUnique_sameCycle s x₀).unique (hc _).symm (hc _).symm⟩
  exact le_antisymm (Fin.subsingleton_iff_le_one.1 this) (loop s x₀).pos

variable (k : Type*) [Field k] [CharZero k]

/-- **The closure along a permutation** is the part on one loop of the official closure: it vanishes
unless the permutation is one cycle through all strands. -/
theorem component_braidClosure (s : Equiv.Perm (Fin n)) (x₀ : Fin n)
    (x : CompletedChordAlgebra k (Fin n)) (d : ℕ) :
    component _ d (braidClosure k s x₀ x) = ofChordSpace k
      ((DirectSum.component k ℕ (fun l => Space.Completed k l) 1
        (strandClosure k n (crossedProduct.pair k x s))).term d) := by
  rw [Jacobi.component_braidClosure]
  refine congrArg (ofChordSpace k) ?_
  by_cases h : (leftmost s).card = 1
  · exact (component_one_strandClosure_pair s k h x₀ x d).symm
  · rw [ChordAlgebra.closurePerm, ChordAlgebra.closure_eq_zero, strandClosure_pair]
    · rw [DirectSum.component.of, dif_neg h]
      rfl
    · exact fun ho => h (card_leftmost (x₀ := x₀) (by simpa using ho))

/-- **The closure of one strand** is the official closure of the strand. -/
theorem component_closedOfStrand (y : CompletedChordAlgebra k (Fin 1)) (d : ℕ) :
    component _ d (closedOfStrand k y) = ofChordSpace k
      ((DirectSum.component k ℕ (fun l => Space.Completed k l) 1
        (strandClosure k 1 (crossedProduct.pair k y 1))).term d) := by
  rw [← braidClosure_one, component_braidClosure]

end Published3.Links.BraidClosure
