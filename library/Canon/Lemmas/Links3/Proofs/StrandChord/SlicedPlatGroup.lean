import Canon.Lemmas.StrandChord.BraidRepSymbol
import Canon.Lemmas.StrandChord.SlicedPlat.Pair
import Canon.Published3.ChordDiagram.StrandGroup

/-!
# The group and the associators of the braid representation

The proof that an associator gives a knot invariant works in a group of chord diagrams and
permutations, with the elements `assoc` and `rPair` of a pair of neighbouring strands.  The group is
the official `Published3.StrandGroup`, and the elements are the official associator `Φ_i` of the
pair and the official `R_(i,i+1)`.  The proof also allows places without a pair, where both elements
are `1`.

## Main results

* `Published3.Links.strands_eq_strandGroup`
* `Published3.Links.assoc_eq_blockAssociator`
* `Published3.Links.rPair_eq_rMatrix`
-/

namespace Published3.Links

open StrandChord StrandChord.SlicedPlat

/-- **The group of chord diagrams and permutations** of the proofs is the official one. -/
theorem strands_eq_strandGroup (R : Type*) [CommRing R] (N : ℕ) :
    Strands R N = StrandGroup R (Fin N) :=
  rfl

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The associator of a pair** of neighbouring strands is the official `Φ_i`; where there is no
pair it is `1`. -/
theorem assoc_eq_blockAssociator {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ)
    (N i : ℕ) : assoc h N i = if hi : i < N - 1 then blockAssociator h.unit N ⟨i, hi⟩ else 1 := by
  split_ifs with hi
  · rfl
  · exact Units.ext (h.pull_eq_one (BraidRep.cab N i) 2 fun c hc => by
      unfold BraidRep.cab at hc
      split_ifs at hc <;> first | omega | simp at hc)

/-- **The crossing element of a pair** of neighbouring strands is the official `R_(i,i+1)`; where
there is no pair it is `1`. -/
theorem rPair_eq_rMatrix (N i : ℕ) : rPair N i = if hi : i < N - 1 then
    CompletedChordAlgebra.rMatrix R (⟨i, by omega⟩ : Fin N) ⟨i + 1, by omega⟩ else 1 := by
  split_ifs with hi
  · exact BraidRep.pullU_pair_rMatrix R N ⟨i, hi⟩
  · exact pullU_rMatrix_eq_one (BraidRep.pair N i) 1 fun c hc => by
      unfold BraidRep.pair at hc
      split_ifs at hc <;> first | omega | simp at hc

end Published3.Links
