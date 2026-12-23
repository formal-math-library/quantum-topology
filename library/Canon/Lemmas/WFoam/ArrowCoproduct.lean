import Canon.Lemmas.WFoam.ArrowRestrict
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The coproduct of arrow diagrams on formal combinations

The coproduct of an arrow diagram `D` is the sum, over the sets `S` of its arrows, of the
tensor product of `D` with only the arrows of `S` kept and `D` with the arrows of `S`
removed. This file defines its part with `p` arrows in the first factor on the formal
combinations of diagrams, with values in the tensor square of the space of arrow diagrams
(`WFoamB.ArrowSpace.splitLin`), and shows that it commutes with the action of the wiring
diagrams (`WFoamB.ArrowSpace.splitLin_rewireLin`).
-/

namespace WFoamB

open Diagram TensorProduct

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The term of the coproduct of the arrow diagram `d` for the set `S` of its arrows: the class
of `d` with only the arrows of `S` kept, tensor the class of `d` with the arrows of `S`
removed. -/
noncomputable def splitTerm (d : Diagram Unit) (S : Finset ℕ) : Raw K o ⊗[K] Raw K o :=
  of K o (d.removeChords ((List.range d.chords.length).filter fun c => c ∉ S)) ⊗ₜ[K]
    of K o (d.removeChords ((List.range d.chords.length).filter fun c => c ∈ S))

/-- The part of the coproduct with `p` arrows in the first factor, on formal combinations of
arrow diagrams, with values in the tensor square of the space of arrow diagrams: a valid
diagram `d` is sent to the sum of its terms over the sets of `p` of its arrows, and a diagram
that is not valid to zero. -/
noncomputable def splitLin (p : ℕ) : (Diagram Unit →₀ K) →ₗ[K] Raw K o ⊗[K] Raw K o :=
  Finsupp.linearCombination K fun d =>
    if d.Valid then ∑ S ∈ (Finset.range d.chords.length).powersetCard p, splitTerm K o d S
    else 0

/-- The part of the coproduct with `p` arrows in the first factor sends `c` times a valid diagram to
`c` times the sum of its terms over the sets of `p` of its arrows, and `c` times a diagram that is
not valid to zero. -/
theorem splitLin_single (p : ℕ) (d : Diagram Unit) (c : K) :
    splitLin K o p (Finsupp.single d c) = c •
      if d.Valid then ∑ S ∈ (Finset.range d.chords.length).powersetCard p, splitTerm K o d S
      else 0 := by
  unfold splitLin
  rw [Finsupp.linearCombination_single]

/-- The coproduct of a valid diagram. -/
theorem splitLin_single_of_valid (p : ℕ) {d : Diagram Unit} (hd : d.Valid) :
    splitLin K o p (Finsupp.single d 1) =
      ∑ S ∈ (Finset.range d.chords.length).powersetCard p, splitTerm K o d S := by
  rw [splitLin_single, if_pos hd, one_smul]

/-- The formal combination with one term. -/
theorem formalSum_singleton (t : ℤ × Diagram Unit) :
    ArrowRel.formalSum K [t] = Finsupp.single t.2 (t.1 : K) := by
  simp [ArrowRel.formalSum]

/-- The formal combination of a list with one more term. -/
theorem formalSum_cons (t : ℤ × Diagram Unit) (ts : List (ℤ × Diagram Unit)) :
    ArrowRel.formalSum K (t :: ts) =
      Finsupp.single t.2 (t.1 : K) + ArrowRel.formalSum K ts := by
  simp [ArrowRel.formalSum]

/-- The action of a wiring diagram on the class of a valid diagram. -/
theorem rewire_of {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out)
    {d : Diagram Unit} (hd : d.Valid) :
    rewire K o W (of K o d) = of K o (Diagram.rewire W d) := by
  unfold of
  rw [rewire_mk]
  unfold rewireLin
  rw [Finsupp.linearCombination_single, one_smul]
  unfold guard
  rw [if_pos hd, if_pos (fun t ht => by rw [List.mem_singleton.1 ht]; exact hd.rewire W),
    formalSum_singleton, Int.cast_one]

/-- The coproduct commutes with the action of a wiring diagram. -/
theorem splitLin_rewireLin (p : ℕ) {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) (x : Diagram Unit →₀ K) :
    splitLin K o p (rewireLin K W x) =
      TensorProduct.map (rewire K o W) (rewire K o W) (splitLin K o p x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | single d c =>
    have h1 : rewireLin K W (Finsupp.single d c) =
        c • ArrowRel.formalSum K (guard d [(1, Diagram.rewire W d)]) := by
      unfold rewireLin
      rw [Finsupp.linearCombination_single]
    rw [h1, map_smul, splitLin_single, map_smul]
    congr 1
    unfold guard
    by_cases hd : d.Valid
    · rw [if_pos hd, if_pos (fun t ht => by rw [List.mem_singleton.1 ht]; exact hd.rewire W),
        formalSum_singleton, Int.cast_one, splitLin_single_of_valid K o p (hd.rewire W),
        if_pos hd, map_sum, chords_rewire]
      refine Finset.sum_congr rfl fun S _ => ?_
      unfold splitTerm
      rw [TensorProduct.map_tmul, rewire_of K o W (ArrowFlow.valid_removeChords hd _),
        rewire_of K o W (ArrowFlow.valid_removeChords hd _), of_rewire_removeChords o W hd,
        of_rewire_removeChords o W hd, chords_rewire]
    · rw [if_neg hd, if_neg hd, ArrowFlow.formalSum_nil, map_zero, map_zero]

end ArrowSpace

end WFoamB
