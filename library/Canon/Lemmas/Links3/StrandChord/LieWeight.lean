/-
Values of the weight system of a Lie algebra on chord diagrams on strands.
-/
import Canon.Published3.StrandChord.LieWeight

/-!
# Values of the weight system of a Lie algebra on strands

* `Published3.strandLieWeight_of`: the value at the class of a diagram is its state sum.
* `Published3.strandLieWeight_chord`: the value at a single chord is the Casimir tensor placed on
  the two strands of the chord. -/

namespace Published3

open StrandChord
open scoped TensorProduct

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {B : LinearMap.BilinForm K L} {hB : B.lieInvariant L}
  {b : Module.Basis κ K L} {hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The value of the weight system at the class of a diagram is the state sum of the diagram. -/
theorem strandLieWeight_of (D : Diagram ι) :
    strandLieWeight B hB b hb ι (ChordAlgebra.of K ι D) = strandLieWeight.value b D :=
  ChordAlgebra.lift_of K _ _ D

/-- The value of the weight system at a chord from the strand `i` to the strand `j` is the Casimir
tensor on these two strands. -/
theorem strandLieWeight_chord (i j : ι) :
    strandLieWeight B hB b hb ι (ChordAlgebra.of K ι (Diagram.chord i j)) =
      ∑ k, PiTensorProduct.singleAlgHom i (UniversalEnvelopingAlgebra.ι K (b k)) *
        PiTensorProduct.singleAlgHom j (UniversalEnvelopingAlgebra.ι K (b k)) := by
  have hij : (i, 0) ≠ (j, 1) := fun h => by simpa using congrArg Prod.snd h
  have hv := Raw.isValid_singleton (ι := ι) hij
  rw [strandLieWeight_of, strandLieWeight.value_eq_stateSum, Diagram.chord,
    strandLieWeight.stateSum_ofRaw _ hv (n := fun _ => 2) fun p hp => ?_,
    ← insert_empty_eq, strandLieWeight.stateSum_insert _ hv (Finset.notMem_empty _)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [strandLieWeight.stateSum_empty, strandLieWeight.word, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
    congr 1
    funext x
    simp only [strandLieWeight.put, Pi.mul_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_apply,
      List.range_succ, List.range_zero, List.nil_append, List.singleton_append, List.reverse_cons,
      List.reverse_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Sym2.mem_iff, Prod.mk.injEq, one_ne_zero, zero_ne_one, and_false, and_true, false_or,
      or_false, Pi.one_apply]
    by_cases h1 : x = i <;> by_cases h2 : x = j <;> simp [h1, h2]
  · rw [Raw.points_singleton, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp

end Published3
