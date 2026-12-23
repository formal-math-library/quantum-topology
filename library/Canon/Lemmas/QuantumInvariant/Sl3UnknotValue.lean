/-
The unknot coloured by the vector module of quantum `sl₃`.
-/
import Canon.Lemmas.QuantumInvariant.Sl3Module
import Canon.Lemmas.QuantumInvariant.StateSum
import Canon.Lemmas.QuantumInvariant.UnknotValue
import Canon.Lemmas.QuantumInvariant.VectorModule
import Canon.Lemmas.RootSystem.LongestWords

/-!
# The unknot coloured by the vector module of quantum `sl₃`

The quantum invariant of the unknot with the framing zero, coloured by the vector module of
quantum `sl₃`, is the quantum dimension `v⁻² + 1 + v²` of the module, the quantum integer `[3]`,
where `v = s ^ 3` is the parameter of the quantum group.

## Main results

* `QuantumInvariant.isLinkValue_unknot_typeA_two_vector`: the value of the unknot coloured by
  the vector module of quantum `sl₃`.
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup CartanDatum IsLinkValue

variable {K : Type*} [Field K] (s : Kˣ)

/-- The unknot with the framing `0` coloured by the vector module of quantum `sl₃`, the module of
highest weight the first fundamental weight, has the value `v⁻² + 1 + v²` with `v = s ^ 3`: the
quantum integer `[3]`, the quantum dimension of the module. -/
theorem isLinkValue_unknot_typeA_two_vector (hs : ¬ IsOfFinOrder s) :
    IsLinkValue (typeA 2) s
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ i => if i.val = 0 then 1 else 0)
      (((s ^ (-6 : ℤ) : Kˣ) : K) + 1 + ((s ^ (6 : ℤ) : Kˣ) : K)) := by
  have hs6 : (s : K) ^ 6 ≠ 1 := fun h =>
    hs (isOfFinOrder_iff_pow_eq_one.2 ⟨6, by norm_num, Units.ext (by simpa using h)⟩)
  have hρ : IsHighestWeightSum (typeA 2) s (vectorRep s hs6)
      (fun _ i => if i.val = 0 then 1 else 0) := by
    refine isHighestWeightSum_of_chain_generators s _ (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · rw [vectorRep_E]
      fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [Sl3Vector.E]
    · rw [vectorRep_F]
      fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [Sl3Vector.F]
    · rw [vectorRep_K_single]
      fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [Sl3Vector.K]
  refine ⟨hs, 1, [], fun _ => ReshetikhinTuraev.Component.mk [] 0,
    Braid.isFramedClosure_nil_unknot, 3, vectorRep s hs6, _, hρ, fun _ => ⟨0, rfl⟩, [0, 1, 0],
    isLongestWord_typeA_two, ?_⟩
  rw [braidValue_nil_one, vectorRep_K_neg_twoRho, Fin.sum_univ_three]
  simp

end QuantumInvariant
