/-
The quantum trace on the comodules of words of `O_q(SL_n)`.
-/
import Canon.Lemmas.Hecke.PivotTrace
import Canon.Lemmas.KazhdanWenzl.WordComodule
import Canon.VerlindeSL.Category

/-!
# The quantum trace on the comodules of words

The pivot character of `O_q(SL_n)` acts diagonally on the comodule of the words of length `m` in
`n` letters: the basis vector of a word is multiplied by the product of the weights
`q ^ (n - 1 - 2 i)` of its letters `i` (`VerlindeSL.pivotMap_wordComodule_single`). So the
quantum trace of the action of an element of the Hecke algebra on this comodule is its pivot
trace `HeckeAlgebraB.TensorRep.pivotTrace`, the weighted trace on words for these weights
(`VerlindeSL.quantumTraceB_heckeEnd`); this holds for every `q`, roots of unity included.
-/

open QuantumGroup HeckeAlgebraB

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- The pivot character on a monomial: the product of the weights of the letters if the two
words agree, and zero otherwise. -/
theorem pivot_mono {m : ℕ} (I J : Fin m → Fin n) :
    pivot q n (OqSL.mono q n I J) = if I = J then ∏ u, pivotWeight q n (J u) else 0 := by
  rw [OqSL.mono_eq_prod, map_list_prod, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply, pivot_x]
  by_cases h : I = J
  · subst h
    simp
  · rw [if_neg h]
    obtain ⟨u, hu⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ u) (if_neg hu)

/-- The pivot acts on the basis vector of a word by the product of the weights of its
letters. -/
theorem pivotMap_wordComodule_single {m : ℕ} (J : Fin m → Fin n) :
    pivotMap (OqSL.wordComodule q n m) (Finsupp.single J 1) =
      (∏ u, pivotWeight q n (J u)) • Finsupp.single J (1 : ℂ) := by
  change (TensorProduct.rid ℂ _) ((pivot q n).toLinearMap.lTensor _
    (OqSL.wordCoact q n m (Finsupp.single J 1))) = _
  rw [OqSL.wordCoact_single, map_sum, map_sum]
  simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.rid_tmul, pivot_mono]
  rw [Finset.sum_eq_single J]
  · rw [if_pos rfl]
  · intro I _ hI
    rw [if_neg hI, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ J) h

/-- **The quantum trace on words is the pivot trace.** The quantum trace of the action of an
element of the Hecke algebra on the comodule of the words of length `m` in `n` letters is its
pivot trace: its weighted trace on words for the weights `q ^ (n - 1 - 2 i)` of the pivot. -/
theorem quantumTraceB_heckeEnd (m : ℕ)
    (x : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) :
    quantumTraceB (OqSL.wordComodule q n m) (OqSL.heckeEnd q n m x) =
      TensorRep.pivotTrace n ((q : ℂ) ^ 2) (q : ℂ) (sq (q : ℂ)).symm m x := by
  classical
  rw [quantumTrace_apply, pivotMap_comp, OqSL.toLinearMap_heckeEnd,
    LinearMap.trace_eq_matrix_trace ℂ (Finsupp.basisSingleOne (ι := Fin m → Fin n) (R := ℂ)),
    Matrix.trace, TensorRep.pivotTrace_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Finsupp.basisSingleOne_repr,
    LinearEquiv.refl_apply, Finsupp.coe_basisSingleOne, LinearMap.comp_apply,
    pivotMap_wordComodule_single, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rfl

end VerlindeSL
