/-
The degree of the Schur functions in a homogeneous symmetric function.
-/
import Canon.Lemmas.SymmetricFunction.PowerSumBasis

/-!
# The diagrams in a homogeneous symmetric function

In the basis of Schur functions a homogeneous function of degree `d` has coefficients only at the
diagrams with `d` cells, over any commutative ring.

## Main results

* `SkeinStructure.Macdonald.card_eq_of_repr_ne_zero`
-/

noncomputable section

open MvPolynomial SymmetricFunction

namespace SkeinStructure.Macdonald

variable {K : Type*} [CommRing K]

/-- The diagrams in a homogeneous symmetric function have its degree. -/
theorem card_eq_of_repr_ne_zero {f : MvPolynomial ℕ K} {d : ℕ}
    (hf : IsWeightedHomogeneous partWeight f d) {a : YoungDiagram}
    (h : (schurBasis K).repr f a ≠ 0) : a.card = d := by
  classical
  set c := (schurBasis K).repr f with hc
  have key : Finsupp.linearCombination K (schurBasis K) (c.filter fun a => a.card = d) = f := by
    conv_rhs => rw [← hf.weightedHomogeneousComponent_same,
      ← (schurBasis K).linearCombination_repr f]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, ← hc, Finsupp.sum,
      Finsupp.sum, map_sum, Finsupp.support_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, schurBasis_apply]
    split_ifs with hb
    · rw [Finsupp.filter_apply_pos (fun a : YoungDiagram => a.card = d) _ hb,
        ← hb, (isWeightedHomogeneous_schur K b).weightedHomogeneousComponent_same]
    · rw [(isWeightedHomogeneous_schur K b).weightedHomogeneousComponent_ne d (Ne.symm hb),
        smul_zero]
  by_contra ha
  refine h ?_
  rw [hc, ← key, Module.Basis.repr_linearCombination,
    Finsupp.filter_apply_neg (fun a : YoungDiagram => a.card = d) _ ha]

end SkeinStructure.Macdonald
