import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalRootVector
import Canon.Lemmas.QuantumGroup.PBW.OrderedMonomials
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.RMatrixTerms
import Canon.QuantumGroup.PBW

/-!
# Divided powers of root vectors

The divided power `F_r ^ (m)` of the root vector at the position `r` of a word, in
`Canon.FormalQuantumGroup`, is the official ordered monomial in divided powers whose exponent is
`m` at `r` and `0` at the other positions.

## Main results

* `Published3.Links.DividedRootVector.equiv_dividedRootF`: the comparison.
-/

noncomputable section

namespace Published3.Links.DividedRootVector

open PowerSeries QuantumGroup Canon.FormalQuantumGroup FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {d : I → ℂˣ}

/-- The divided power `F_r ^ (m)` of a root vector is the ordered monomial in divided powers with
the exponent `m` at `r` and `0` elsewhere. -/
theorem equiv_dividedRootF (hd : ∀ i, (d i : ℂ) = C.d i) (hC : C.IsFiniteType) (w : List I)
    (r : Fin w.length) (m : ℕ) :
    equiv C d hd (dividedRootF C.toOther d w r m) =
      UhB.negDividedMonomial ℂ C (halfParameter ℂ) w (Pi.single r m) := by
  have h : equiv C d hd (dividedRootF C.toOther d w r m) =
      dividedPowerB (UhB.q ℂ (halfParameter ℂ) ^ C.d (w.get r))
        (UhB.negRootVector ℂ C (halfParameter ℂ) w r) m := by
    rw [dividedRootF, map_smul, map_pow, equiv_rootVectorF hd hC,
      invFactorial, otherQFactorial_eq, q_eq hd]
    rfl
  refine h.trans (MulOpposite.op_injective (Eq.symm ?_))
  rw [UhB.negDividedMonomial, MulOpposite.op_list_prod, List.map_reverse, List.reverse_reverse,
    List.map_ofFn, OrderedMonomial.prod_ofFn_eq_of_ne _ r fun s hs => ?_]
  · simp
  · simp [Pi.single_eq_of_ne hs, dividedPowerB, qFactorial]

end Published3.Links.DividedRootVector
