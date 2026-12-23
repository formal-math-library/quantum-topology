import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Normalisation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.LaurentTrace

/-!
# The weight traces of the torus pattern

For `p` prime to `r + 1` the difference of the traces of the `p`th power of the torus braid in the
weights `k` and `k + 2` is a power of the variable, with a sign, at the weights `k` and `k + 2`
that are multiples of `r + 1` by a weight of the colour, and zero elsewhere.

## Main results

* `Canon.CableFormula.weightTrace_torusMatrix_pow_sub`
-/

noncomputable section

namespace Canon.CableFormula

open LaurentPolynomial Finset QHolonomicity QHolonomicity.WeightModule TorusKnotJones

/-- The weight trace of a power of the torus braid is the framing factor times its fibre trace. -/
theorem weightTrace_torusMatrix_pow (N n m : ℕ) (ν : ℤ) :
    ((irreducible QHolonomicity.bracketUnit N).power QHolonomicity.bracketUnit (n + 1)).weightTrace
        (torusMatrix QHolonomicity.bracketUnit N n ^ m) ν =
      intLaurentToRatFunc (T (((N : ℤ) ^ 2 - 1) * ((n * m : ℕ) : ℤ)) * fiberTrace N n m ν) := by
  rw [map_mul, intLaurentToRatFunc_T, zpow_mul, zpow_natCast,
    Units.val_pow_eq_pow_val, weightTrace, fiberTrace, map_sum, mul_sum]
  refine sum_congr (filter_congr fun w _ => by rw [wt_power_irreducible]) fun w _ => ?_
  rw [torusMatrix_pow_diag _ _ QHolonomicity.bracketUnit_zpow_inj,
    show QHolonomicity.bracketUnit =
        Units.map intLaurentToRatFunc.toMonoidHom laurentVariable from map_laurentVariable.symm,
    ← colourProd_map, ← map_pow]
  rfl

/-- The weight traces of the torus pattern. -/
theorem weightTrace_torusMatrix_pow_sub {r p : ℕ} (hp : Nat.Coprime p (r + 1)) (N k : ℕ) :
    ((irreducible QHolonomicity.bracketUnit N).power QHolonomicity.bracketUnit (r + 1)).weightTrace
        (torusMatrix QHolonomicity.bracketUnit N r ^ p) k -
      ((irreducible QHolonomicity.bracketUnit N).power QHolonomicity.bracketUnit (r +
          1)).weightTrace
        (torusMatrix QHolonomicity.bracketUnit N r ^ p) (k + 2) =
    intLaurentToRatFunc (∑ i ∈ range N,
      ((if (k : ℤ) = ((r + 1 : ℕ) : ℤ) * summandWeight N i then
          T ((p : ℤ) * summandWeight N i * (((r + 1 : ℕ) : ℤ) * summandWeight N i + 2) -
            (p : ℤ) * ((N : ℤ) ^ 2 - 1))
        else 0) -
       (if (k : ℤ) + 2 = ((r + 1 : ℕ) : ℤ) * summandWeight N i then
          T ((p : ℤ) * summandWeight N i * (((r + 1 : ℕ) : ℤ) * summandWeight N i - 2) -
            (p : ℤ) * ((N : ℤ) ^ 2 - 1))
        else 0))) := by
  rw [weightTrace_torusMatrix_pow, weightTrace_torusMatrix_pow, ← map_sub, ← mul_sub]
  refine congrArg intLaurentToRatFunc (powerSubst_injective r.succ_ne_zero ?_)
  rw [powerSubst_fiberTrace_sub, map_sub, atOne_fiberTrace N r p hp, atOne_fiberTrace N r p hp,
    map_sum]
  have hcount : ∀ μ : ℤ, ∑ j : Fin N with labelWeight N r (fun _ => j) = μ, (1 : ℤ) =
      ∑ i ∈ range N, if μ = ((r + 1 : ℕ) : ℤ) * summandWeight N i then 1 else 0 := fun μ => by
    rw [sum_filter, ← sum_range_reflect, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [summandWeight_reflect j.isLt, labelWeight_const, summandWeight]
    refine if_congr ?_ rfl rfl
    rw [eq_comm (a := μ)]
    push_cast
    ring_nf
  rw [hcount, hcount]
  simp only [← sum_sub_distrib, Int.cast_sum, map_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  set J := summandWeight N i
  simp only [map_sub, apply_ite (powerSubst (r + 1)), map_zero, powerSubst_T]
  split_ifs with h1 h2 h2
  · omega
  · rw [h1]
    simp only [sub_zero, Int.cast_one, map_one, one_mul]
    congr 1
    push_cast
    ring
  · rw [show (k : ℤ) = ((r + 1 : ℕ) : ℤ) * J - 2 by omega]
    simp only [zero_sub, Int.cast_neg, Int.cast_one, map_neg, map_one, neg_mul, one_mul, neg_inj]
    congr 1
    push_cast
    ring
  · simp

end Canon.CableFormula

end
