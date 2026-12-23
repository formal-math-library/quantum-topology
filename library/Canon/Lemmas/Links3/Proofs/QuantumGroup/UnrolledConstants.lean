/-
The constants of the Kirby colours of the unrolled quantum group of `sl(2)`.
-/
import Canon.Bridge.Proofs.CGP.Colours
import Canon.Lemmas.Links3.TensorCat.UnrolledModular
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Modularity
import Canon.Published3.TensorCat.ModularityParameter

/-!
# The constants of the Kirby colours

Two circles coloured by Kirby colours of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}` are
removed at the cost of a constant.  The framed circle around one strand costs `Δ₊` or `Δ₋`, which
the closed value as an exponential sum gives as well.  The circle around two parallel strands gives
the modularity parameter `r ^ 2 r'`.

## Main results

* `Published3.Links.UnrolledConstants.stabilisationValue_one`,
  `Published3.Links.UnrolledConstants.stabilisationValue_neg_one`: the sums are `Δ₊` and `Δ₋`.
* `Published3.Links.UnrolledConstants.modularityParameter_eq`: the number is `r ^ 2 r'`.
* `Published3.Links.UnrolledConstants.isModularityParameter`: it is the modularity parameter.
-/

open CategoryTheory QuantumGroup.UnrolledSl2 Canon Canon.UnrolledWeightModule

namespace Published3.Links.UnrolledConstants

variable (r : ℕ) [r.AtLeastTwo]

/-- **The constant `Δ₊`** is the exponential sum for the sign `1`. -/
theorem stabilisationValue_one : stabilisationValue r 1 = CGP.deltaPlus r :=
  (deltaPlus_eq (r := r)).symm.trans CGP.Bridge.deltaPlus_eq

/-- **The constant `Δ₋`** is the exponential sum for the sign `-1`. -/
theorem stabilisationValue_neg_one : stabilisationValue r (-1) = CGP.deltaMinus r :=
  (deltaMinus_eq (r := r)).symm.trans CGP.Bridge.deltaMinus_eq

/-- **The value of the modularity parameter** is `r ^ 2 r'`, where `r' = r` for odd `r` and
`r' = r / 2` for even `r`. -/
theorem modularityParameter_eq : modularityParameter r = (r : ℂ) ^ 2 * halfOrder r := by
  have hr : 1 ≤ r := one_le_two.trans Nat.AtLeastTwo.prop
  have hb : qBracket r 1 ≠ 0 := qBracket_one_ne_zero
  have hP : ∏ j ∈ Finset.range (r - 1), qBracket r (j + 1 : ℕ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun t ht => qBracket_natCast_ne_zero t.succ_pos (by
      have := Finset.mem_range.1 ht
      omega)
  have hq : qPow r (((r - 1 : ℕ) : ℂ) * (((r - 1 : ℕ) : ℂ) - 1) / 2) ^ 2 *
      qPow r (-(2 * ((r - 1 : ℕ) : ℂ) ^ 2)) = (-1) ^ (r - 1) := by
    have h1 : qPow r (r * ((r - 1 : ℕ) : ℂ)) = (-1) ^ (r - 1) := by
      rw [qPow, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
      congr 1
      have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp
    rw [sq, ← qPow_add, ← qPow_add, ← inv_inj, ← inv_pow, inv_neg_one, ← h1, ← qPow_neg]
    congr 1
    push_cast [Nat.cast_sub hr]
    ring
  have h1 : ((-1 : ℂ) ^ (r - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [modularityParameter, kirbyConst, UnrolledQuantumGroup.rMatrixCoeff, Finset.prod_pow,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  generalize ∏ j ∈ Finset.range (r - 1), qBracket r (j + 1 : ℕ) = P at hP
  generalize qBracket r 1 = b at hb
  generalize qPow r (((r - 1 : ℕ) : ℂ) * (((r - 1 : ℕ) : ℂ) - 1) / 2) = u at hq
  generalize qPow r (-(2 * ((r - 1 : ℕ) : ℂ) ^ 2)) = v at hq
  rw [← hq]
  field_simp
  have h2 : u ^ 4 * v ^ 2 = 1 := by linear_combination (u ^ 2 * v + (-1) ^ (r - 1)) * hq + h1
  rw [mul_comm 2 (r - 1), pow_mul]
  linear_combination (halfOrder r * (r : ℂ) ^ 2 * (b ^ (r - 1)) ^ 2) * h2

/-- **The modularity parameter.**  Let `r` not be divisible by `4`, so that the weight modules of
the unrolled quantum group of `sl(2)` at `q = exp (π i / r)` are relative modular.  With the
modified trace on the projective modules and the representatives `V_(s g + 2 l)`, `l < r'`, of the
simple modules of degree `g`, their modularity parameter is the number `modularityParameter r`. -/
theorem isModularityParameter (h4 : ¬ 4 ∣ r)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : CGP.IsModifiedTrace r t) {s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ}
    (hs : ∀ g, ((s g + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g) :
    IsModularityParameter (WeightModuleB.twist r) (WeightModuleB.hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (sigmaModule r)
      (isProjective (WeightModuleB r)) t (fun g => UnrolledModular.typicalSet r (s g))
      (modularityParameter r) := by
  have hr : 2 ≤ r := Nat.AtLeastTwo.prop
  refine ⟨UnrolledModular.isRelativeModular hr h4 ht hs, modularityParameter_ne_zero,
    fun g hg h hh U hU => ?_⟩
  rw [modularityParameter_eq]
  exact (UnrolledModular.modularity hr ht hs hg hh hU).2

end Published3.Links.UnrolledConstants
