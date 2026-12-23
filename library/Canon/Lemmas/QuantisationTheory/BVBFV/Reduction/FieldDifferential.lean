/-
The differential of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.HedgehogReduction

/-!
# The differential of residual fields

The de Rham differential of a representative is a combination of representatives.  So it gives a
differential on the residual fields of a space of residual fields, up to sign the transpose of one
map on the `A`-fields and on the `B`-fields.

## Main definitions

* `QuantisationTheory.BVBFV.fieldDifferential`: the differential.

## Main results

* `QuantisationTheory.BVBFV.fieldDifferential_apply`: its values in coordinates.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) (ι : Type) [Fintype ι]

/-- The differential lowers the degree by one. -/
theorem differentialMatrix_eq_zero {y z : Bool × ι × W.Res}
    (h : coordinateDegree W.deg z ≠ coordinateDegree W.deg y - 1) :
    differentialMatrix W ι y z = 0 := by
  rw [differentialMatrix_apply]
  split_ifs with h1 h2
  · rw [W.differential_eq_zero _ _ fun e => h ?_, mul_zero]
    obtain ⟨_ | _, i, r⟩ := y <;> obtain ⟨_ | _, j, s⟩ := z <;> simp_all [coordinateDegree]
  · rw [W.differential_eq_zero _ _ fun e => h ?_, mul_zero, mul_zero]
    obtain ⟨_ | _, i, r⟩ := y <;> obtain ⟨_ | _, j, s⟩ := z <;> simp_all [coordinateDegree]
    omega
  · rfl

/-- The **differential of the residual fields**: the de Rham differential of their forms, up to
sign. -/
def fieldDifferential (g : ℤ) : residualPart W ι g →ₗ[ℝ] residualPart W ι (g - 1) :=
  (differentialMatrix W ι).vecMulLinear.restrict fun v hv z hz => by
    refine Finset.sum_eq_zero fun y _ => ?_
    show v y * differentialMatrix W ι y z = 0
    by_cases hy : coordinateDegree W.deg y = g
    · rw [differentialMatrix_eq_zero W ι (hy ▸ hz), mul_zero]
    · rw [hv y hy, zero_mul]

variable {W ι}

/-- The differential in coordinates: on `A`-fields that of their coefficients, on `B`-fields the
transposed map, both up to sign. -/
theorem fieldDifferential_apply {g : ℤ} (v : residualPart W ι g) (k : Bool) (i : ι) (s : W.Res) :
    (fieldDifferential W ι g v).1 (k, i, s) =
      ((g.negOnePow : ℤ) : ℝ) * if k then differentialA W (fun r => v.1 (true, i, r)) s
        else (-1) ^ (n + 1 + W.deg s) * differentialB W (fun r => v.1 (false, i, r)) s := by
  have h1 : (fieldDifferential W ι g v).1 (k, i, s) =
      ∑ r, v.1 (k, i, r) * differentialMatrix W ι (k, i, r) (k, i, s) := by
    change ∑ y, v.1 y * differentialMatrix W ι y (k, i, s) = _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k (fun b _ hb => Finset.sum_eq_zero
        fun y _ => by rw [differentialMatrix_apply, if_neg fun e => hb e.1, mul_zero])
      fun e => absurd (Finset.mem_univ _) e, Fintype.sum_prod_type,
      Finset.sum_eq_single i (fun b _ hb => Finset.sum_eq_zero
        fun y _ => by rw [differentialMatrix_apply, if_neg fun e => hb e.2, mul_zero])
      fun e => absurd (Finset.mem_univ _) e]
  have h2 : ∀ r, v.1 (k, i, r) * (((coordinateDegree W.deg (k, i, r)).negOnePow : ℤ) : ℝ) =
      ((g.negOnePow : ℤ) : ℝ) * v.1 (k, i, r) := fun r => by
    by_cases hr : coordinateDegree W.deg (k, i, r) = g
    · rw [hr, mul_comm]
    · rw [v.2 _ hr, zero_mul, mul_zero]
  simp only [h1, differentialMatrix_apply, and_self, if_true, ← mul_assoc, h2]
  cases k
  · simp only [Bool.false_eq_true, if_false, differentialB_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  · simp only [if_true, differentialA_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring

end QuantisationTheory.BVBFV
