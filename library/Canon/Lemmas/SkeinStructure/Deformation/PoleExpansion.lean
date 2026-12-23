/-
The coefficients of a series with simple poles.
-/
import Canon.Lemmas.DAHA.TypeA.StableSeries
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Series with simple poles

A quotient `∏ (1 - b j X) / ∏ (1 - a j X)` over one finite index set is a constant plus a
combination of the geometric series of the distinct `a j`, the partial fractions.

## Main definitions

* `SkeinStructure.Deformation.poleSeries`: the quotient.
* `SkeinStructure.Deformation.poleResidue`: the coefficient of a geometric series in it.

## Main results

* `SkeinStructure.Deformation.coeff_poleSeries`: the coefficients in positive degrees.
-/

noncomputable section

namespace SkeinStructure.Deformation

open PowerSeries Finset DAHA.TypeA

variable {K : Type*} [Field K]

variable {ι : Type*} [Fintype ι]

/-- The series `∏ (1 - b j X) / (1 - a j X)`. -/
def poleSeries (a b : ι → K) : K⟦X⟧ := ∏ j, (1 - C (b j) * X) * geomSeries (a j)

variable [DecidableEq ι]

/-- The coefficient of `geomSeries (a k)` in the partial fractions of the series. -/
def poleResidue (a b : ι → K) (k : ι) : K :=
  (∏ j, (1 - b j / a k)) / ∏ j ∈ univ.erase k, (1 - a j / a k)

/-- The partial fractions of the series: the coefficient of `X ^ r` for `r > 0`. -/
theorem coeff_poleSeries {a : ι → K} (b : ι → K) (ha : ∀ j, a j ≠ 0)
    (hinj : Function.Injective a) {r : ℕ} (hr : r ≠ 0) :
    coeff r (poleSeries a b) = ∑ k, poleResidue a b k * a k ^ r := by
  set L : K → Polynomial K := fun c => 1 - Polynomial.C c * Polynomial.X with hL
  set Q := ∏ j, L (a j) with hQ
  set S := ∑ k, Polynomial.C (poleResidue a b k) * ∏ j ∈ univ.erase k, L (a j) with hS
  set g := (∏ j, L (b j) - S).eval 0 with hg
  have hdeg : ∀ c, (L c).natDegree ≤ 1 := fun c =>
    (Polynomial.natDegree_sub_le _ _).trans <| max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
  have hprod : ∀ (c : ι → K) (s : Finset ι), (∏ j ∈ s, L (c j)).natDegree ≤ Fintype.card ι :=
    fun c s => (Polynomial.natDegree_prod_le _ _).trans <|
      (sum_le_sum fun j _ => hdeg (c j)).trans (by simpa using card_le_univ s)
  have hzero : ∏ j, L (b j) - S - Polynomial.C g * Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun o : Option ι => o.elim 0 fun k => (a k)⁻¹) ?_ (fun o => ?_) ?_
    · rintro (_ | i) (_ | j) h
      · rfl
      · exact absurd h.symm (inv_ne_zero (ha j))
      · exact absurd h (inv_ne_zero (ha i))
      · exact congrArg some (hinj (inv_injective h))
    · rcases o with _ | k
      · simp only [Option.elim_none, Polynomial.eval_sub, Polynomial.eval_mul, hg,
          Polynomial.eval_C, hQ, Polynomial.eval_prod]
        simp [hL]
      · have hs : ∀ i ∈ (univ : Finset ι), i ≠ k →
            (Polynomial.C (poleResidue a b i) * ∏ j ∈ univ.erase i, L (a j)).eval (a k)⁻¹ = 0 := by
          intro i _ hi
          rw [Polynomial.eval_mul, Polynomial.eval_prod,
            prod_eq_zero (mem_erase.2 ⟨hi.symm, mem_univ k⟩), mul_zero]
          simp [hL, ha k]
        have hne : ∏ j ∈ univ.erase k, (1 - a j / a k) ≠ 0 := prod_ne_zero_iff.2 fun j hj =>
          sub_ne_zero.2 fun h => (ne_of_mem_erase hj) (hinj ((div_eq_one_iff_eq (ha k)).1 h.symm))
        have hv : ∀ c : K, (L c).eval (a k)⁻¹ = 1 - c / a k := fun c => by
          simp [hL, div_eq_mul_inv]
        rw [Option.elim_some, Polynomial.eval_sub, Polynomial.eval_sub, hS,
          Polynomial.eval_finsetSum, sum_eq_single k hs (by simp)]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, hQ, Polynomial.eval_prod, hv]
        rw [poleResidue, div_mul_cancel₀ _ hne, prod_eq_zero (f := fun j => 1 - a j / a k)
          (mem_univ k) (by simp [ha k]), mul_zero, sub_zero, sub_self]
    · rw [Fintype.card_option, Nat.lt_succ_iff]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (hprod b univ) ?_)
        exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
          (Polynomial.natDegree_C_mul_le _ _).trans (hprod a _)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (hprod a univ)
  rw [sub_sub, sub_eq_zero] at hzero
  have hcoe := congrArg Polynomial.coeToPowerSeries.ringHom hzero
  simp only [hS, hQ, hL, map_add, map_mul, map_sum, map_prod, map_sub, map_one,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at hcoe
  have hG : poleSeries a b = (∏ j, (1 - C (b j) * X)) * ∏ j, geomSeries (a j) := prod_mul_distrib
  rw [hG, hcoe, add_mul, mul_assoc, ← prod_mul_distrib, sum_mul, map_add, map_sum]
  simp only [one_sub_mul_geomSeries, prod_const_one, mul_one, coeff_C, if_neg hr, add_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_prod_erase univ (fun j => geomSeries (a j)) (mem_univ k), mul_assoc, mul_left_comm
    (∏ j ∈ univ.erase k, (1 - C (a j) * X)), ← prod_mul_distrib]
  simp only [one_sub_mul_geomSeries, prod_const_one, mul_one, coeff_C_mul]
  rw [coeff_geomSeries]

end SkeinStructure.Deformation

end
