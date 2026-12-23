import Canon.Lemmas.MainEquivalence.HighestParts.WeightEquations
import Mathlib.Algebra.Order.Monoid.Submonoid
import Mathlib.RingTheory.Nullstellensatz

/-!
# Ideals of sets stable under a one-parameter group

A one-parameter group acts on an affine space with weights `w`. The ideal of a stable set of points
is homogeneous for these weights.

## Main results

* `MainEquivalence.eval_scale`: weighted homogeneous polynomials at scaled points.
* `MainEquivalence.weightedHomogeneousComponent_mem_vanishingIdeal`: stable sets have homogeneous
  ideals.
-/

open MvPolynomial

namespace MainEquivalence

variable {k ι : Type*} [Field k] [Finite ι] (w : ι → ℤ)

/-- The value of a weighted homogeneous polynomial at a scaled point. -/
theorem eval_scale {p : MvPolynomial ι k} {n : ℤ} (hp : IsWeightedHomogeneous w p n) (y : ι → k)
    (s : kˣ) :
    eval (fun i ↦ ((s ^ w i : kˣ) : k) * y i) p = ((s ^ n : kˣ) : k) * eval y p := by
  have := Fintype.ofFinite ι
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have h : ∏ i, (s ^ w i) ^ d i = s ^ n := by
    rw [← hp (mem_support_iff.1 hd), finsupp_weight_eq_sum]
    refine ((Finset.sum_smul (R := ℤ) (M := Additive kˣ) (x := .ofMul s)).trans
      (Finset.sum_congr rfl fun i _ ↦ ?_)).symm
    exact (zpow_mul' s _ _).trans (zpow_natCast _ _)
  rw [← h, Units.coe_prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Units.val_pow_eq_pow_val]
  ring

variable [CharZero k]

/-- The ideal of a set stable under scaling is homogeneous. -/
theorem weightedHomogeneousComponent_mem_vanishingIdeal {V : Set (ι → k)}
    (hV : ∀ y ∈ V, ∀ s : kˣ, (fun i ↦ ((s ^ w i : kˣ) : k) * y i) ∈ V) {p : MvPolynomial ι k}
    (hp : p ∈ vanishingIdeal k V) (n : ℤ) :
    weightedHomogeneousComponent w n p ∈ vanishingIdeal k V := by
  intro y hy
  have hfin : (Function.support fun n ↦ weightedHomogeneousComponent w n p).Finite :=
    weightedHomogeneousComponent_finsupp p
  have hS : ∑ n ∈ hfin.toFinset, weightedHomogeneousComponent w n p = p := by
    rw [← finsum_eq_sum _ hfin, sum_weightedHomogeneousComponent]
  have hinj : Function.Injective fun n : ℤ ↦ (Units.coeHom k).comp (zpowGroupHom n) := by
    intro m n h
    have h2 : (2 : k) ^ m = 2 ^ n := by
      simpa using DFunLike.congr_fun h (Units.mk0 2 two_ne_zero)
    have h3 : (2 : ℚ) ^ m = 2 ^ n := Rat.cast_injective (α := k) (by push_cast; exact h2)
    exact zpow_right_injective₀ (by norm_num) (by norm_num) h3
  have hli := linearIndependent_iff'.1 ((linearIndependent_monoidHom kˣ k).comp _ hinj)
    hfin.toFinset (fun n ↦ aeval y (weightedHomogeneousComponent w n p)) (funext fun s ↦ by
      have h := hp _ (hV y hy s)
      rw [← hS, map_sum] at h
      refine (Finset.sum_apply _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun n _ ↦ ?_) h)
      exact (mul_comm _ _).trans
        (eval_scale w (weightedHomogeneousComponent_isWeightedHomogeneous n p) y s).symm)
  by_cases hn : n ∈ hfin.toFinset
  · exact hli n hn
  · rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hn
    rw [hn, map_zero]

end MainEquivalence
