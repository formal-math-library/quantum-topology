/-
Sums of totally positive algebraic integers.
-/
import Canon.Lemmas.NumberTheory.MinpolyRoots
import Canon.NumberTheory.TotallyPositive
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Sums of totally positive algebraic integers

The mean of the conjugates of a totally positive algebraic integer is at least one, as their
product is a positive integer.  So a sum of `n` of them has a conjugate of absolute value at
least `n`.

* `IsTotallyPositiveB.card_le_sum_re`: the mean over the embeddings of a number field.
* `IsTotallyPositiveB.exists_card_le_norm`: the conjugate of the sum.
-/

open Polynomial

namespace IsTotallyPositiveB

/-- The mean of the images of a totally positive algebraic integer under the embeddings of a number
field is at least one. -/
theorem card_le_sum_re {L : Type*} [Field L] [CharZero L] [FiniteDimensional ℚ L] {y : L}
    (hint : IsIntegral ℤ y) (hpos : IsTotallyPositiveB y) :
    (Fintype.card (L →ₐ[ℚ] ℂ) : ℝ) ≤ ∑ σ : L →ₐ[ℚ] ℂ, (σ y).re := by
  have hr : ∀ σ : L →ₐ[ℚ] ℂ, 0 < (σ y).re ∧ σ y = ((σ y).re : ℂ) := fun σ => by
    obtain ⟨r, hr, h⟩ := hpos (σ y) (MinpolyRoots.aeval_map_minpoly σ.toRingHom y)
    rw [h, Complex.ofReal_re]
    exact ⟨hr, rfl⟩
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ hint)
  have hprod : (n : ℝ) = ∏ σ : L →ₐ[ℚ] ℂ, (σ y).re := by
    have h := Algebra.norm_eq_prod_embeddings ℚ ℂ y
    rw [← hn, Finset.prod_congr rfl fun σ _ => (hr σ).2] at h
    apply Complex.ofReal_injective
    push_cast
    simpa using h
  have hn1 : (1 : ℝ) ≤ n := by
    have h0 : (0 : ℝ) < n := hprod ▸ Finset.prod_pos fun σ _ => (hr σ).1
    exact_mod_cast Int.cast_pos.1 h0
  have hlog : 0 ≤ ∑ σ : L →ₐ[ℚ] ℂ, Real.log (σ y).re := by
    rw [← Real.log_prod fun σ _ => (hr σ).1.ne', ← hprod]
    exact Real.log_nonneg hn1
  have hle := hlog.trans (Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) =>
    Real.log_le_sub_one_of_pos (hr σ).1)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_one, Finset.card_univ] at hle
  linarith

/-- **Sums of totally positive algebraic integers.**  A sum of `n` totally positive algebraic
integers has a conjugate of absolute value at least `n`. -/
theorem exists_card_le_norm {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] (x : ι → K)
    (hint : ∀ i, IsIntegral ℤ (x i)) (hpos : ∀ i, IsTotallyPositiveB (x i)) :
    ∃ z : ℂ, aeval z (minpoly ℚ (∑ i, x i)) = 0 ∧ (Fintype.card ι : ℝ) ≤ ‖z‖ := by
  let L := IntermediateField.adjoin ℚ (Set.range x)
  have : FiniteDimensional ℚ L := by
    have := Set.finite_range x
    refine IntermediateField.finiteDimensional_adjoin fun a ha => ?_
    obtain ⟨i, rfl⟩ := ha
    exact (hint i).tower_top
  let y : ι → L := fun i => ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hmin : ∀ z : L, minpoly ℚ (z : K) = minpoly ℚ z := fun z =>
    MinpolyRoots.minpoly_map (algebraMap L K) z
  have hsum : ∑ i, (Fintype.card (L →ₐ[ℚ] ℂ) : ℝ) ≤ ∑ i, ∑ σ : L →ₐ[ℚ] ℂ, (σ (y i)).re :=
    Finset.sum_le_sum fun i _ => card_le_sum_re
      ((isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ L K) (algebraMap L K).injective).1 (hint i))
      (by
        have h := hpos i
        unfold IsTotallyPositiveB at h ⊢
        rwa [← hmin (y i)])
  rw [Finset.sum_comm] at hsum
  obtain ⟨σ, -, hσ⟩ : ∃ σ ∈ (Finset.univ : Finset (L →ₐ[ℚ] ℂ)),
      (Fintype.card ι : ℝ) ≤ ∑ i, (σ (y i)).re := by
    have : Nonempty (L →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty ?_
    simpa [mul_comm] using hsum
  refine ⟨σ (∑ i, y i), ?_, hσ.trans ?_⟩
  · have h := MinpolyRoots.aeval_map_minpoly σ.toRingHom (∑ i, y i)
    rw [← hmin] at h
    simpa [y] using h
  · rw [map_sum, ← Complex.re_sum]
    exact Complex.re_le_norm _

end IsTotallyPositiveB
