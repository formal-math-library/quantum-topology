/-
Formal functionals of bounded order that are symmetric in the letters.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.SimpleStates

/-!
# Bounded symmetric functionals

The formal functionals of bounded order that are symmetric in the letters, regular or not, form
a module over Laurent series that contains the sums of families of growing order.  Operators that
need not keep regularity act on it.

## Main definitions

* `QuantisationTheory.BVBFV.boundedSymmetricFunctionals`: the module.

## Main results

* `QuantisationTheory.BVBFV.mem_boundedSymmetric_of_isOrderSum`: it contains the sums.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  {oN : Manifold.Orientation (𝓡 n) N}
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

variable (n N ι ρ aPart deg) in
/-- The formal functionals of bounded order symmetric in the letters. -/
def boundedSymmetricFunctionals : Submodule (LaurentSeries ℂ)
    (List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) where
  carrier := {F | IsBoundedFormal F ∧ IsLetterSymmetric F}
  add_mem' := fun hF hG => ⟨hF.1.add hG.1, fun pre post inA u v a b q α => by
    simp only [Pi.add_apply, hF.2 pre post inA u v a b q α, hG.2 pre post inA u v a b q α,
      mul_add]⟩
  zero_mem' := ⟨IsBoundedFormal.zero, fun _ _ _ _ _ _ _ _ _ => by simp⟩
  smul_mem' := fun z F h => ⟨h.1.series_smul z, fun pre post inA u v a b q α => by
    simp only [Pi.smul_apply, smul_eq_mul, h.2 pre post inA u v a b q α]
    ring⟩

/-- States of bounded order are bounded and symmetric. -/
theorem mem_boundedSymmetric_of_mem_boundedOrderStates
    (hF : F ∈ boundedOrderStates ι ρ aPart deg oN) :
    F ∈ boundedSymmetricFunctionals n N ι ρ aPart deg :=
  ⟨⟨hF.1.1, hF.2⟩, hF.1.2.1⟩

omit [T2Space N] [CompactSpace N] in
/-- **A sum of members of growing order is a member.** -/
theorem mem_boundedSymmetric_of_isOrderSum
    {K : ℕ → List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ} {c : ℤ}
    (hK : ∀ k, K k ∈ boundedSymmetricFunctionals n N ι ρ aPart deg)
    (hc : ∀ k, HasOrderAtLeast listWeight c (K k))
    (hd : ∀ d : ℕ, ∃ m, ∀ k ≥ m, HasOrderAtLeast listWeight (c + d) (K k))
    {S : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ} (hS : IsOrderSum K S) :
    S ∈ boundedSymmetricFunctionals n N ι ρ aPart deg := by
  have hlow := hS.hasOrderAtLeast hc
  have hfin : ∀ w e : ℤ, ∃ P ∈ boundedSymmetricFunctionals n N ι ρ aPart deg,
      ∀ l, listWeight l ≤ w → (S l).coeff e = (P l).coeff e := fun w e => by
    obtain ⟨m, hm⟩ := hd (2 * e + w - c + 1).toNat
    refine ⟨∑ k ∈ Finset.range m, K k, Submodule.sum_mem _ fun k _ => hK k, fun l hl => ?_⟩
    have h := (hS.hasOrderAtLeast_sub_sum hm) l e (by omega)
    rwa [Pi.sub_apply, HahnSeries.coeff_sub, sub_eq_zero] at h
  refine ⟨⟨mem_formalFunctionals_of_coeff fun e => ⟨fun pre post i v v' => ?_,
    fun pre post i a v => ?_, fun pre post x y => ?_⟩, c, hlow⟩, fun pre post inA u v a b q α => ?_⟩
  · obtain ⟨P, hP, hPS⟩ := hfin (max (listWeight (pre ++ ⟨i, v + v'⟩ :: post))
      (max (listWeight (pre ++ ⟨i, v⟩ :: post)) (listWeight (pre ++ ⟨i, v'⟩ :: post)))) e
    show (S _).coeff e = (S _).coeff e + (S _).coeff e
    rw [hPS _ (le_max_left _ _), hPS _ ((le_max_left _ _).trans (le_max_right _ _)),
      hPS _ ((le_max_right _ _).trans (le_max_right _ _))]
    exact (coeff_mem_formalFunctionals hP.1.1 e).1 pre post i v v'
  · obtain ⟨P, hP, hPS⟩ := hfin (max (listWeight (pre ++ ⟨i, a • v⟩ :: post))
      (listWeight (pre ++ ⟨i, v⟩ :: post))) e
    show (S _).coeff e = a • (S _).coeff e
    rw [hPS _ (le_max_left _ _), hPS _ (le_max_right _ _)]
    exact (coeff_mem_formalFunctionals hP.1.1 e).2.1 pre post i a v
  · obtain ⟨P, hP, hPS⟩ := hfin (max (listWeight (pre ++ x :: y :: post))
      (listWeight (pre ++ y :: x :: post))) e
    show (S _).coeff e = _ * (S _).coeff e
    rw [hPS _ (le_max_left _ _), hPS _ (le_max_right _ _)]
    exact (coeff_mem_formalFunctionals hP.1.1 e).2.2 pre post x y
  · ext e
    obtain ⟨P, hP, hPS⟩ := hfin (max
      (listWeight (pre ++ ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ :: post))
      (listWeight (pre ++ ⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩ :: post))) e
    rw [coeff_koszulSign_mul, hPS _ (le_max_left _ _), hPS _ (le_max_right _ _),
      ← coeff_koszulSign_mul]
    exact congrArg (fun x : LaurentSeries ℂ => x.coeff e) (hP.2 pre post inA u v a b q α)

end QuantisationTheory.BVBFV
