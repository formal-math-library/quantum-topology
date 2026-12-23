/-
The rank of a fusion category is bounded in terms of its global dimension.
-/
import Canon.Lemmas.NumberTheory.TotallyPositiveSum
import Canon.Lemmas.StandardForms.GlobalDimension.SquaredNorm

/-!
# The rank of a fusion category of given global dimension

The squared norms of the simple objects of a fusion category, over an algebraically closed field of
characteristic zero, are totally positive algebraic integers, and their sum is the global dimension
`d`.  So the number of simple objects is at most the largest absolute value of a conjugate of `d`.

* `TensorCat.exists_rank_le_of_globalDim_eq`: fusion categories of one global dimension have bounded
  rank.
-/

open CategoryTheory MonoidalCategory Polynomial

universe w v u

namespace TensorCat

/-- **Fusion categories of one global dimension have bounded rank**, over an algebraically closed
field of characteristic zero. -/
theorem exists_rank_le_of_globalDim_eq {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] (d : k) :
    ∃ R : ℕ, ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [RightRigidCategory C] [IsFusion k C], globalDim k C = d → rank C ≤ R := by
  classical
  refine ⟨⌊∑ z ∈ ((minpoly ℚ d).aroots ℂ).toFinset, ‖z‖⌋₊, fun C _ _ _ _ _ _ hd => ?_⟩
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hint : ∀ a : SimpleClass C, IsIntegral ℤ (squaredNorm k a.out) := fun a =>
    StandardForms.GlobalDimension.isIntegral_squaredNorm k a.out
  obtain ⟨z, hz, hle⟩ := IsTotallyPositiveB.exists_card_le_norm
    (fun a : SimpleClass C => squaredNorm k a.out) hint
    fun a => StandardForms.GlobalDimension.isTotallyPositiveB_squaredNorm k a.out
  have hsum : ∑ a : SimpleClass C, squaredNorm k a.out = d := by
    rw [← hd, globalDim, dif_pos ‹_›, finsum_eq_sum_of_fintype]
  have hdint : IsIntegral ℚ d := hsum ▸ (IsIntegral.sum _ fun a _ => hint a).tower_top
  rw [hsum] at hz
  refine Nat.le_floor ?_
  rw [rank, Nat.card_eq_fintype_card]
  exact hle.trans (Finset.single_le_sum (f := fun z : ℂ => ‖z‖) (fun _ _ => norm_nonneg _)
    (Multiset.mem_toFinset.2 ((mem_aroots.2 ⟨minpoly.ne_zero hdint, hz⟩))))

end TensorCat
