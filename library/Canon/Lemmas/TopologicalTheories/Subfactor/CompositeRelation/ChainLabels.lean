/-
Sums over the words up to the first coincidence, and representations from two matrices.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.Chain
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The words up to the first coincidence as labels

If `k + 1` is the first coincidence of a `WordData`, the words `a l`, `l ≤ 2 k + 2`, and
`b (l + 1)`, `l ≤ 2 k`, are each basis element once.

## Main results

* `FarTopology.Subfactor.WordData.sum_eq`: sums over the basis.
-/

open scoped goldenRatio

namespace FarTopology.Subfactor

namespace WordData

variable {I : Type*} (W : WordData I) {k : ℕ}

/-- Which of the words `a l` are high. -/
theorem isHigh_a (hk : W.NoCoincidence (k + 1)) (heq : W.a (2 * (k + 1)) = W.b (2 * (k + 1)))
    {l : ℕ} (hl : l ≤ 2 * (k + 1)) : W.IsHigh (W.a l) ↔ Odd l ∨ l = 2 * (k + 1) := by
  rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
  · rcases Nat.lt_or_ge m (k + 1) with h | h
    · have hlow := (W.step hk m h).1
      simp only [hlow, false_iff, not_or, Nat.not_odd_iff_even]
      exact ⟨by simp, by omega⟩
    · obtain rfl : m = k + 1 := by omega
      simp [(W.last_high hk heq).1]
  · have hlow := (W.step hk m (by omega)).1
    simp [W.a_odd, (W.T_of_low hlow).2.1]

/-- The dimension of a word. -/
theorem d_a (hk : W.NoCoincidence (k + 1)) {l : ℕ} (hl : l ≤ 2 * (k + 1)) :
    W.d (W.a l) = φ ^ ((l + 1) / 2) := by
  rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
  · rw [show (2 * m + 1) / 2 = m by omega]
    rcases Nat.lt_or_ge m (k + 1) with h | h
    · exact (W.step hk m h).2.1
    · obtain rfl : m = k + 1 := by omega
      exact (W.d_last hk).1
  · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    exact (W.step hk m (by omega)).2.2.2.1

/-- The duals of the words. -/
theorem star_a (hk : W.NoCoincidence (k + 1)) {l : ℕ} (hl : l ≤ 2 * (k + 1)) :
    W.star (W.a l) = if Even l then W.b l else W.a l := by
  rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
  · rw [if_pos (by simp)]
    rcases Nat.lt_or_ge m (k + 1) with h | h
    · exact (W.step hk m h).2.2.1
    · obtain rfl : m = k + 1 := by omega
      exact (W.d_last hk).2
  · rw [if_neg (by simp)]
    exact (W.step hk m (by omega)).2.2.2.2

/-- The words up to the first coincidence are distinct. -/
theorem a_eq_a (hk : W.NoCoincidence (k + 1)) (heq : W.a (2 * (k + 1)) = W.b (2 * (k + 1)))
    {l l' : ℕ} (hl : l ≤ 2 * (k + 1)) (hl' : l' ≤ 2 * (k + 1)) (h : W.a l = W.a l') : l = l' := by
  have hd := congrArg W.d h
  rw [W.d_a hk hl, W.d_a hk hl'] at hd
  have he : (l + 1) / 2 = (l' + 1) / 2 :=
    pow_right_injective₀ Real.goldenRatio_pos Real.one_lt_goldenRatio.ne' hd
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h' | h' <;>
  · have hH := W.isHigh_a hk heq hl
    rw [h, W.isHigh_a hk heq hl'] at hH
    simp only [Nat.odd_iff] at hH
    have : (l = 2 * k + 1 ∧ l' = 2 * (k + 1)) ∨ (l' = 2 * k + 1 ∧ l = 2 * (k + 1)) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact W.a_ne_b_succ hk (2 * k + 1) (by omega) (h.trans heq)
    · exact W.a_ne_b_succ hk (2 * k + 1) (by omega) (h.symm.trans heq)

/-- No word ending in `τ` is a word ending in `g` below the first coincidence. -/
theorem a_ne_b (hk : W.NoCoincidence (k + 1)) (heq : W.a (2 * (k + 1)) = W.b (2 * (k + 1)))
    {l l' : ℕ} (hl : l ≤ 2 * (k + 1)) (hl' : l' < 2 * k + 1) : W.a l ≠ W.b (l' + 1) := by
  intro h
  have hb : W.b (l' + 1) = W.Rg (W.a l') := by rw [b]
  have hd := congrArg W.d h
  rw [W.d_a hk hl, hb, W.d_Rg, W.d_a hk (by omega)] at hd
  have he : (l + 1) / 2 = (l' + 1) / 2 :=
    pow_right_injective₀ Real.goldenRatio_pos Real.one_lt_goldenRatio.ne' hd
  have hH := W.isHigh_a hk heq hl
  rw [h, hb, W.isHigh_Rg, W.isHigh_a hk heq (by omega)] at hH
  simp only [Nat.odd_iff] at hH
  rcases eq_or_ne l l' with rfl | hne
  · exact W.a_ne_b_succ hk l (by omega) h
  · omega

open Finset in
/-- A sum over the basis is a sum over the words up to the first coincidence. -/
theorem sum_eq [Fintype I] (hk : W.NoCoincidence (k + 1))
    (heq : W.a (2 * (k + 1)) = W.b (2 * (k + 1))) {M : Type*} [AddCommMonoid M] (g : I → M) :
    ∑ x, g x = ∑ l ∈ range (2 * k + 3), g (W.a l) + ∑ l ∈ range (2 * k + 1), g (W.b (l + 1)) := by
  classical
  have ha : Set.InjOn W.a ↑(range (2 * k + 3)) := fun l hl l' hl' h =>
    W.a_eq_a hk heq (by simp only [coe_range, Set.mem_Iio] at hl; omega)
      (by simp only [coe_range, Set.mem_Iio] at hl'; omega) h
  have hb : Set.InjOn (fun l => W.b (l + 1)) ↑(range (2 * k + 1)) := fun l hl l' hl' h => by
    simp only [coe_range, Set.mem_Iio] at hl hl'
    simp only [b] at h
    exact W.a_eq_a hk heq (by omega) (by omega) (Function.Involutive.injective W.Rg_Rg h)
  rw [← sum_image ha, ← sum_image hb, ← sum_union]
  · refine sum_congr (eq_univ_of_forall fun x => ?_).symm fun _ _ => rfl
    rcases W.exhaust hk heq x with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
    · exact mem_union_left _ (mem_image_of_mem _ (mem_range.2 (by omega)))
    · exact mem_union_right _ (mem_image_of_mem (fun l => W.b (l + 1)) (mem_range.2 hl))
  · rw [disjoint_left]
    intro x hx hx'
    simp only [mem_image, mem_range] at hx hx'
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨l', hl', h⟩ := hx'
    exact W.a_ne_b hk heq (by omega) hl' h.symm

end WordData

end FarTopology.Subfactor
