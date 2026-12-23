import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Module

/-!
# Quantum Serre relations for sums of q-commuting elements

In Feigin-type and cluster realisations of quantum groups a generator is sent to a sum
`∑ r, w r` of monomials that commute up to powers of `q`.  This file isolates what those
commutation rules must be for the quantum Serre relation, and for the commutator of two such
sums, to hold, in an arbitrary algebra.
-/

namespace QCommutingSums

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {S T : Type*}

/-- Let `w r` and `v t` commute up to `q^{±1}`, and let `w r` and `w s` commute up to
`q^(σ t s - σ t r)` when the two signs against some `v t` differ. Then the sums of the two
families satisfy the quantum Serre relation of type `A₂`. -/
theorem serre (q : Rˣ) (w : S → A) (v : T → A) (σ : T → S → ℤ) (I : Finset S) (J : Finset T)
    (hσ : ∀ t ∈ J, ∀ r ∈ I, σ t r = 1 ∨ σ t r = -1)
    (hwv : ∀ t ∈ J, ∀ r ∈ I, w r * v t = ((q ^ σ t r : Rˣ) : R) • (v t * w r))
    (hww : ∀ t ∈ J, ∀ r ∈ I, ∀ s ∈ I, σ t r ≠ σ t s →
      w r * w s = ((q ^ (σ t s - σ t r) : Rˣ) : R) • (w s * w r)) :
    (∑ r ∈ I, w r) * (∑ r ∈ I, w r) * (∑ t ∈ J, v t) +
        (∑ t ∈ J, v t) * (∑ r ∈ I, w r) * (∑ r ∈ I, w r) =
      ((q : R) + ((q⁻¹ : Rˣ) : R)) • ((∑ r ∈ I, w r) * (∑ t ∈ J, v t) * (∑ r ∈ I, w r)) := by
  set x : T → S → S → A := fun t r s => w r * v t * w s with hx
  set Q : R := (q : R) + ((q⁻¹ : Rˣ) : R) with hQ
  have hleft : ∀ t ∈ J, ∀ r ∈ I, ∀ s ∈ I,
      w r * w s * v t = ((q ^ σ t s : Rˣ) : R) • x t r s := fun t ht r _ s hs => by
    rw [hx]; dsimp only; rw [mul_assoc, hwv t ht s hs, mul_smul_comm, ← mul_assoc]
  have hright : ∀ t ∈ J, ∀ r ∈ I, ∀ s ∈ I,
      v t * w r * w s = ((q ^ (-σ t r) : Rˣ) : R) • x t r s := fun t ht r hr s _ => by
    rw [hx]; dsimp only; rw [show w r * v t * w s = ((q ^ σ t r : Rˣ) : R) • (v t * w r * w s) by
      rw [hwv t ht r hr, smul_mul_assoc], smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel,
      zpow_zero, Units.val_one, one_smul]
  -- the middle products are symmetric where the signs differ
  have hsymm : ∀ t ∈ J, ∀ r ∈ I, ∀ s ∈ I, σ t r ≠ σ t s → x t r s = x t s r :=
      fun t ht r hr s hs hne => by
    have h1 : x t r s = ((q ^ σ t r : Rˣ) : R) • (v t * (w r * w s)) := by
      rw [hx]; dsimp only; rw [hwv t ht r hr, smul_mul_assoc, mul_assoc]
    have h2 : x t s r = ((q ^ σ t s : Rˣ) : R) • (v t * (w s * w r)) := by
      rw [hx]; dsimp only; rw [hwv t ht s hs, smul_mul_assoc, mul_assoc]
    rw [h1, h2, hww t ht r hr s hs hne, mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add,
      add_sub_cancel]
  -- exchanging the outer factors averages the coefficient to `q + q⁻¹`
  have hpair : ∀ t ∈ J,
      ∑ r ∈ I, ∑ s ∈ I, ((q ^ σ t s : Rˣ) : R) • x t r s +
        ∑ r ∈ I, ∑ s ∈ I, ((q ^ (-σ t r) : Rˣ) : R) • x t r s =
      Q • ∑ r ∈ I, ∑ s ∈ I, x t r s := by
    intro t ht
    have hterm : ∀ r ∈ I, ∀ s ∈ I,
        ((q ^ σ t s : Rˣ) : R) • x t r s + ((q ^ (-σ t r) : Rˣ) : R) • x t r s =
          Q • x t r s +
            (((if σ t r = 1 ∧ σ t s = -1 then ((q⁻¹ : Rˣ) : R) - q else 0) +
              if σ t r = -1 ∧ σ t s = 1 then (q : R) - ((q⁻¹ : Rˣ) : R) else 0) • x t r s) := by
      intro r hr s hs
      rcases hσ t ht r hr with h1 | h1 <;> rcases hσ t ht s hs with h2 | h2 <;>
        simp [h1, h2, hQ, zpow_neg] <;> module
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    simp only [← Finset.sum_add_distrib, Finset.smul_sum]
    rw [Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => hterm r hr s hs]
    simp only [Finset.sum_add_distrib, add_smul]
    refine add_eq_left.mpr ?_
    rw [Finset.sum_comm (f := fun r s =>
      (if σ t r = -1 ∧ σ t s = 1 then (q : R) - ((q⁻¹ : Rˣ) : R) else 0) • x t r s),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s hs => ?_
    by_cases h : σ t r = 1 ∧ σ t s = -1
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩, hsymm t ht s hs r hr (by omega), ← add_smul]
      simp
    · rw [if_neg h, if_neg fun h' => h ⟨h'.2, h'.1⟩]
      simp
  have hA : (∑ r ∈ I, w r) * (∑ r ∈ I, w r) * (∑ t ∈ J, v t) =
      ∑ t ∈ J, ∑ r ∈ I, ∑ s ∈ I, ((q ^ σ t s : Rˣ) : R) • x t r s := by
    rw [Finset.mul_sum _ _ ((∑ r ∈ I, w r) * ∑ r ∈ I, w r)]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => hleft t ht r hr s hs
  have hB : (∑ t ∈ J, v t) * (∑ r ∈ I, w r) * (∑ r ∈ I, w r) =
      ∑ t ∈ J, ∑ r ∈ I, ∑ s ∈ I, ((q ^ (-σ t r) : Rˣ) : R) • x t r s := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mul_sum (a := v t), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => hright t ht r hr s hs
  have hC : (∑ r ∈ I, w r) * (∑ t ∈ J, v t) * (∑ r ∈ I, w r) =
      ∑ t ∈ J, ∑ r ∈ I, ∑ s ∈ I, x t r s := by
    rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_comm (s := J)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul_sum]
  rw [hA, hB, hC, ← Finset.sum_add_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl hpair

/-- The commutator of two sums of pairwise commuting-up-to-scalar elements keeps only the pairs
that do not commute. -/
theorem commutator_eq_sum (w : S → A) (v : T → A) (I : Finset S) (J : Finset T)
    (P : Finset (S × T)) (hP : P ⊆ I ×ˢ J)
    (h : ∀ r ∈ I, ∀ t ∈ J, (r, t) ∉ P → w r * v t = v t * w r) :
    (∑ r ∈ I, w r) * (∑ t ∈ J, v t) - (∑ t ∈ J, v t) * (∑ r ∈ I, w r) =
      ∑ p ∈ P, (w p.1 * v p.2 - v p.2 * w p.1) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := J), ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  rw [← Finset.sum_product' I J fun r t => w r * v t - v t * w r]
  refine (Finset.sum_subset hP fun p hp hnot => ?_).symm
  rw [Finset.mem_product] at hp
  rw [h p.1 hp.1 p.2 hp.2 hnot, sub_self]

/-- If every summand commutes with `g` up to the same scalar, so does the sum. -/
theorem mul_sum_of_forall_eq_smul (g : A) (c : R) (w : S → A) (I : Finset S)
    (h : ∀ r ∈ I, g * w r = c • (w r * g)) :
    g * ∑ r ∈ I, w r = c • ((∑ r ∈ I, w r) * g) := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl h

end QCommutingSums
