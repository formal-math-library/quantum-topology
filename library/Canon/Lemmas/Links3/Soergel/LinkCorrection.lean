import Canon.Lemmas.Soergel.TwistedRing

/-!
# The correction of the second tautological operator

The correction of the homotopy `u 2` along the cycles of a permutation is the sum of the products of
two of the `ξ i` whose indices lie on one cycle, the first index coming before the second on the way
along the cycle from its chosen point.

## Main results

* `Soergel.cycleCorrection_two` and `Soergel.linkCorrection_two`.
-/

namespace Soergel

variable {κ R : Type*} [Fintype κ] [Ring R]

/-- The correction of `u 2` along a single cycle. -/
theorem cycleCorrection_two {τ : Equiv.Perm κ} (x ξ : κ → R) {r : κ} (hτ : ∀ i, τ.SameCycle r i)
    {p : κ → ℕ} (hp : ∀ a, (τ ^ p a) r = a ∧ ∀ m, (τ ^ m) r = a → p a ≤ m) :
    cycleCorrection τ x ξ r 2 = ∑ a, ∑ b, if p a < p b then ξ a * ξ b else 0 := by
  set N := Fintype.card κ with hN
  have hc : τ.IsCycleOn ((Finset.univ : Finset κ) : Set κ) :=
    ⟨by simp, fun a _ b _ => (hτ a).symm.trans (hτ b)⟩
  have hpq (m : ℕ) (hm : m < N) : p ((τ ^ m) r) = m := by
    obtain ⟨h₁, h₂⟩ := hp ((τ ^ m) r)
    exact ((hc.pow_apply_eq_pow_apply (Finset.mem_univ r)).1 h₁).eq_of_lt_of_lt
      ((h₂ m rfl).trans_lt hm) hm
  have hsum (g : κ → R) : ∑ i, g i = ∑ m ∈ Finset.range N, g ((τ ^ m) r) := by
    refine (Finset.sum_bij (fun m _ => (τ ^ m) r) (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb hab => ?_) (fun b _ => ?_) fun _ _ => rfl).symm
    · rw [← hpq a (Finset.mem_range.1 ha), ← hpq b (Finset.mem_range.1 hb), hab]
    · obtain ⟨m, hm, hmb⟩ := hc.exists_pow_eq (Finset.mem_univ r) (Finset.mem_univ b)
      exact ⟨m, Finset.mem_range.2 hm, hmb⟩
  simp only [cycleCorrection, hThree_two, one_mul, ← hN]
  rw [hsum]
  refine (Finset.sum_subset (Finset.range_mono N.pred_le) fun m _ hm => ?_).trans
    (Finset.sum_congr rfl fun m hm => ?_)
  · rw [Finset.Ico_eq_empty (by simp at hm; omega), Finset.sum_empty, mul_zero]
  · rw [hsum, Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
    rw [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range, hpq m (Finset.mem_range.1 hm),
      and_comm]
    exact and_congr_right fun hl => by rw [hpq l hl, Nat.succ_le_iff]

open scoped Classical in
/-- The correction of `u 2` for any number of cycles, with the chosen point `B c` on the cycle
`c`. -/
theorem linkCorrection_two {σ : Equiv.Perm κ} (x ξ : κ → R)
    {B : Quotient (Equiv.Perm.SameCycle.setoid σ) → κ} (hB : ∀ c, Quotient.mk _ (B c) = c)
    {p : κ → ℕ} (hp : ∀ a, (σ ^ p a) (B (Quotient.mk _ a)) = a ∧
      ∀ m, (σ ^ m) (B (Quotient.mk _ a)) = a → p a ≤ m) :
    linkCorrection σ x ξ B hB 2 =
      ∑ a, ∑ b, if σ.SameCycle a b ∧ p a < p b then ξ a * ξ b else 0 := by
  have hpow (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) (m : ℕ)
      (i : {i // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c}) :
      ((σ.subtypePerm (p := fun i => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c)
        (mk_apply_eq_iff σ c) ^ m) i).1 = (σ ^ m) i.1 := by
    rw [Equiv.Perm.subtypePerm_pow]
    rfl
  have hpc (c : Quotient (Equiv.Perm.SameCycle.setoid σ))
      (a : {i // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c}) :
      (σ ^ p a.1) (B c) = a.1 ∧ ∀ m, (σ ^ m) (B c) = a.1 → p a.1 ≤ m := by
    have h := hp a.1
    rwa [a.2] at h
  rw [linkCorrection, ← Fintype.sum_fiberwise (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))]
  refine Finset.sum_congr rfl fun c _ => (cycleCorrection_two (p := fun a => p a.1) _ _
    (fun i => ⟨p i.1, Subtype.ext ?_⟩) fun a => ⟨Subtype.ext ?_, fun m hm => ?_⟩).trans
    (Finset.sum_congr rfl fun a _ => ?_)
  · rw [zpow_natCast, hpow]
    exact (hpc c i).1
  · rw [hpow]
    exact (hpc c a).1
  · exact (hpc c a).2 m ((hpow c m _).symm.trans (congrArg Subtype.val hm))
  · rw [← Fintype.sum_fiberwise (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)),
      Fintype.sum_eq_single c fun d hd => Finset.sum_eq_zero fun b _ => if_neg fun h => hd ?_]
    · exact Finset.sum_congr rfl fun b _ =>
        if_congr (and_iff_right (Quotient.exact (a.2.trans b.2.symm))).symm rfl rfl
    · rw [← b.2, ← a.2]
      exact (Quotient.sound h.1).symm

end Soergel
