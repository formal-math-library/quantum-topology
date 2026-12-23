/-
The sign of a permutation from base points of its cycles.
-/
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The sign of a permutation and the number of its cycles

A permutation of `m` points with `l` cycles, fixed points counted as cycles, has the sign
`(-1) ^ (m + l)`.  Here the cycles are given by base points: a family of `l` points such that
every point lies in the cycle of exactly one of them.  This is the form in which the cycles of
the permutation of the strands of a closed braid are given, one for each component of the
closure.

* `Equiv.Perm.sign_eq_neg_one_pow_of_existsUnique_sameCycle`: the sign is `(-1) ^ (m + l)`.
-/

namespace Equiv.Perm

/-- The sign of a permutation of `m` points with `l` cycles, fixed points counted as cycles, is
`(-1) ^ (m + l)`.  The cycles are given by a family `f` of `l` base points: every point lies in
the cycle of exactly one of them. -/
theorem sign_eq_neg_one_pow_of_existsUnique_sameCycle {m l : ℕ} (σ : Perm (Fin m))
    (f : Fin l → Fin m) (h : ∀ k : Fin m, ∃! c : Fin l, σ.SameCycle (f c) k) :
    Perm.sign σ = (-1) ^ (m + l) := by
  classical
  have huniq : ∀ c c' : Fin l, σ.SameCycle (f c) (f c') → c = c' := fun c c' hs =>
    (h (f c')).unique hs (SameCycle.refl _ _)
  -- the base points in the support correspond to the cycle factors
  have hA : (Finset.univ.filter fun c : Fin l => f c ∈ σ.support).card =
      σ.cycleFactorsFinset.card := by
    refine Finset.card_bij (fun c _ => σ.cycleOf (f c)) ?_ ?_ ?_
    · intro c hc
      exact cycleOf_mem_cycleFactorsFinset_iff.mpr (Finset.mem_filter.mp hc).2
    · intro c hc c' hc' hcc
      exact huniq c c' ((sameCycle_iff_cycleOf_eq_of_mem_support
        (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hc').2).mpr hcc)
    · intro τ hτ
      obtain ⟨k, hk⟩ : ∃ k, k ∈ τ.support := by
        have := (mem_cycleFactorsFinset_iff.mp hτ).1
        obtain ⟨k, hk, -⟩ := this
        exact ⟨k, mem_support.mpr hk⟩
      obtain ⟨c, hc, -⟩ := h k
      have hkσ : k ∈ σ.support := by
        have := (mem_cycleFactorsFinset_iff.mp hτ).2 k hk
        rw [mem_support] at hk ⊢
        rwa [← this]
      have hcσ : f c ∈ σ.support := by
        rw [mem_support] at hkσ ⊢
        exact fun hfix => hkσ (hc.apply_eq_self_iff.mp hfix)
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcσ⟩,
        (hc.cycleOf_eq).trans (cycle_is_cycleOf hk hτ).symm⟩
  -- the other base points are the fixed points
  have hB : (Finset.univ.filter fun c : Fin l => f c ∉ σ.support).card = σ.supportᶜ.card := by
    refine Finset.card_bij (fun c _ => f c) ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_compl.mpr (Finset.mem_filter.mp hc).2
    · intro c _ c' _ hcc
      exact huniq c c' (hcc ▸ SameCycle.refl _ _)
    · intro k hk
      obtain ⟨c, hc, -⟩ := h k
      have hkfix : σ k = k := notMem_support.mp (Finset.mem_compl.mp hk)
      have hcfix : σ (f c) = f c := hc.apply_eq_self_iff.mpr hkfix
      obtain ⟨i, hi⟩ := hc
      have hfk : f c = k := by
        rw [← hi]
        exact ((zpow_apply_eq_self_of_apply_eq_self hcfix i).symm)
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem =>
        mem_support.mp hmem hcfix⟩, hfk⟩
  have hl : l = σ.cycleFactorsFinset.card + σ.supportᶜ.card := by
    rw [← hA, ← hB, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fin]
  have hm : σ.support.card + σ.supportᶜ.card = m := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hcard : Multiset.card σ.cycleType = σ.cycleFactorsFinset.card := by
    rw [cycleType_def, Multiset.card_map]
    rfl
  rw [sign_of_cycleType, sum_cycleType, hcard]
  have hpar : Even ((σ.support.card + σ.cycleFactorsFinset.card) + (m + l)) :=
    ⟨σ.support.card + σ.cycleFactorsFinset.card + σ.supportᶜ.card, by omega⟩
  have h1 : (-1 : ℤˣ) ^ (σ.support.card + σ.cycleFactorsFinset.card) * (-1 : ℤˣ) ^ (m + l) =
      1 := by
    rw [← pow_add]
    exact hpar.neg_one_pow
  have h2 : ((-1 : ℤˣ) ^ (m + l)) * (-1 : ℤˣ) ^ (m + l) = 1 := by
    rw [← mul_pow]
    simp
  calc (-1 : ℤˣ) ^ (σ.support.card + σ.cycleFactorsFinset.card)
      = (-1 : ℤˣ) ^ (σ.support.card + σ.cycleFactorsFinset.card) *
          ((-1 : ℤˣ) ^ (m + l) * (-1 : ℤˣ) ^ (m + l)) := by rw [h2, mul_one]
    _ = (-1 : ℤˣ) ^ (m + l) := by rw [← mul_assoc, h1, one_mul]

end Equiv.Perm
