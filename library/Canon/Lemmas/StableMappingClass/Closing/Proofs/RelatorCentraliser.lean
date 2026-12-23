/-
The centraliser of the surface relator in the free group.
-/
import Canon.Lemmas.FundamentalGroup.Heisenberg
import Canon.Lemmas.Surface.SurfaceRelator
import Canon.Other.Proofs.Lemmas.GroupTheory.FreeGroupPairs

/-!
# The centraliser of the surface relator

The relator of positive genus is not a proper power, as the Heisenberg group of the first handle
shows, and commuting elements of a free group lie in one cyclic subgroup.  So only the powers of
the relator commute with it.

## Main results

* `StableMappingClass.Closing.exists_zpow_eq_of_commute_surfaceRelator`.
-/

open Surface

namespace StableMappingClass.Closing

variable {g : ℕ}

/-- A root of the relator of positive genus is the relator or its inverse. -/
theorem eq_one_or_neg_one_of_zpow_eq_surfaceRelator (hg : g ≠ 0)
    {z : FreeGroup (Fin g ⊕ Fin g)} {m : ℤ} (h : z ^ m = surfaceRelator g) : m = 1 ∨ m = -1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg
  let ρ : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) →* HeisenbergInt :=
    FreeGroup.lift (Sum.elim (Fin.cases ⟨1, 0, 0⟩ fun _ => 1) (Fin.cases ⟨0, 1, 0⟩ fun _ => 1))
  have hR : ρ (surfaceRelator (n + 1)) = ⟨0, 0, 1⟩ := by
    rw [surfaceRelator_succ, map_mul, map_list_prod, List.map_ofFn]
    ext <;> simp [ρ, Function.comp_def, HeisenbergInt.mul_a, HeisenbergInt.mul_b,
      HeisenbergInt.mul_c, HeisenbergInt.inv_a, HeisenbergInt.inv_b, HeisenbergInt.inv_c]
  have hpow : ∀ k : ℤ, (ρ z ^ k).a = k * (ρ z).a ∧ (ρ z ^ k).b = k * (ρ z).b ∧
      ((ρ z).a = 0 → (ρ z ^ k).c = k * (ρ z).c) := by
    intro k
    induction k with
    | zero => simp [HeisenbergInt.one_a, HeisenbergInt.one_b, HeisenbergInt.one_c]
    | succ k ih =>
      rw [zpow_add_one, HeisenbergInt.mul_a, HeisenbergInt.mul_b, HeisenbergInt.mul_c]
      refine ⟨by rw [ih.1]; ring, by rw [ih.2.1]; ring, fun ha => ?_⟩
      rw [ih.2.2 ha, ih.1, ha]; ring
    | pred k ih =>
      rw [zpow_sub_one, HeisenbergInt.mul_a, HeisenbergInt.mul_b, HeisenbergInt.mul_c,
        HeisenbergInt.inv_a, HeisenbergInt.inv_b, HeisenbergInt.inv_c]
      refine ⟨by rw [ih.1]; ring, by rw [ih.2.1]; ring, fun ha => ?_⟩
      rw [ih.2.2 ha, ih.1, ha]; ring
  have hm := hpow m
  rw [← map_zpow, h, hR] at hm
  obtain ⟨ha, -, hc⟩ := hm
  rcases mul_eq_zero.1 ha.symm with rfl | ha'
  · rw [← h, zpow_zero, map_one] at hR
    exact absurd (congrArg HeisenbergInt.c hR) (by simp [HeisenbergInt.one_c])
  · exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ (hc ha').symm)

/-- **Only the powers of the relator commute with it.** -/
theorem exists_zpow_eq_of_commute_surfaceRelator (hg : g ≠ 0)
    {u : FreeGroup (Fin g ⊕ Fin g)} (h : Commute u (surfaceRelator g)) :
    ∃ n : ℤ, u = surfaceRelator g ^ n := by
  obtain ⟨z, hu, hR⟩ := Canon.inCyclic_of_commute_of_isFreeGroup h
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hR
  rcases eq_one_or_neg_one_of_zpow_eq_surfaceRelator hg hm with rfl | rfl
  · exact ⟨k, by rw [← hm, zpow_one]⟩
  · exact ⟨-k, by rw [← hm, ← zpow_mul]; ring_nf⟩

end StableMappingClass.Closing
