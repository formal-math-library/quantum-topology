/-
Finitely many members of a decomposition of coefficients act on a chain of the plus complex.
-/
import Canon.Lemmas.NegativeDefiniteFilling.TowerIndex

/-!
# Decompositions on bounded levels

The map of a triangle between two `Spin^c` structures sums one member for each structure of the
trace.  On `CF⁺` the levels are bounded below, so only finitely many of them act on a chain.

## Main results

* `FloerAnalysis.GradedTower.exists_finset_levelMap_eq`: the finitely many members.
-/

open HeegaardFloer

noncomputable section

namespace FloerAnalysis.GradedTower

open FlavourLevels

variable {R : Type*} [CommRing R] {G G' : Type*} {f : G → G' → ℤ → R}

/-- On levels bounded below by zero only finitely many members of a decomposition act on a
chain. -/
theorem exists_finset_levelMap_eq [Finite G'] {Γ : Type*} {φ : Γ → G → G' → ℤ → R}
    (hneg : ∀ γ x y n, n < 0 → φ γ x y n = 0)
    (hfin : ∀ x y n, (Function.support fun γ => φ γ x y n).Finite)
    (hf : ∀ x y n, ∑ᶠ γ, φ γ x y n = f x y n) (v : G × Flavour.plus.levels →₀ R) :
    ∃ F : Finset Γ, levelMap f Flavour.plus.levels v =
      ∑ γ ∈ F, levelMap (φ γ) Flavour.plus.levels v := by
  classical
  have := Fintype.ofFinite G'
  have hfneg : ∀ x y n, n < 0 → f x y n = 0 := fun x y n hn => by
    rw [← hf, finsum_eq_zero_of_forall_eq_zero fun γ => hneg γ x y n hn]
  refine ⟨v.support.biUnion fun p => Finset.univ.biUnion fun y =>
    (Finset.Icc 0 (p.2 : ℤ)).biUnion fun n => (hfin p.1 y n).toFinset,
    Finsupp.ext fun ⟨y, k⟩ => ?_⟩
  have hb : BddBelow Flavour.plus.levels := ⟨0, fun _ h => h⟩
  rw [Finsupp.finsetSum_apply, levelMap_apply (isSummable_of_bddBelow hfneg hb)]
  simp only [levelMap_apply (isSummable_of_bddBelow (hneg _) hb), Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mul_sum]
  congr 1
  rcases lt_or_ge ((p.2 : ℤ) - k) 0 with hlt | hge
  · rw [hfneg _ _ _ hlt, Finset.sum_eq_zero fun γ _ => hneg γ _ _ _ hlt]
  · rw [← hf]
    refine finsum_eq_sum_of_support_subset _ fun γ hγ => ?_
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_univ,
      Finset.mem_Icc, Set.Finite.mem_toFinset]
    have : (0 : ℤ) ≤ k := k.2
    exact ⟨p, hp, y, trivial, (p.2 : ℤ) - k, ⟨hge, by omega⟩, hγ⟩

end FloerAnalysis.GradedTower

end
