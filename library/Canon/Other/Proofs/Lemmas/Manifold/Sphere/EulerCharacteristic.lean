import Canon.Other.Proofs.Lemmas.Manifold.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # The Euler characteristic of spheres -/

noncomputable section

namespace Canon

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

/-- The sphere of dimension `m + 1` has Euler characteristic `1 + (-1) ^ (m + 1)`. -/
theorem eulerCharacteristic_sphere (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hE : Module.finrank ℝ E = m + 2) :
    eulerCharacteristic (Metric.sphere (0 : E) 1) = 1 + (-1) ^ (m + 1) := by
  set X := Metric.sphere (0 : E) 1
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, hE]; exact_mod_cast (by omega : 1 < m + 2)
  have : PathConnectedSpace X :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere hrank 0 zero_le_one)
  have h0 : (bettiNumber ℚ 0 X).toNat = 1 := by
    have : PathConnectedSpace (TopCat.of X) := ‹_›
    rw [toNat_bettiNumber_rat]
    exact ((asIso ((TopCat.of X).singularHomology₀ε
      (ModuleCat.of ℤ ℤ))).toLinearEquiv.finrank_eq).trans (Module.finrank_self ℤ)
  have htop : (bettiNumber ℚ (m + 1) X).toNat = 1 := by
    obtain ⟨e⟩ := nonempty_singularHomology_sphere_equiv hE
    rw [toNat_bettiNumber_rat]
    exact (AddEquiv.toIntLinearEquiv e).finrank_eq.trans (Module.finrank_self ℤ)
  have hne : ∀ k, k ≠ 0 → k ≠ m + 1 → (bettiNumber ℚ k X).toNat = 0 := fun k h1 h2 ↦
    have := subsingleton_singularHomology_sphere (E := E) (m := m + 1) hE h1 h2
    (toNat_bettiNumber_rat X k).trans Module.finrank_zero_of_subsingleton
  rw [eulerCharacteristic_eq_finsum, finsum_eq_sum_of_support_subset _ (s := {0, m + 1})]
  · rw [Finset.sum_pair (by omega), h0, htop]; simp
  · intro k hk
    by_contra hk'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hk'
    exact hk (by simp [hne k hk'.1 hk'.2])

end Canon
