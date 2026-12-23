/-
Lattices have no normal cyclic subgroups.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Certificate
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.ExtendConjugacy

/-!
# Lattices have no normal cyclic subgroups

An element that a lattice conjugates to itself or its inverse moves all points of an orbit alike,
so it is trivial.  A piece with a lattice is therefore told from the fibred pieces by its group.

## Main results

* `LowDimensionalTopology.eq_one_of_zpowers_invariant`: for a representation onto a lattice.
* `LowDimensionalTopology.LatticeData.IsCertificate.eq_one_of_zpowers_invariant`: for certified groups.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel

noncomputable section

namespace LowDimensionalTopology

/-- An element whose cyclic subgroup is invariant under a subgroup that is represented onto a
torsion-free lattice is trivial or has finite order. -/
theorem eq_one_of_zpowers_invariant {n : ℕ} (hn : n ≠ 0) {G : Type*} [Group G]
    {ρ : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} (hρ : Function.Injective ρ) (K : Subgroup G)
    (hΓ : IsTorsionFreeLattice (K.map ρ)) {t : G} (ht : ¬IsOfFinOrder t)
    (hinv : ∀ g ∈ K, ∀ z ∈ Subgroup.zpowers t, g * z * g⁻¹ ∈ Subgroup.zpowers t) : t = 1 := by
  have hpm : ∀ g ∈ K, g * t * g⁻¹ = t ∨ g * t * g⁻¹ = t⁻¹ := by
    intro g hg
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hinv g hg t (Subgroup.mem_zpowers t))
    obtain ⟨l, hl⟩ :=
      Subgroup.mem_zpowers_iff.1 (hinv g⁻¹ (K.inv_mem hg) t (Subgroup.mem_zpowers t))
    rw [inv_inv] at hl
    have h1 : t ^ (k * l) = t ^ (1 : ℤ) := by
      rw [zpow_mul, hk, conj_zpow, hl, zpow_one]
      group
    rcases Int.eq_one_or_neg_one_of_mul_eq_one
      ((injective_zpow_iff_not_isOfFinOrder.2 ht) h1) with rfl | rfl
    · exact .inl (by rw [← hk, zpow_one])
    · exact .inr (by rw [← hk, zpow_neg_one])
  set p₀ : HalfSpaceModel n := mk' 0 1 one_pos
  refine hρ ((eq_one_of_dist_orbit_le hn hΓ p₀ (B := dist p₀ (ρ t p₀)) ?_).trans (map_one ρ).symm)
  rintro _ ⟨g, hg, rfl⟩
  rw [← (ρ g⁻¹).dist_eq, ← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    IsometryEquiv.coe_one, id_eq, ← IsometryEquiv.mul_apply, ← map_mul, ← IsometryEquiv.mul_apply,
    ← map_mul]
  rcases hpm g⁻¹ (K.inv_mem hg) with h | h <;> rw [inv_inv] at h <;> rw [h]
  rw [← (ρ t).dist_eq p₀ (ρ t⁻¹ p₀), ← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel,
    map_one, IsometryEquiv.coe_one, id_eq, dist_comm]

namespace LatticeData.IsCertificate

variable {G J : Type*} [Group G] {D : LatticeData G J}
  {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {K : Subgroup G}

/-- The torsion-free subgroup of a certified lattice has no invariant cyclic subgroup but the
trivial one, so the vertex is not fibred. -/
theorem eq_one_of_zpowers_invariant [Finite J] [K.Normal] [K.FiniteIndex]
    (htf : ∀ g ∈ K, IsOfFinOrder g → g = 1) (h : D.IsCertificate ρ K) {t : G} (ht : t ∈ K)
    (hinv : ∀ g ∈ K, ∀ z ∈ Subgroup.zpowers t, g * z * g⁻¹ ∈ Subgroup.zpowers t) : t = 1 := by
  by_cases hfin : IsOfFinOrder t
  · exact htf t ht hfin
  · exact LowDimensionalTopology.eq_one_of_zpowers_invariant two_ne_zero h.injective K
      (h.isTorsionFreeLattice htf) hfin hinv

end LatticeData.IsCertificate

end LowDimensionalTopology
