/-
Symmetry types and compact Lie groups.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.Defs
import Canon.Lemmas.Lie.CompactMatrixGroup

/-!
# Symmetry types on compact Lie groups

The group of a symmetry type is a compact topological group with a faithful representation.  These
are the compact Lie groups, by the closed subgroup theorem and the theorem of Peter and Weyl.

## Main result

* `SymmetryType.exists_iff_lieGroup`
-/

open Matrix
open scoped Manifold ContDiff

namespace SymmetryType

variable {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H] {ρ : H →* orthogonalGroup (Fin n) ℝ}

/-- **The symmetry types** are the continuous homomorphisms `ρ : H → O(n)` from compact Lie groups
whose image contains `SO(n)` and which have a Lorentzian real form. -/
theorem exists_iff_lieGroup : (∃ S : SymmetryType n H, S.ρ = ρ) ↔ CompactSpace H ∧
    (∃ (d : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) H), LieGroup (𝓡 d) ∞ H) ∧
      Continuous ρ ∧ (∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ h, (ρ h : Matrix _ _ ℝ) = A) ∧
        Nonempty (LorentzianRealForm ρ) := by
  constructor
  · rintro ⟨S, rfl⟩
    have := S.compactSpace
    exact ⟨this, LieGroup.exists_lieGroup_iff_exists_injective.2 S.exists_faithful,
      S.continuous_ρ, S.specialOrthogonal_le, S.exists_lorentzianRealForm⟩
  · rintro ⟨hc, ⟨d, hC, hL⟩, h1, h2, h3⟩
    exact ⟨⟨topologicalGroup_of_lieGroup (𝓡 d) ∞, hc,
      LieGroup.exists_lieGroup_iff_exists_injective.1 ⟨d, hC, hL⟩, ρ, h1, h2, h3⟩, rfl⟩

end SymmetryType
