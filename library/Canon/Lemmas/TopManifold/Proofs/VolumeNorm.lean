/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.FundamentalClassUnique
import Canon.Manifold3.GromovNorm.Proofs.CompactTransfer.Chains
import Canon.TopManifold.SimplicialVolume

/-!
# The norm of the relative fundamental class

A compact manifold with boundary has one relative fundamental class for an orientation of its
interior, and its simplicial volume is the norm of this class, read with real coefficients.

## Main results

* `TopManifold.IsRelativeFundamentalClass.simplicialVolume_eq`: the simplicial volume is this norm.
-/

open AlgebraicTopology ComparisonTheorems.ThurstonNorm Manifold3.GromovThurston Set

universe u

namespace TopManifold

variable {M : Type u} [TopologicalSpace M]

/-- **The simplicial volume** of a compact manifold is the norm of its relative fundamental
class. -/
theorem IsRelativeFundamentalClass.simplicialVolume_eq [CompactSpace M] {n : ℕ}
    (hM : IsTopologicalManifold (n + 1) M)
    {μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ}
    {ζ : relativeHomology ℤ (univ : Set M) (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)}
    (h : IsRelativeFundamentalClass μ ζ) :
    simplicialVolume μ =
      relativeHomology.gromovNorm univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
        (relativeHomology.changeCoeff (Int.castRingHom ℝ) univ (manifoldBoundary (n + 1) M)
          (subset_univ _) (n + 1) ζ) := by
  obtain ⟨c, hc, rfl⟩ := exists_ofChain_eq ζ
  refine (congrArg sInf (eq_singleton_iff_unique_mem.2 ?_)).trans (csInf_singleton _)
  refine ⟨⟨c, hc, h, congrArg _ (ofChain_changeCoeff _ hc)⟩, ?_⟩
  rintro _ ⟨c₀, hc₀, h₀, rfl⟩
  rw [ofChain_changeCoeff _ hc₀, eq_of_isRelativeFundamentalClass hM h₀ h]

end TopManifold
