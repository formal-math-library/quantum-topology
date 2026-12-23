/-
The additivity of the simplicial volume along injective tori in an irreducible manifold.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Equation
import Canon.Manifold3.GromovNorm.Proofs.Additivity.NormCover
import Canon.Manifold3.GromovNorm.Proofs.Additivity.NoTorus

/-!
# Additivity along tori in an irreducible manifold

The universal covering is a covering with which the norm can be computed, so in a compact
orientable irreducible 3-manifold with toroidal boundary the simplicial volume with small boundary
is additive along tori that are injective on fundamental groups, and it is the relative simplicial
volume as soon as the fundamental group is infinite, in particular when there is such a torus.

## Main results

* `Manifold3.Additivity.smallBoundaryVolume_eq_tsum`: additivity.
* `Manifold3.Additivity.smallBoundaryVolume_eq_ofReal_of_infinite`: relative and small norm.
-/

open Set Topology TopManifold
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Manifold3.Additivity

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
  (hbd : HasToroidalBoundary M)
include hor hirr hbd

/-- **Additivity along injective tori.** -/
theorem smallBoundaryVolume_eq_tsum {S N : Set M} {k : ℕ}
    (eS : S ≃ₜ Fin k × (Circle × Circle))
    (htor : ∀ y ∈ S, IsPi1Injective (connectedComponentIn S y) ∧
      Nonempty (↥(connectedComponentIn S y) ≃ₜ Circle × Circle))
    (hN : IsCutAlong S N) (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) M)ᶜ)
    (ν : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
      ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) ↥(P : Set M))ᶜ) :
    smallBoundaryVolume μ = ∑' P, smallBoundaryVolume (ν P) := by
  have hM : IsTopologicalManifold (2 + 1) M := IsTopologicalManifold.of_chartedSpace
  obtain rfl | ⟨y, hy⟩ := S.eq_empty_or_nonempty
  · exact smallBoundaryVolume_eq_tsum_of_empty hM hN μ ν
  obtain ⟨φ⟩ := (htor y hy).2
  obtain ⟨E, _, p, hp, _, _, _⟩ := exists_normCover hor hirr hbd (fun y hy => (htor y hy).2) y
    (infinite_fundamentalGroup_of_torus (htor y hy).1 φ ⟨y, mem_connectedComponentIn hy⟩)
  exact (smallBoundaryVolume_eq_tsum_of_isNormCover hp hM hbd eS htor hN μ ν).1

/-- **The two norms agree** when the fundamental group is infinite. -/
theorem smallBoundaryVolume_eq_ofReal_of_infinite (x : M)
    (hinf : Infinite (FundamentalGroup M x))
    (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) M)ᶜ) :
    smallBoundaryVolume μ = ENNReal.ofReal (simplicialVolume μ) := by
  have hM : IsTopologicalManifold (2 + 1) M := IsTopologicalManifold.of_chartedSpace
  obtain ⟨E, _, p, hp, _, _, _⟩ := exists_normCover hor hirr hbd
    (S := (∅ : Set M)) (fun y hy => hy.elim) x hinf
  exact smallBoundaryVolume_eq_ofReal_simplicialVolume hM hbd hp μ

end Manifold3.Additivity
