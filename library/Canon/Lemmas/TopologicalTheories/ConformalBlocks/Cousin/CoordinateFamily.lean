/-
Continuous families of coordinates of complex structures.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.MaximalSurface

/-!
# Families of coordinates

Uniform bounds along a family of complex structures on one surface need only that coordinates
of the structures near a parameter tend to those at the parameter in the compact-open sense, in
both directions.

## Main definitions

* `FarTopology.ConformalBlocks.IsCoordinateFamilyNear`: such families of coordinates.
-/

noncomputable section

open Filter Set BordismB
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

variable {P : Type*} [TopologicalSpace P] {S : ClosedOrientedManifold 2}

/-- Holomorphic coordinates `ζ s` of the complex structures `C s` for `s` near `s₀`, which tend to
`ζ s₀` in the compact-open sense together with their inverses. -/
structure IsCoordinateFamilyNear (C : P → ComplexStructure S) (s₀ : P)
    (ζ : P → OpenPartialHomeomorph S.carrier ℂ) : Prop where
  /-- Near the parameter they are holomorphic charts. -/
  mem_maximalAtlas : ∀ᶠ s in 𝓝 s₀, (ζ s : OpenPartialHomeomorph (C s).Curve ℂ) ∈
    IsManifold.maximalAtlas 𝓘(ℂ) ω (C s).Curve
  /-- The inverses tend to that at the parameter. -/
  eventually_symm : ∀ K, IsCompact K → K ⊆ (ζ s₀).target → ∀ O, IsOpen O →
    (ζ s₀).symm '' K ⊆ O → ∀ᶠ s in 𝓝 s₀, K ⊆ (ζ s).target ∧ (ζ s).symm '' K ⊆ O
  /-- The coordinates tend to that at the parameter. -/
  eventually_apply : ∀ K, IsCompact K → K ⊆ (ζ s₀).source → ∀ O, IsOpen O →
    ζ s₀ '' K ⊆ O → ∀ᶠ s in 𝓝 s₀, K ⊆ (ζ s).source ∧ ζ s '' K ⊆ O

end FarTopology.ConformalBlocks

end
