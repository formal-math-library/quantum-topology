import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Bridge.Proofs.Hyperbolic.Truncation
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.Interior
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core

/-!
# A finite volume hyperbolic manifold is the interior of a compact manifold

When the horoball neighbourhoods of the cusps are removed from a complete hyperbolic manifold of
finite volume, the compact manifold that is left has interior homeomorphic to the whole manifold.

Route: Thurston, Chapter 5, the cusps of the thick–thin decomposition and the stretching of their
ends.

## Main results

* `Manifold3.GromovThurston.exists_compact_with_interior_homeomorph`: the compact manifold.
-/

noncomputable section

open Set Topology TopManifold
open scoped MatrixGroups

universe u

namespace Manifold3.GromovThurston

/-- The part of the orbit space of a horoball truncation below the tori is the interior of the
truncation and is homeomorphic to the whole orbit space. -/
theorem exists_truncation_interior_homeomorph {ι M : Type*} [TopologicalSpace M] [Finite ι]
    {Γ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
    {h : ι → ℝ} {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3}
    {e : ι → Canon.Torus → M} (H : Canon.IsHoroballTruncationBy Γ g h a b j e) :
    Canon.IsTopologicalManifoldWithBoundary 3 M ∧
      Nonempty (Canon.manifoldInterior 3 M ≃ₜ
        MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3) := by
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  obtain ⟨φ, hφs, hφt, -⟩ := H.exists_coreInclusion hE
  obtain ⟨hman, hint, -⟩ := H.isManifold_and_manifoldInterior_eq hE
  obtain ⟨Φ, -⟩ := Canon.IsHoroballTruncationBy.exists_openCore_homeomorph hE
  exact ⟨hman, ⟨((Homeomorph.setCongr (hint.trans hφs.symm)).trans
    (φ.toHomeomorphSourceTarget.trans (Homeomorph.setCongr hφt))).trans Φ⟩⟩

/-- **A complete hyperbolic 3-manifold of finite volume is the interior of a compact one.** -/
theorem exists_compact_with_interior_homeomorph {X : Type u} [TopologicalSpace X]
    (S : Hyperbolic.CompleteStructure X) (hΓ : S.Γ ≤ Hyperbolic.orientationPreserving)
    (hvol : S.volume ≠ ⊤) (hX : Nonempty (ROrientation ℤ 3 X)) :
    ∃ (M : Type u) (_ : TopologicalSpace M), CompactSpace M ∧ IsTopologicalManifold 3 M ∧
      Nonempty (↥(TopManifold.boundary 3 M)ᶜ ≃ₜ X) ∧
      Nonempty (ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ) := by
  obtain ⟨k, ⟨c⟩⟩ := S.exists_cuspBasis_of_le hΓ hvol.lt_top
  obtain ⟨g, a, b, M₀, e, H, -⟩ := c.exists_isHoroballTruncationBy
  obtain ⟨hman₀, ⟨Φ⟩⟩ := exists_truncation_interior_homeomorph H
  have := H.compactSpace
  let f : ↥(S.otherHomeomorph ⁻¹' M₀) ≃ₜ M₀ := S.otherHomeomorph.sets rfl
  have hman : IsTopologicalManifold 3 ↥(S.otherHomeomorph ⁻¹' M₀) :=
    .ofOther (hman₀.of_homeomorph f.symm)
  have e₃ : ↥(TopManifold.boundary 3 ↥(S.otherHomeomorph ⁻¹' M₀))ᶜ ≃ₜ X :=
    ((Homeomorph.setCongr hman.compl_boundary_eq_other).trans
      (Canon.manifoldInteriorHomeomorph 3 f)).trans (Φ.trans S.otherHomeomorph.symm)
  obtain ⟨μ⟩ := hX
  exact ⟨_, inferInstance, f.symm.compactSpace, hman, ⟨e₃⟩,
    ROrientation.nonempty_of_homeomorph (d := 2) e₃.symm μ⟩

end Manifold3.GromovThurston

end
