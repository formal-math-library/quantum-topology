/-
Proof of Waldhausen's theorem on Haken manifolds.
-/
import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Bridge.Proofs.Manifold.Peripheral
import Canon.Bridge.Proofs.Manifold3.SufficientlyLarge
import Canon.Manifold3.Waldhausen.Proofs.Existence
import Canon.Manifold3.Waldhausen.Statements
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Assembly

/-!
# Waldhausen's theorem: proof

The statement is carried to the other part of the library's notions, where existence and uniqueness are proved.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- Waldhausen's theorem.

Route: Waldhausen's proof, with both manifolds Haken in the other part of the library by
`Manifold3.IsHaken.toOther`. Moise's theorem gives smooth models (`Canon.IsHaken.exists_sideModel`,
`Canon.IsHaken.exists_surfaceModel`), the sphere theorem makes their second homotopy vanish
(`Canon.IsIrreducible.subsingleton_piTwo`), and Haken's finiteness of hierarchies is
`Canon.Chartwise.not_forall_isStageChain_univ`. Existence is
`Canon.exists_homeomorph_inducing_of_isHaken_all`, which also covers interval bundles: the theorem
of Dehn, Nielsen and Baer on surfaces (`Canon.exists_homeomorph_inducing`), extended along a
hierarchy (`Canon.Chartwise.isPeripherallyRigid_of_chains`). Uniqueness, homeomorphisms inducing the
same isomorphism being isotopic, is `Canon.areIsotopic_of_isHaken`: a surface and its image are made
equal with the loop theorem (`Canon.exists_smooth_levelDisc`) and by pushes across the products
between them (`Canon.Crossing.PieceRegion.exists_isFilling`), Baer's theorem
(`Canon.isIsotopicToIdRel_of_inner`) makes the map the identity on the surface, and the Alexander
trick on balls ends the induction (`Canon.Chartwise.isIsotopicallyRigid_of_chains`). Departures: the
proofs beneath work on smooth models in place of piecewise linear ones and compare path classes in
place of deforming a homotopy equivalence. -/
theorem exists_homeomorph_inducing_of_isHaken_proved.{u, v, w}
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    (N : Type v) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    [CompactSpace N] [ConnectedSpace N]
    (hM : IsHaken M) (hN : IsHaken N)
    (hMb : IsPi1Injective (TopManifold.boundary 3 M))
    (hNb : IsPi1Injective (TopManifold.boundary 3 N))
    (x : M) (y : N) (φ : FundamentalGroup N y ≃* FundamentalGroup M x)
    (hφ : Set.image (Set.image (Subgroup.map φ.toMonoidHom))
        (FundamentalGroup.peripheralStructureB 3 N y) =
      FundamentalGroup.peripheralStructureB 3 M x) :
    (∃ (h : N ≃ₜ M) (γ : Path (h y) x), ∀ g : FundamentalGroup N y,
        φ g = FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map (h : C(N, M)) y g)) ∧
      ((¬ ∃ (F : Type w) (_ : TopologicalSpace F) (p : M → F),
          TopManifold.IsTopologicalManifold 2 F ∧ IsIBundle p) →
        ∀ h₁ h₂ : N ≃ₜ M,
          (∃ γ : Path (h₁ y) (h₂ y), ∀ g : FundamentalGroup N y,
            FundamentalGroup.map (h₂ : C(N, M)) y g =
              FundamentalGroup.fundamentalGroupMulEquivOfPath γ
                (FundamentalGroup.map (h₁ : C(N, M)) y g)) →
          h₁.IsotopicB h₂) := by
  have hM3 : TopManifold.IsTopologicalManifold 3 M :=
    IsSufficientlyLarge.isTopologicalManifold_three hM.2.2.2
  have hN3 : TopManifold.IsTopologicalManifold 3 N :=
    IsSufficientlyLarge.isTopologicalManifold_three hN.2.2.2
  have hM₀ : Canon.IsPi1Injective (Canon.manifoldBoundary 3 M) := hM3.boundary_eq_other ▸ hMb
  have hN₀ : Canon.IsPi1Injective (Canon.manifoldBoundary 3 N) := hN3.boundary_eq_other ▸ hNb
  obtain ⟨h, hh⟩ := Canon.exists_homeomorph_inducing_of_isHaken_all hM.toOther hN.toOther hM₀ hN₀
    φ ((Canon.preservesPeripheralStructure_iff hM3 hN3 φ).2 hφ)
  exact ⟨⟨h, hh⟩, fun hI h₁ h₂ hh₁ => (Canon.areIsotopic_of_isHaken hN.toOther hN₀
    (fun hB => hI hB.exists_isIBundle) h₁ h₂ hh₁).isotopicB⟩

end Manifold3
