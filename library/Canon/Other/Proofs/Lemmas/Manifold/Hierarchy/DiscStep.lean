import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutBalls
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutSurface
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.CutCap
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface

/-!
# A disc cut of a compact side makes its edge simpler

Cutting a compact side along a meridian disc gives a compact side inside it. If the rim bounds no
disc in the edge, the weight of the edge drops.

## Main results

* `Canon.Chartwise.IsHandleCut.isCompactSide`
* `Canon.Chartwise.IsHandleCut.surfaceWeight_zeros_lt`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A disc cut of a compact side is a compact side. -/
theorem IsHandleCut.isCompactSide (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e)
    (hh : IsCompactSide h) : IsCompactSide h₁ where
  contMDiff := hc.contMDiff
  regular := hc.regular
  isCompact := hh.isCompact.of_isClosed_subset
    (isClosed_le continuous_const hc.contMDiff.continuous) fun _ hx => hc.nonneg_of_nonneg he hx

/-- A component of a closed surface with one homomorphism to `ℤ/2` is a sphere. -/
theorem nonempty_connectedComponent_homeomorph_sphere {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] (hY : IsTopologicalManifoldWithBoundary 2 Y) (y : Y)
    (hb : manifoldBoundary 2 (connectedComponent y) = ∅)
    (h1 : homTwoCard (connectedComponent y) = 1) :
    Nonempty (connectedComponent y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := hY.locallyPathConnectedSpace
  have := isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := y)).isCompact
  have := isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := y))
  exact nonempty_homeomorph_sphere_of_homTwoCard_eq_one
    (hY.of_isOpenEmbedding isOpen_connectedComponent.isOpenEmbedding_subtypeVal) hb h1

/-- Cutting along a disc whose rim bounds no disc in the edge lowers the weight of the edge. -/
theorem IsHandleCut.surfaceWeight_zeros_lt (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e)
    (hh : IsCompactSide h)
    (hno : ¬ BoundsDiscIn {x | h x = 0} ((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1)) :
    surfaceWeight {x // h₁ x = 0} < surfaceWeight {x // h x = 0} := by
  have hh₁ := hc.isCompactSide he hh
  have hX := isTopologicalManifoldWithBoundary_zeros hh.contMDiff hh.regular hh.isCompact_zeros
  have hY := isTopologicalManifoldWithBoundary_zeros hc.contMDiff hc.regular hh₁.isCompact_zeros
  have hb := manifoldBoundary_zeros_eq_empty hc.contMDiff hc.regular
  have : CompactSpace {x // h x = 0} := isCompact_iff_compactSpace.1 hh.isCompact_zeros
  have : CompactSpace {x // h₁ x = 0} := isCompact_iff_compactSpace.1 hh₁.isCompact_zeros
  have : CompactSpace ↥{x | h₁ x = 0} := isCompact_iff_compactSpace.1 hh₁.isCompact_zeros
  obtain ⟨c, hco, j, p, q, hjo, hne, hr, hp, hq, hrest, -⟩ := hc.exists_cutCap he
  have hint : ∀ y : {x // h₁ x = 0}, y ∈ manifoldInterior 2 {x // h₁ x = 0} := fun y =>
    (compl_empty_iff.1 hb).symm ▸ mem_univ y
  refine (⟨hjo, hne, hint p, hint q, hr, hp, hq⟩ : IsCutAndCap hco j p q).surfaceWeight_lt hX hY
    (fun hd => hno ?_) fun y hy h1 => nonempty_connectedComponent_homeomorph_sphere hY y hy h1
  obtain ⟨d, hd₁, -, hd₃⟩ := hd
  refine ⟨Subtype.val ∘ d, IsEmbedding.subtypeVal.comp hd₁, fun x ⟨z, hz⟩ => hz ▸ (d z).2, ?_⟩
  rw [image_comp, hd₃]
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    by_contra hx
    exact (hrest w).2 hx hw
  · intro hx
    have h0 : h x = 0 := by
      obtain ⟨z, hz, rfl⟩ := hx
      have hsrc : (z, (0 : ℝ)) ∈ e.source :=
        he.disc_subset ⟨sphere_subset_closedBall hz, rfl⟩
      exact (he.eq_zero_iff _ hsrc).2 (mem_sphere_zero_iff_norm.1 hz)
    exact ⟨⟨x, h0⟩, not_not.1 fun hw => (hrest ⟨x, h0⟩).1 hw hx, rfl⟩

end Canon.Chartwise
