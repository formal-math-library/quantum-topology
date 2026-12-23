/-
The hyperbolic vertices of the tree of a double with its flip.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.FlipSplitting
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceVertex
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.PieceVertex
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.SeamGroups

/-!
# Lattice vertices of the tree of a double

Let the group of a double extended by the flip split rigidly along a tree into which the tree of
a torus decomposition of the double maps, neighbours going onto neighbours.  Over a vertex of the
decomposition without fibre the piece is hyperbolic, so the stabiliser of its image acts as a
lattice whose cusps are the edges at the image.

## Main results

* `LowDimensionalTopology.Chambers.exists_latticeVertex_flip`
-/

noncomputable section

open Set Function Topology MulAction Hyperbolic Hyperbolic.HalfSpaceModel
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut manifoldBoundary IsPi1Injective)
open LowDimensionalTopology.Splitting (IsRigidSplitting)

namespace LowDimensionalTopology.Chambers

variable {X M : Type} [TopologicalSpace X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] {D : Doubling X M} {a₀ : D.seam} {C : TwoSidedCut M}
  {W : Type} [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W} {small : Set W}
  {fibre : W → D.FlipGroup a₀}

/-- **The lattice of a vertex of the extended group over a hyperbolic piece**, with the edges at
the vertex as its cusps. -/
theorem exists_latticeVertex_flip (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
    (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) (hC : C.surface = ⋃₀ 𝒯)
    {C₀ : TwoSidedCut M} (hflip : D.IsFlipCut a₀ C₀) (hseam : D.seam = manifoldBoundary 3 X)
    (hor : Canon.IsOrientableManifold 3 X) (hbinj : IsPi1Injective (manifoldBoundary 3 X))
    {F : FibrationChoice M}
    (hsp : IsRigidSplitting
      (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range
      T small fibre)
    {ι : Piece (D.base a₀) C.surfaceᶜ → W}
    (hstab : ∀ g v, (SemidirectProduct.inl g : D.FlipGroup a₀) • ι v = ι v ↔ g • v = v)
    {v : Piece (D.base a₀) C.surfaceᶜ} (hv : ι v ∉ small) (hfib : fibre (ι v) = 1)
    (hnone : ∀ t, ¬ IsVertexFibre C F v t)
    {ν : Piece (D.base a₀) C.surfaceᶜ → W}
    (hν : ∀ a, (C.graph (D.base a₀)).Adj v a → T.Adj (ι v) (ν a))
    (hνeq : ∀ g a, g • v = v →
      (SemidirectProduct.inl g : D.FlipGroup a₀) • ν a = ν (g • a)) :
    let χ : D.FlipGroup a₀ →* Multiplicative (ZMod 2) := SemidirectProduct.rightHom
    (χ.ker.subgroupOf (stabilizer (D.FlipGroup a₀) (ι v))).FiniteIndex ∧
    ∃ (ρ : stabilizer (D.FlipGroup a₀) (ι v) →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2))
        (c : W → (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)),
      Injective ρ ∧
      IsTorsionFreeLattice ((χ.ker.subgroupOf (stabilizer (D.FlipGroup a₀) (ι v))).map ρ) ∧
      (∀ a, ∀ g ∈ cuspStab ((χ.ker.subgroupOf (stabilizer (D.FlipGroup a₀) (ι v))).map ρ) a,
        (∀ x, (a (g x)).height = (a x).height) →
          ∃ u, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) u (a x)) ∧
      (∀ w, T.Adj (ι v) w → ∃ k : χ.ker.subgroupOf (stabilizer (D.FlipGroup a₀) (ι v)), k ≠ 1 ∧
        fixedBoundary (ρ k) = {cuspPoint (c w)}) ∧
      (∀ w, T.Adj (ι v) w → ∀ g : stabilizer (D.FlipGroup a₀) (ι v),
        boundaryMap (ρ g) (cuspPoint (c w)) = cuspPoint (c ((g : D.FlipGroup a₀) • w))) ∧
      (∀ w w', T.Adj (ι v) w → T.Adj (ι v) w' → cuspPoint (c w) = cuspPoint (c w') → w = w') ∧
      ∀ H : Subgroup (χ.ker.subgroupOf (stabilizer (D.FlipGroup a₀) (ι v))),
        Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
          ∃ w, T.Adj (ι v) w ∧ ∀ g ∈ H,
            ((g : stabilizer (D.FlipGroup a₀) (ι v)) : D.FlipGroup a₀) • w = w := by
  intro χ
  have hker : χ.ker = (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →*
      D.FlipGroup a₀).range := SemidirectProduct.range_inl_eq_ker_rightHom.symm
  rw [← hker] at hsp
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x, hx, γ, rfl⟩ := exists_rep v
  have hX := (piece_facts hM hirr hbdM h hne hC hx).1
  obtain ⟨H, hH⟩ := (((exists_hyperbolic_or_fibre hM hirr hbdM h hne hC (F := F) hx
    γ)).resolve_left fun ⟨t, ht⟩ => hnone t ht).2
  obtain ⟨f, hadj, -, -, hequiv⟩ := exists_planes_of_rep hM hirr hbdM h hne hC hx γ
  -- the vertex has an edge, as the piece has boundary
  have hedge : ∃ w, T.Adj (ι (Piece.of (cutSet_subset_compl C hx) (qmk γ))) w := by
    have := hX.connectedSpace
    have := hX.isOrientableManifold.1.locallyPathConnectedSpace
    have : PathConnectedSpace ↥(piece C x) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨z, hz⟩ := hX.boundary_nonempty
    exact ⟨_, hν _ (hadj (Piece.of hz (qmk (PathConnectedSpace.somePath (pieceBase hx) z))))⟩
  refine Doubling.exists_latticeVertex_of_piece hker hflip ?_ ?_ hsp hv hfib
    hedge hX H hH
    (pieceHom hx γ) (pieceHom_injective hM hirr hbdM h hne hC hx γ) (fun k => ?_) (ν ∘ f)
    (fun w => hν _ (hadj w)) fun g w => ?_
  · rw [hseam]
    exact hbinj
  · rw [hseam]
    exact commutative_or_dependent_boundary hor
  · rw [hstab]
    exact ⟨fun ⟨g, hg⟩ => hg ▸ pieceHom_smul hx γ g, fun hk => exists_pieceHom_eq hx hk⟩
  · rw [comp_apply, comp_apply, hequiv, hνeq _ _ (pieceHom_smul hx γ g)]

end LowDimensionalTopology.Chambers

end
