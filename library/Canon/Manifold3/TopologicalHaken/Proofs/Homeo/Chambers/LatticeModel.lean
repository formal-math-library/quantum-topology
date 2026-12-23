/-
Models of the hyperbolic vertices of the tree of a double with its flip.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.LatticeFlipVertex
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticeChamber

/-!
# Models at the hyperbolic vertices of the tree of a double

Over a vertex of the decomposition of a double without fibre the vertex of the tree of the
extended group has a standard model of a lattice vertex with all ends glued, once the edges have
marked ends with their parities and finitely many orbits.

## Main results

* `LowDimensionalTopology.Chambers.exists_latticeKindModel_flip`
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Canon (Piece TwoSidedCut manifoldBoundary IsPi1Injective)
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Refuter
open LowDimensionalTopology.Splitting (IsRigidSplitting)

namespace LowDimensionalTopology.Chambers

variable {X M : Type} [TopologicalSpace X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] {D : Doubling X M} {a₀ : D.seam} {C : TwoSidedCut M}
  {W : Type} [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W} {small : Set W}
  {fibre : W → D.FlipGroup a₀}

/-- **A vertex of the extended group over a hyperbolic piece has a lattice model.** -/
theorem exists_latticeKindModel_flip (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
    (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) (hC : C.surface = ⋃₀ 𝒯)
    {C₀ : TwoSidedCut M} (hflip : D.IsFlipCut a₀ C₀) (hseam : D.seam = manifoldBoundary 3 X)
    (hor : Canon.IsOrientableManifold 3 X) (hbinj : IsPi1Injective (manifoldBoundary 3 X))
    {F : FibrationChoice M}
    (hsp : IsRigidSplitting
      (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range
      T small fibre)
    (hfinE : ∃ s : Finset (W × W), ∀ x y, T.Adj x y → ∃ g : D.FlipGroup a₀, (g • x, g • y) ∈ s)
    (hO : Group.IsFinitelyPresented (D.FlipGroup a₀))
    (hmark : ∀ a b, T.Adj a b → ∃ m : MarkedEnd (D.FlipGroup a₀), m.Injective ∧
      m.range = stabilizer (D.FlipGroup a₀) a ⊓ stabilizer (D.FlipGroup a₀) b ∧
      IsEvenEnd SemidirectProduct.rightHom m)
    {ι : Piece (D.base a₀) C.surfaceᶜ → W}
    (hstab : ∀ g v, (SemidirectProduct.inl g : D.FlipGroup a₀) • ι v = ι v ↔ g • v = v)
    {v : Piece (D.base a₀) C.surfaceᶜ} (hv : ι v ∉ small) (hfib : fibre (ι v) = 1)
    (hnone : ∀ t, ¬ IsVertexFibre C F v t)
    {ν : Piece (D.base a₀) C.surfaceᶜ → W}
    (hν : ∀ a, (C.graph (D.base a₀)).Adj v a → T.Adj (ι v) (ν a))
    (hνeq : ∀ g a, g • v = v →
      (SemidirectProduct.inl g : D.FlipGroup a₀) • ν a = ν (g • a)) :
    ∃ N : VertexModel T (SemidirectProduct.rightHom : D.FlipGroup a₀ →* Multiplicative (ZMod 2))
        (ι v),
      N.glued = N.vertex.ends ∧ IsLatticeKindModel N ∧
      ∀ sm : Prop, ¬ sm → IsStandardVertex { N.vertex with ends := N.glued } sm :=
  have hker : (SemidirectProduct.rightHom : D.FlipGroup a₀ →* Multiplicative (ZMod 2)).ker =
      (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range :=
    SemidirectProduct.range_inl_eq_ker_rightHom.symm
  exists_latticeKindModel (χ := SemidirectProduct.rightHom) (hker ▸ hsp) hv hfib hfinE hO hmark
    (exists_latticeVertex_flip hM hirr hbdM h hne hC hflip hseam hor hbinj hsp hstab hv hfib
      hnone hν hνeq)

end LowDimensionalTopology.Chambers

end
