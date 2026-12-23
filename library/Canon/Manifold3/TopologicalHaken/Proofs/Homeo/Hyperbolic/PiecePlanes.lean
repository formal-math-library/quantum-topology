/-
Free abelian subgroups of rank two of a hyperbolic piece fix a boundary plane.
-/
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.Piece
import Canon.Lemmas.Manifold3.AtoroidalPeripheral
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.HyperbolicPiece
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Pieces

/-!
# Cusp groups fix edges

In a piece with hyperbolic interior a subgroup isomorphic to `ℤ²` lies in a boundary group, so it
fixes a boundary plane of the universal cover.  When the planes go equivariantly to the edges at a
vertex, a subgroup isomorphic to `ℤ²` of the group of the piece fixes such an edge.

## Main results

* `LowDimensionalTopology.exists_plane_fixed`
* `LowDimensionalTopology.exists_neighbour_fixed`
-/

open Hyperbolic MulAction NormalSurfaces.TorusUniqueness
open Canon (Piece manifoldBoundary)
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (peripheralSubgroupB)

noncomputable section

namespace LowDimensionalTopology

variable {X : Type} [TopologicalSpace X] {x₀ : X}

/-- A subgroup isomorphic to `ℤ²` of a piece with hyperbolic interior fixes a boundary plane. -/
theorem exists_plane_fixed (hX : IsToralPiece X)
    (S : CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ) (H : Subgroup (FundamentalGroup X x₀))
    (hH : Nonempty (H ≃* Multiplicative (ℤ × ℤ))) :
    ∃ w : Piece x₀ (manifoldBoundary 3 X), ∀ g ∈ H, g • w = w := by
  have := hX.connectedSpace
  obtain ⟨C, hC, K, hK, hle⟩ :=
    Manifold3.exists_peripheral_of_isAtoroidal (hX.isAtoroidal S) x₀ H hH
  rw [FundamentalGroup.peripheralStructureB,
    (TopManifold.IsTopologicalManifold.ofOther hX.isOrientableManifold.1).boundary_eq_other] at hC
  obtain ⟨a, γ, rfl⟩ := hC
  obtain ⟨t, rfl⟩ := hK
  refine ⟨t • Piece.of a.2 (qmk γ.symm), fun g hg => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hle hg
  have h : y • Piece.of a.2 (qmk γ.symm) = Piece.of a.2 (qmk γ.symm) := by
    rw [Piece.smul_mk_eq_iff]
    have h' := Manifold3.boundaryGroup_eq_peripheralSubgroupB (X := X) (x := x₀) ⟨a, γ.symm⟩
    rw [Path.symm_symm] at h'
    have hy' : y ∈ Manifold3.boundaryGroup (x := x₀) ⟨a, γ.symm⟩ := h'.symm ▸ hy
    exact hy'
  show (t * y * t⁻¹) • t • Piece.of a.2 (qmk γ.symm) = t • Piece.of a.2 (qmk γ.symm)
  rw [mul_smul, mul_smul, inv_smul_smul, h]

/-- Where the planes go equivariantly to neighbours of a vertex, a subgroup isomorphic to `ℤ²` of
the group of the piece fixes a neighbour. -/
theorem exists_neighbour_fixed (hX : IsToralPiece X)
    (S : CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ) {O V : Type*} [Group O] [MulAction O V]
    (φ : FundamentalGroup X x₀ →* O) (hφ : Function.Injective φ) {T : SimpleGraph V} {v : V}
    (f : Piece x₀ (manifoldBoundary 3 X) → V) (hadj : ∀ w, T.Adj v (f w))
    (hf : ∀ g w, f (g • w) = φ g • f w) (H : Subgroup O) (hle : H ≤ φ.range)
    (hH : Nonempty (H ≃* Multiplicative (ℤ × ℤ))) :
    ∃ w, T.Adj v w ∧ ∀ g ∈ H, g • w = w := by
  obtain ⟨e⟩ := hH
  have hmap : (H.comap φ).map φ = H := Subgroup.map_comap_eq_self hle
  obtain ⟨w, hw⟩ := exists_plane_fixed hX S (H.comap φ)
    ⟨(((H.comap φ).equivMapOfInjective φ hφ).trans (MulEquiv.subgroupCongr hmap)).trans e⟩
  refine ⟨f w, hadj w, fun g hg => ?_⟩
  obtain ⟨g, rfl⟩ := hle hg
  rw [← hf, hw g hg]

end LowDimensionalTopology
