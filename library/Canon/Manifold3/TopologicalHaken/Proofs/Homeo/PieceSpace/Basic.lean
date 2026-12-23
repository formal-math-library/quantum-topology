/-
The space of a piece as a manifold.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.HakenBoundary
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceProblem
import Canon.Manifold3.TopologicalHaken.Proofs.Orientable
import Canon.Other.Proofs.Manifold.ThreeManifold.Haken

/-!
# The space of a piece as a manifold

The hypotheses on a piece give what the theorems on manifolds ask, and the coordinates of the
points give a homeomorphism of its boundary with the space of its sides, which a homeomorphism of
pieces carries to the other.

## Main definitions and results

* `LowDimensionalTopology.IsPiece.isOrientableManifold`, `LowDimensionalTopology.IsPiece.isIrreducible`,
  `LowDimensionalTopology.IsPiece.isPi1Injective`, `LowDimensionalTopology.IsPiece.isEmpty_sphere`.
* `LowDimensionalTopology.IsPiece.boundaryEquiv`, `LowDimensionalTopology.IsPiece.sideMap`.
* `LowDimensionalTopology.IsPiece.isHaken_of_boundary_eq_empty`: a closed piece is Haken.
-/

open Set Metric Topology
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace)
open Canon (manifoldBoundary IsOrientableManifold IsPi1Injective)

noncomputable section

namespace LowDimensionalTopology.IsPiece

variable {x y : PieceInput}

/-- The space is a manifold. -/
theorem isTopologicalManifold (hx : IsPiece x) : TopManifold.IsTopologicalManifold 3 x.space :=
  hx.isHaken.2.2.1

/-- It is compact. -/
theorem compactSpace (hx : IsPiece x) : CompactSpace x.space :=
  hx.isHaken.1

/-- It is connected. -/
theorem connectedSpace (hx : IsPiece x) : ConnectedSpace x.space :=
  hx.isHaken.2.1

/-- It is path-connected. -/
theorem pathConnectedSpace (hx : IsPiece x) : PathConnectedSpace x.space := by
  have := hx.connectedSpace
  have := hx.isTopologicalManifold.toOther.locallyPathConnectedSpace
  exact pathConnectedSpace_iff_connectedSpace.2 inferInstance

/-- It is orientable. -/
theorem isOrientableManifold (hx : IsPiece x) : IsOrientableManifold 3 x.space :=
  hx.isHaken.2.2.2.1.elim fun o =>
    NormalSurfaces.Haken.isOrientableManifold_of_orientation hx.isTopologicalManifold o

/-- It is irreducible. -/
theorem isIrreducible (hx : IsPiece x) : Canon.IsIrreducible x.space :=
  hx.isHaken.2.2.2.2.1.toOther hx.isTopologicalManifold

/-- Its boundary is injective on fundamental groups. -/
theorem isPi1Injective (hx : IsPiece x) : IsPi1Injective (manifoldBoundary 3 x.space) := by
  have h := hx.pi1Injective
  rw [hx.isTopologicalManifold.boundary_eq_other] at h
  exact h

/-- No component of its boundary is a sphere. -/
theorem isEmpty_sphere (hx : IsPiece x) : ∀ a : manifoldBoundary 3 x.space,
    IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have h := hx.noSphere
  rw [hx.isTopologicalManifold.boundary_eq_other] at h
  exact h

/-- A point is on the boundary when its coordinates are on the sides. -/
theorem mem_manifoldBoundary_iff (hx : IsPiece x) {p : x.space} :
    p ∈ manifoldBoundary 3 x.space ↔ (p : Fin (x.1.1 + 1) → ℝ) ∈ tetrahedraSpace x.sides := by
  rw [tetrahedraSpace_sideList hx.isTopologicalManifold,
    Subtype.val_injective.mem_set_image, hx.isTopologicalManifold.boundary_eq_other]

/-- The sides lie in the space. -/
theorem sides_subset (hx : IsPiece x) : tetrahedraSpace x.sides ⊆ x.space := fun p hp => by
  rw [tetrahedraSpace_sideList hx.isTopologicalManifold] at hp
  obtain ⟨q, -, rfl⟩ := hp
  exact q.2

/-- **The boundary is the space of the sides.** -/
def boundaryEquiv (hx : IsPiece x) :
    manifoldBoundary 3 x.space ≃ₜ tetrahedraSpace x.sides where
  toFun p := ⟨(p.1 : Fin (x.1.1 + 1) → ℝ), hx.mem_manifoldBoundary_iff.1 p.2⟩
  invFun q := ⟨⟨q.1, hx.sides_subset q.2⟩, hx.mem_manifoldBoundary_iff.2 q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem coe_boundaryEquiv (hx : IsPiece x) (p : manifoldBoundary 3 x.space) :
    (hx.boundaryEquiv p : Fin (x.1.1 + 1) → ℝ) = p.1 :=
  rfl

/-- A homeomorphism of pieces on the sides. -/
def sideMap (hx : IsPiece x) (hy : IsPiece y) (h : x.space ≃ₜ y.space) :
    tetrahedraSpace x.sides ≃ₜ tetrahedraSpace y.sides :=
  hx.boundaryEquiv.symm.trans ((h.image _).trans
    ((Homeomorph.setCongr (Canon.image_manifoldBoundary h)).trans hy.boundaryEquiv))

/-- The map on the sides is the homeomorphism. -/
theorem coe_sideMap (hx : IsPiece x) (hy : IsPiece y) (h : x.space ≃ₜ y.space)
    (p : tetrahedraSpace x.sides) (q : x.space) (hq : (q : Fin (x.1.1 + 1) → ℝ) = p) :
    (h q : Fin (y.1.1 + 1) → ℝ) = hx.sideMap hy h p := by
  obtain rfl : q = ⟨p.1, hx.sides_subset p.2⟩ := Subtype.ext hq
  rfl

/-- Without sides the boundary is empty. -/
theorem manifoldBoundary_eq_empty (hx : IsPiece x) (h : sideList x.1 = []) :
    manifoldBoundary 3 x.space = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  have := hx.mem_manifoldBoundary_iff.1 hp
  simp [tetrahedraSpace, h] at this

/-- A closed piece is Haken. -/
theorem isHaken_of_boundary_eq_empty (hx : IsPiece x)
    (hb : manifoldBoundary 3 x.space = ∅) : Canon.IsHaken x.space := by
  have hor := hx.isOrientableManifold
  have hirr := hx.isIrreducible
  obtain ⟨hc, hcon, hM, -, -, S, -, h2, hinc⟩ := hx.isHaken
  have hinc' := Export.isIncompressible_other_of_isTwoSided hinc h2
  obtain ⟨-, hS, -, hcl, hne, -⟩ := hinc
  refine ⟨hc, hcon, hor, hirr, hM.toOther, S, hne, hcl.isCompact, h2.toOther hM hS, hinc',
    hinc'.properlyEmbedded, fun a _ ha => ?_⟩
  have := hinc'.properlyEmbedded.boundary_eq.subset (mem_image_of_mem _ ha)
  rw [hb, inter_empty] at this
  exact this.elim

end LowDimensionalTopology.IsPiece

end
