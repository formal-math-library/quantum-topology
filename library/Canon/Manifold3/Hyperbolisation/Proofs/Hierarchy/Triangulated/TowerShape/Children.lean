/-
The shape of the cusp part survives a normal cut.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.ChildAnnulus
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.ChildOuter
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.ChildRectangle
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.ChildTorus

/-!
# The shape after a cut

A normal cut that misses the corners of the cusp part cuts tori into annuli, annuli into annuli or
rectangles and rectangles into rectangles, keeps the cusp part injective, and leaves boundary of
every piece outside it.

## Main results

* `Manifold3.Hyperbolisation.isTowerShape_child`: the shape of a piece.
-/

noncomputable section

open Set Function Topology Filter Geometry Geometry.SimplicialComplex TopManifold Canon

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A S C L P H : Set E}
  {A' : Set (E × ℝ)}

/-- **A piece of a normal cut has the shape.** -/
theorem isTowerShape_child (hl : IsTowerLevel A C L P) (hs : IsTowerShape A C L)
    (hconn : IsConnected A) (hband : IsPolyhedralBand A S H) (hn : IsNormalCut A C L S)
    (hfin : (L ∩ S).Finite)
    (hcorner : Disjoint (S ∩ L) (closure ((C ∩ outerBoundary A C) \ L)))
    (hA' : IsBandCut A S A') (x : A') :
    IsTowerShape (connectedComponentIn A' x)
      (connectedComponentIn A' x ∩ (A' ∩ Prod.fst ⁻¹' C))
      (connectedComponentIn A' x ∩ (A' ∩ Prod.fst ⁻¹' newSides C L S)) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1
    (GluingSpines.isCompact_of_isCompactPolyhedron hl.isCompactPolyhedron)
  have : ConnectedSpace A := isConnected_iff_connectedSpace.1 hconn
  obtain ⟨W, _, p, hW⟩ := hl.isManifold.toOther.exists_isUniversalCover
  have hall : ∀ y ∈ A' ∩ Prod.fst ⁻¹' C, IsChildShape A' C L S y := fun y hy => by
    rcases hs.cusp_cases y.1 hy.2 with ⟨hd, ⟨φ⟩⟩ | ⟨φ, hφ⟩ | ⟨φ, hφ⟩
    exacts [isChildShape_torus hl hconn hband hA' hn hfin hW hy hd φ,
      isChildShape_annulus hl hconn hband hA' hn hfin hW hy φ hφ,
      isChildShape_rectangle hl hconn hband hA' hn hfin hcorner hW hy φ hφ]
  have : LocallyConnectedSpace A' := by
    have := hA'.isManifold.toOther.locallyPathConnectedSpace
    infer_instance
  set U := connectedComponentIn A' x
  set C' := A' ∩ Prod.fst ⁻¹' C
  set L' := A' ∩ Prod.fst ⁻¹' newSides C L S
  have hUA : U ⊆ A' := connectedComponentIn_subset _ _
  have hU : IsClopen (Subtype.val ⁻¹' U : Set A') := by
    rw [show (Subtype.val ⁻¹' U : Set A') = connectedComponent x by
      rw [show U = _ from connectedComponentIn_eq_image x.2,
        preimage_image_eq _ Subtype.val_injective]]
    exact isClopen_connectedComponent
  have hout : outerBoundary U (U ∩ C') = U ∩ outerBoundary A' C' := outerBoundary_inter hU hUA
    (GluingSpines.isCompact_of_isCompactPolyhedron hA'.isCompactPolyhedron).isClosed
  refine ⟨fun y hy => ?_, isPi1Injective_child hs.injective hA' (fun y hy => (hall y hy).2) x,
    Or.inl (not_setBoundary_subset_cusp hl hconn hband hA' x)⟩
  obtain ⟨hyU, hyC⟩ := hy
  have hKU : connectedComponentIn C' y ⊆ U := by
    rw [show U = connectedComponentIn A' y from connectedComponentIn_eq hyU]
    exact connectedComponentIn_mono y inter_subset_left
  have hK : connectedComponentIn (U ∩ C') y = connectedComponentIn C' y :=
    Subset.antisymm (connectedComponentIn_mono y inter_subset_right)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hyC) fun z hz => ⟨hKU hz, connectedComponentIn_subset _ _ hz⟩)
  rw [hout, hK]
  rcases (hall y hyC).1 with ⟨hd, hφ⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · exact Or.inl ⟨hd.mono_right (union_subset_union inter_subset_right inter_subset_right), hφ⟩
  · exact Or.inr (Or.inl ⟨e, fun z =>
      ⟨(and_iff_right (hKU (e z).2)).trans (he z).1, (and_iff_right (hKU (e z).2)).trans (he z).2⟩⟩)
  · exact Or.inr (Or.inr ⟨e, fun z =>
      ⟨(and_iff_right (hKU (e z).2)).trans (he z).1, (and_iff_right (hKU (e z).2)).trans (he z).2⟩⟩)

end Manifold3.Hyperbolisation
