import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BallPiece
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Parts
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge

/-!
# No spheres in the parts of the edge of a taut piece

A sphere in the edge of a piece in which spheres bound balls is the whole edge, as the piece is
then a ball. In a taut piece it lies in neither part, as the parts have one Euler characteristic.

## Main results

* `Canon.Sutured.Piece.eq_edge_of_homeomorph_sphere`
* `Canon.Sutured.Piece.IsTaut.sphereFree_rPlus`, `Canon.Sutured.Piece.IsTaut.sphereFree_rMinus`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N}

/-- A sphere in the edge of a piece in which spheres bound balls is the whole edge. -/
theorem eq_edge_of_homeomorph_sphere (hb : Chartwise.SpheresBoundBalls {x | 0 < P.height x})
    {S : Set N} (hS : S ⊆ P.edge) (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    S = P.edge := by
  have hconn := isPathConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (M := EuclideanSpace ℝ (Fin 3)) (by simp)) 0 zero_le_one
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 hconn.isConnected
  have hSc : IsConnected S :=
    isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)
  have hScp : IsCompact S := isCompact_iff_compactSpace.2 e.symm.compactSpace
  obtain ⟨x, hx⟩ := hSc.nonempty
  have hC : connectedComponentIn P.edge x = S := by
    refine (hSc.isPreconnected.subset_connectedComponentIn hx hS).antisymm' fun y hy => ?_
    let S' : Set P.edge := Subtype.val ⁻¹' S
    let e' : S' ≃ₜ S :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun y => ⟨⟨y.1, hS y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcl : IsClopen S' := ⟨hScp.isClosed.preimage continuous_subtype_val,
      isOpen_of_homeomorph_sphere P.hasPlaneCharts_edge (e'.trans e)⟩
    rw [connectedComponentIn_eq_image (hS hx)] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    exact hcl.connectedComponent_subset (show (⟨x, hS hx⟩ : P.edge) ∈ S' from hx) hy'
  have hE : IsPreconnected P.edge := by
    obtain ⟨d⟩ := P.isCompactSide.nonempty_homeomorph_closedBall hb (show P.height x = 0 from hS hx)
      ⟨(Homeomorph.setCongr hC).trans e⟩
    have hxs : x ∈ P.side := (show P.height x = 0 from hS hx).ge
    have hside : connectedComponentIn {y | 0 ≤ P.height y} x = P.side :=
      (connectedComponentIn_subset _ _).antisymm
        (P.isConnected.isPreconnected.subset_connectedComponentIn hxs subset_rfl)
    let q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ {y // 0 ≤ P.height y} :=
      d.symm.trans (Homeomorph.setCongr hside)
    obtain ⟨_, -, -, hbd, -⟩ := P.isCompactSide.exists_sideManifold
    have himg := image_manifoldBoundary (n := 3) q
    rw [hbd] at himg
    have hbc : IsPreconnected (manifoldBoundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
      IsInducing.subtypeVal.isPreconnected_image.1 (by
        rw [show Subtype.val '' manifoldBoundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) =
          sphere 0 1 from Set.ext fun y => ⟨fun ⟨z, hz, hzy⟩ => hzy ▸
            mem_sphere_zero_iff_norm.2 (mem_manifoldBoundary_closedBall_iff.1 hz),
          fun hy => ⟨⟨y, sphere_subset_closedBall hy⟩,
            mem_manifoldBoundary_closedBall_iff.2 (mem_sphere_zero_iff_norm.1 hy), rfl⟩⟩]
        exact hconn.isConnected.isPreconnected)
    have := (hbc.image q q.continuous.continuousOn).image Subtype.val
      continuous_subtype_val.continuousOn
    rw [himg] at this
    convert this using 1
    ext y
    exact ⟨fun hy => ⟨⟨y, (show P.height y = 0 from hy).ge⟩, hy, rfl⟩,
      by rintro ⟨z, hz, rfl⟩; exact hz⟩
  exact hC.symm.trans (hE.connectedComponentIn (hS hx))

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A sphere component of a part of the edge bounded by the sutures is off them. -/
private theorem notMem_of_sphere {R : Set N} (hM : IsTopologicalManifoldWithBoundary 2 R)
    (hB : manifoldBoundary 2 R = {x : R | (x : N) ∈ P.sutures}) {x y : N}
    (e : connectedComponentIn R x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hy : y ∈ connectedComponentIn R x) : y ∉ P.sutures := fun h => by
  have := hM.locallyPathConnectedSpace
  have hx : x ∈ R := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  have hsub := connectedComponentIn_subset R x
  have hrange : range (inclusion hsub) = connectedComponent (⟨x, hx⟩ : R) := by
    rw [range_inclusion, connectedComponentIn_eq_image hx]
    exact Subtype.val_injective.preimage_image _
  have hι : IsOpenEmbedding (inclusion hsub) :=
    ⟨IsEmbedding.inclusion hsub, hrange ▸ isOpen_connectedComponent⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hmem : e ⟨y, hy⟩ ∈ manifoldBoundary 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [← image_manifoldBoundary e]
    refine mem_image_of_mem _ ?_
    rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding hι, hB]
    exact h
  rw [manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace] at hmem
  exact hmem

/-- With spheres bounding balls and balanced parts no component of either part is a sphere. -/
private theorem sphereFree_part (hP : P.IsTaut) {R R' : Set N}
    (hM : IsTopologicalManifoldWithBoundary 2 R)
    (hB : manifoldBoundary 2 R = {x : R | (x : N) ∈ P.sutures}) (hR : R ⊆ P.edge)
    (hR' : R' ⊆ P.edge) (hI : R ∩ R' = P.sutures)
    (hχ : eulerCharacteristic R = eulerCharacteristic R') : SphereFree R := fun x _ => ⟨fun e => by
  have heq := eq_edge_of_homeomorph_sphere hP.spheresBoundBalls
    ((connectedComponentIn_subset R x).trans hR) e
  have hRe : R = P.edge := hR.antisymm (heq ▸ connectedComponentIn_subset R x)
  have : IsEmpty R' := ⟨fun y => notMem_of_sphere hM hB e (heq.symm ▸ hR' y.2)
    (hI ▸ ⟨hRe.symm ▸ hR' y.2, y.2⟩)⟩
  have h0 : eulerCharacteristic R' = 0 := hasEulerChar_of_isEmpty.eulerCharacteristic_eq
  have h2 : eulerCharacteristic R = 2 := by
    rw [eulerCharacteristic_eq_of_homotopyEquiv
      (((Homeomorph.setCongr (hRe.trans heq.symm)).trans e).toHomotopyEquiv),
      eulerCharacteristic_sphere _ (m := 1) (by simp)]
    norm_num
  omega⟩

/-- No component of `R₊` of a taut piece is a sphere. -/
theorem IsTaut.sphereFree_rPlus (hP : P.IsTaut) : SphereFree P.rPlus :=
  sphereFree_part hP (isTopologicalManifoldWithBoundary_rPlus P).1
    (isTopologicalManifoldWithBoundary_rPlus P).2 (fun _ h => h.1) (fun _ h => h.1)
    P.rPlus_inter_rMinus hP.balanced

/-- No component of `R₋` of a taut piece is a sphere. -/
theorem IsTaut.sphereFree_rMinus (hP : P.IsTaut) : SphereFree P.rMinus :=
  sphereFree_part hP (isTopologicalManifoldWithBoundary_rMinus P).1
    (isTopologicalManifoldWithBoundary_rMinus P).2 (fun _ h => h.1) (fun _ h => h.1)
    ((inter_comm _ _).trans P.rPlus_inter_rMinus) hP.balanced.symm

end Canon.Sutured.Piece

end
