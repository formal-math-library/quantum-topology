import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.BoundaryBand
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FacePiece
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleChart

/-!
# Ideal triangles and the model triangle

The one face of a triangulated ideal triangle is covered by the disc with three marked points
bijectively off the marked points, so the punctured triangle is diffeomorphic to the punctured
model by an orientation preserving map.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open SmoothDisc

/-- A triangulated ideal triangle is diffeomorphic, away from the marked points and with its
orientation, to the disc with three marked points. -/
theorem MarkedSurface.IsIdealTriangle.exists_diffeomorph_model {S : MarkedSurface}
    (h : S.IsIdealTriangle) (T : IdealTriangulation S) :
    ∃ d : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) (discSurface trianglePoints).punctured S.punctured (⊤ : ℕ∞),
      IsOrientationPreserving (discSurface trianglePoints).puncturedOrientation
        S.puncturedOrientation d := by
  set P := discSurface trianglePoints
  obtain ⟨hF, hside⟩ := h.numFaces_eq_one_and_side_injective T
  set f : Fin T.numFaces := ⟨0, by omega⟩
  obtain ⟨π, hπc, hrange, hmk, hd, hopen, hedge⟩ := T.exists_facePiece f
    fun m => (T.exists_halfBand (f, m)).some
  have hface := h.bijOn_face T f
  -- an open face misses the edges on its sides
  have hdisj : ∀ k, Disjoint (T.openFace f) (T.edge (T.side f k)).inner := fun k => by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, e⟩ := (T.face_side f k).surjOn hx'
    obtain rfl := hface.injOn (stdTriangleSide_subset k hb) (stdTriangleInterior_subset ha) e
    exact (stdTriangleSide_subset_boundary k hb).2 ha
  have hcases : ∀ z : P.punctured, z.1 ∈ P.interior ∨ ∃ k, z.1 ∈ (triangleEdge k).inner :=
    fun z => by
    by_cases hz : z.1 ∈ P.interior
    · exact .inl hz
    · obtain ⟨k, hk⟩ := exists_mem_triangleSide
        ((SmoothDisc.norm_val_le z.1).eq_of_not_lt (discSurface.mem_interior_iff.not.1 hz)) z.2
      exact .inr ⟨k, (inner_triangleEdge k).symm ▸ hk⟩
  have hbij : Bijective (MarkedSurface.puncturedMap hmk) := by
    refine ⟨fun z w e => Subtype.ext ?_, fun y => ?_⟩
    · have e' : π z.1 = π w.1 := congrArg Subtype.val e
      rcases hcases z with hz | ⟨k, hz⟩ <;> rcases hcases w with hw | ⟨l, hw⟩
      · exact hopen.injOn hz hw e'
      · exact ((hdisj l).notMem_of_mem_left (hopen.mapsTo hz) (e' ▸ (hedge l).mapsTo hw)).elim
      · exact ((hdisj k).notMem_of_mem_left (hopen.mapsTo hw)
          (e'.symm ▸ (hedge k).mapsTo hz)).elim
      · obtain rfl : k = l := hside f <| by
          by_contra hne
          exact (T.edge_disjoint hne).notMem_of_mem_left ((hedge k).mapsTo hz)
            (e' ▸ (hedge l).mapsTo hw)
        exact (hedge k).injOn hz hw e'
    · obtain ⟨z, hz⟩ : y.1 ∈ range π := by
        rw [hrange]
        exact hface.surjOn (mem_univ _)
      exact ⟨⟨z, fun hm => y.2 (hz ▸ (hmk z).2 hm)⟩, Subtype.ext hz⟩
  have hsmooth := MarkedSurface.contMDiff_puncturedMap hmk fun z hz => (hd z hz).1
  have hpres := MarkedSurface.isOrientationPreserving_puncturedMap hmk (fun z hz => (hd z hz).1)
    fun z hz => (hd z hz).2
  let φ : P.punctured ≃ₜ S.punctured :=
    (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed hsmooth.continuous
      (MarkedSurface.isClosedMap_puncturedMap hmk hπc)
  exact ⟨{ toEquiv := φ.toEquiv
           contMDiff_toFun := hsmooth
           contMDiff_invFun := contMDiff_symm_of_bijective_mfderiv φ hsmooth
             fun x => (hpres x).bijective }, hpres⟩

end Canon
