import Canon.Other.Proofs.FiniteType.HomologySphere.Filtration
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SplitPair
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Glued
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.HomologySphere

/-!
# A split union presents a connected sum

The split union of two framed links presents, up to oriented homeomorphism, a connected sum of
the two presented manifolds, a homology sphere if both are.

## Main results

* `Canon.SpatialFramedLink.IsSplitUnion.exists_presented_connectedSum`
* `Canon.SpatialFramedLink.IsSplitUnion.exists_isOrientedConnectedSum`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A space homeomorphic to a homology sphere that is a closed oriented manifold is one. -/
theorem OrientedHomologySphere.exists_of_areOrientedHomeomorphic (P : OrientedHomologySphere)
    {N : ClosedOrientedManifold 3} (h : AreOrientedHomeomorphic P.orientation N.orientation) :
    ∃ Q : OrientedHomologySphere, Q.toClosedOrientedManifold = N ∧ Q.toClass = P.toClass := by
  obtain ⟨e, he⟩ := h
  have := P.isIntegralHomologySphere.connectedSpace
  have : ConnectedSpace N.carrier := e.surjective.connectedSpace e.continuous
  have : SecondCountableTopology N.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.carrier
  refine ⟨⟨N, ⟨⟨inferInstance, inferInstance, inferInstance,
    manifoldInterior_eq_univ_of_chartedSpace⟩, inferInstance,
    isOrientableManifold_of_manifoldOrientation N.orientation⟩, fun x => ?_⟩, rfl,
    (Quot.sound ⟨e, he⟩).symm⟩
  have := P.isIntegralHomologySphere.subsingleton_firstHomology (e.symm x)
  exact (MulEquiv.ofBijective (FundamentalGroup.map ⟨e.symm, e.symm.continuous⟩ x)
    (show Bijective (FundamentalGroup.map ⟨e.symm, e.symm.continuous⟩ x) from
      (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.symm.toHomotopyEquiv).fullyFaithfulFunctor
        |>.map_bijective _ _)).abelianizationCongr.toAdditive.toEquiv.subsingleton

namespace SpatialFramedLink

/-- The split union of links presenting two manifolds presents one that is homeomorphic, keeping
orientations, to a connected sum of them. -/
theorem IsSplitUnion.exists_presented_connectedSum {A B L : SpatialFramedLink}
    (h : A.IsSplitUnion B L) {M N : ClosedOrientedManifold 3}
    (hA : A.IsSurgeryPresentation M.orientation) (hB : B.IsSurgeryPresentation N.orientation) :
    ∃ X G : ClosedOrientedManifold 3,
      IsOrientedConnectedSum M.orientation N.orientation X.orientation ∧
        L.IsSurgeryPresentation G.orientation ∧
        AreOrientedHomeomorphic X.orientation G.orientation := by
  obtain ⟨G, i, j, hi, hj, oi, oj, hil, hjl, hG, hL⟩ := h.exists_isGlued_pair hA hB
  have disc : ∀ {X : ClosedOrientedManifold 3} {o : ManifoldOrientation (𝓡 3) X.carrier}
      {g : E → X.carrier}, IsOpenEmbedding g → IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g →
      IsTopologicallyOrientationPreserving (standardOrientation 3) o g →
      IsOrientedDisc o g := fun hg hl ho =>
    .of_isOrientationPreserving hg hl fun v => ho.preservesOrientation
      ((hl v).mdifferentiableAt (by simp)) (bijective_differential (hl v) (by simp))
  let c : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  have hc : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3)
      c.toDiffeomorph := fun v => by
    have hd : differential (𝓡 3) (𝓡 3) c.toDiffeomorph v = (c : E →L[ℝ] E) :=
      PuncturedSum.differential_linear (c : E →L[ℝ] E) v
    rw [hd]
    refine (preservesOrientation_self_iff_det_pos _ (euclideanOrientation 3)).2 ?_
    rw [show (c : E →L[ℝ] E).toLinearMap = (2 : ℝ) • (LinearMap.id : E →ₗ[ℝ] E) from rfl,
      LinearMap.det_smul, LinearMap.det_id]
    positivity
  obtain ⟨X, _, _, _, o, ψ₁, ψ₂, hs⟩ := exists_isOrientedConnectedSumBy (m := 2)
    ((disc hi hil oi).comp_diffeomorph c.toDiffeomorph hc)
    ((disc hj hjl oj).comp_diffeomorph c.toDiffeomorph hc)
  have := hs.t2Space
  have := hs.compactSpace
  let P : ClosedOrientedManifold 3 := { carrier := X, orientation := o }
  exact ⟨P, G, ⟨hA.connectedSpace, hB.connectedSpace, _, _, ψ₁, ψ₂, hs⟩, hL,
    (IsOrientedConnectedSumBy.isGlued_pair (S := P) hs hi hj oi oj (fun v => rfl)
      (fun v => rfl)).areOrientedHomeomorphic hG⟩

/-- The split union of links presenting two homology spheres presents one of the class of their
connected sum. -/
theorem IsSplitUnion.exists_isOrientedConnectedSum {A B L : SpatialFramedLink}
    (h : A.IsSplitUnion B L) {M N : OrientedHomologySphere}
    (hA : A.IsSurgeryPresentation M.orientation) (hB : B.IsSurgeryPresentation N.orientation) :
    ∃ P Q : OrientedHomologySphere,
      IsOrientedConnectedSum M.orientation N.orientation P.orientation ∧
        L.IsSurgeryPresentation Q.orientation ∧ Q.toClass = P.toClass := by
  obtain ⟨X, G, hX, hL, hXG⟩ := h.exists_presented_connectedSum hA hB
  obtain ⟨-, -, i₁, i₂, ψ₁, ψ₂, hs⟩ := id hX
  let P : OrientedHomologySphere :=
    ⟨X, hs.isIntegralHomologySphere M.isIntegralHomologySphere N.isIntegralHomologySphere⟩
  obtain ⟨Q, rfl, hQ⟩ := P.exists_of_areOrientedHomeomorphic hXG
  exact ⟨P, Q, hX, hL, hQ⟩

end SpatialFramedLink

end Canon

end
