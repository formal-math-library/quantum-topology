import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.Cable.Exists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFillingGroup
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Existence of rational surgeries

Every knot in the three-sphere has a surgery with every coefficient.

## Main results

* `Canon.Knot.exists_isRationalSurgery`
-/

noncomputable section

open Topology

namespace Canon

/-- Every knot has a Hausdorff surgery with every coefficient. -/
theorem Knot.exists_isRationalSurgery (K : Knot) (r : OnePoint ℚ) :
    ∃ (N : Type) (_ : TopologicalSpace N), T2Space N ∧
      IsRationalSurgery K.1.sphereImage r N := by
  obtain ⟨ψ, hψ, hS, hK⟩ := K.exists_seifertTubeLift
  have hτ := hψ.isTube
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have := hτ.locallyPathConnectedSpace_knotExterior
  have : CompactSpace (knotExterior fun p : SolidTorus => tubeMap ψ (p.1, p.2)) :=
    isCompact_iff_compactSpace.1 hτ.isClosed_knotExterior.isCompact
  have he : IsEmbedding (hτ.isTubeFamily.boundaryTorus ()) := (Continuous.isClosedEmbedding
    ((hτ.isEmbedding.continuous.comp SolidTorus.continuous_boundaryMap).subtype_mk _)
    fun _ _ h => SolidTorus.boundaryMap_injective
      (hτ.isEmbedding.injective (congrArg Subtype.val h))).isEmbedding
  obtain ⟨p, q, hpq, hr⟩ : ∃ p q, ∃ h : IsCoprime p q, Slope.ofRat r = Slope.ofCoprime p q h := by
    induction r using OnePoint.rec
    exacts [⟨1, 0, isCoprime_one_left, rfl⟩, ⟨_, _, Rat.isCoprime_num_den _, rfl⟩]
  obtain ⟨N, i, hT, -, hN⟩ := exists_isDehnFilling he hpq
  exact ⟨N, i, hT, _, hψ.isOrientationPreservingTube, hS, hK, hτ.isTubeFamily, by rwa [hr]⟩

end Canon

end
