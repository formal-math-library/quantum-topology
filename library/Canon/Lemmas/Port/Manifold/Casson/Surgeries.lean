import Canon.Lemmas.Port.Knot.SmoothTube
import Canon.Lemmas.Port.Notions.Knot.Diagram.Projection
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Knot.DiagramExamples
import Canon.Lemmas.Port.Knot.ExampleCurves
import Canon.Lemmas.Port.Manifold.Sphere.HomologySphere
import Canon.Lemmas.Port.Manifold.Surgery.ReciprocalSurgeryExists
import Canon.Lemmas.Port.Manifold.Surgery.SeifertTubeExists
import Canon.Lemmas.Port.Notions.Manifold.Casson.Basic
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation

/-!
# Surgeries on knots in homology spheres

Every surgery with coefficient `1 / n` on a Seifert-framed knot in an oriented homology sphere is
an oriented homology sphere, and every knot in the 3-sphere has a Seifert-framed tube.

## Main results

* `Port.OrientedHomologySphere.exists_isReciprocalGluing`
* `Port.OrientedHomologySphere.exists_isReciprocalSurgery`
* `Port.Knot.exists_isSeifertFramedTube`
-/

noncomputable section

open Topology Module
open scoped Manifold ContDiff

namespace Port

/-- Every surgery with coefficient `1 / n` on a given Seifert-framed tube in an oriented homology
sphere is one. -/
theorem OrientedHomologySphere.exists_isReciprocalGluing (M : OrientedHomologySphere)
    {K : Set M.carrier} {τ : Circle × ℂ → M.carrier}
    (hτ : IsSeifertFramedTube M.orientation K τ) (n : ℤ) :
    ∃ (N : OrientedHomologySphere) (σ : Circle × ℂ → N.carrier) (ψ : M.carrier → N.carrier),
      IsReciprocalGluing M.orientation N.orientation K n τ σ ψ := by
  obtain ⟨N, _, _, _, o', σ, ψ, _, _, h⟩ := IsSeifertFramedTube.exists_isReciprocalGluing hτ n
  exact ⟨⟨{ carrier := N, orientation := o' },
    h.isIntegralHomologySphere M.isIntegralHomologySphere⟩, σ, ψ, h⟩

/-- The standard 3-sphere as an oriented homology sphere. -/
def OrientedHomologySphere.sphere : OrientedHomologySphere :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  ⟨{ carrier := SphereThree, orientation := ManifoldOrientation.sphere 3 },
    isIntegralHomologySphere_sphereThree⟩

/-- Every knot in the 3-sphere has a Seifert-framed tube. -/
theorem Knot.exists_isSeifertFramedTube (K : Knot) :
    ∃ τ, IsSeifertFramedTube OrientedHomologySphere.sphere.orientation K.1.sphereImage τ := by
  obtain ⟨f, he, hs, hd, hK⟩ := K.exists_isSmoothTube
  exact Port.exists_isSeifertFramedTube isIntegralHomologySphere_sphereThree he hs hd hK

end Port

end
