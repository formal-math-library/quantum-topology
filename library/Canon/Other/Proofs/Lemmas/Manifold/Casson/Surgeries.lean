import Canon.Other.Proofs.Lemmas.Knot.SmoothTube
import Canon.Other.Proofs.Lemmas.Knot.Trefoil.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.HomologySphere
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ReciprocalSurgeryExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Manifold.Casson.Basic
import Canon.Other.Proofs.Manifold.SphereOrientation

/-!
# Surgeries on knots in homology spheres

Every surgery with coefficient `1 / n` on a Seifert-framed knot in an oriented homology sphere is
an oriented homology sphere, and every knot in the 3-sphere has a Seifert-framed tube.

## Main results

* `Canon.OrientedHomologySphere.exists_isReciprocalGluing`
* `Canon.OrientedHomologySphere.exists_isReciprocalSurgery`
* `Canon.Knot.exists_isSeifertFramedTube`
-/

noncomputable section

open Topology Module
open scoped Manifold ContDiff

namespace Canon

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

/-- Surgery with coefficient `1 / n` on a Seifert-framed tube in an oriented homology sphere gives
an oriented homology sphere. -/
theorem OrientedHomologySphere.exists_isReciprocalSurgery (M : OrientedHomologySphere)
    {K : Set M.carrier} {τ : Circle × ℂ → M.carrier}
    (hτ : IsSeifertFramedTube M.orientation K τ) (n : ℤ) :
    ∃ N : OrientedHomologySphere, IsReciprocalSurgery M.orientation N.orientation K n := by
  obtain ⟨N, σ, ψ, h⟩ := M.exists_isReciprocalGluing hτ n
  exact ⟨N, τ, σ, ψ, h⟩

/-- The standard 3-sphere as an oriented homology sphere. -/
def OrientedHomologySphere.sphere : OrientedHomologySphere :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  ⟨{ carrier := SphereThree, orientation := ManifoldOrientation.sphere 3 },
    isIntegralHomologySphere_sphereThree⟩

/-- Every knot in the 3-sphere has a Seifert-framed tube. -/
theorem Knot.exists_isSeifertFramedTube (K : Knot) :
    ∃ τ, IsSeifertFramedTube OrientedHomologySphere.sphere.orientation K.1.sphereImage τ := by
  obtain ⟨f, he, hs, hd, hK⟩ := K.exists_isSmoothTube
  exact Canon.exists_isSeifertFramedTube isIntegralHomologySphere_sphereThree he hs hd hK

/-- For every coefficient there is a surgery on the trefoil which is a homology sphere. -/
theorem exists_trefoil_isReciprocalSurgery (n : ℤ) :
    ∃ N : OrientedHomologySphere, IsReciprocalSurgery
      OrientedHomologySphere.sphere.orientation N.orientation
      KnotExample.trefoilKnot.sphereImage n := by
  obtain ⟨τ, hτ⟩ := Knot.exists_isSeifertFramedTube ⟨KnotExample.trefoilKnot, rfl⟩
  exact OrientedHomologySphere.sphere.exists_isReciprocalSurgery hτ n

end Canon

end
