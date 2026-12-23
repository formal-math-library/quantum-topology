import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.EssentialTorusSatellite
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.UnknotNotSatellite

/-!
# The torus criterion for satellite knots

Where handles can be straightened, the exterior of a knot contains an essential torus exactly when
the knot is a satellite knot; the great circle, in particular, is no satellite knot.

## Main results

* `Canon.exists_isEssentialTorus_iff`
* `Canon.not_isSatelliteKnot_standardCircle`
-/

noncomputable section

open Set

namespace Canon

/-- The exterior of a knot contains an essential torus exactly when the knot is a satellite
knot. -/
theorem exists_isEssentialTorus_iff (hH : ∀ k ≤ 3, Smoothing.HandleStraightens k)
    {K : Set SphereThree} {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (hK : tubeCore τ = K) :
    (∃ T : Set (knotExterior τ), IsEssentialTorus T) ↔ IsSatelliteKnot K :=
  ⟨fun ⟨_, hT⟩ => hT.isSatelliteKnot hH hτ hK, fun h => h.exists_isEssentialTorus hH hτ hK⟩

/-- The great circle is no satellite knot. -/
theorem not_isSatelliteKnot_standardCircle (hH : ∀ k ≤ 3, Smoothing.HandleStraightens k) :
    ¬ IsSatelliteKnot standardCircle :=
  IsUnknotInSphere.not_isSatelliteKnot hH (AreAmbientIsotopic.refl _)

end Canon

end
