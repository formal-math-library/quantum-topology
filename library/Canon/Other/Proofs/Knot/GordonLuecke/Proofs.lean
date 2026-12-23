import Canon.Other.Proofs.Knot.Sphere.Orientation
import Canon.Other.Proofs.Knot.Sphere.Unknot
import Canon.Other.Proofs.Manifold.DehnFilling
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Assembly.Levels
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Exists
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.Exists
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.Moved
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Reduction.Complement

/-!
# Proofs of the theorems of Gordon and Luecke

Surgery on a knotted knot that gives the sphere is a surgery pair; made thin, it has good levels,
and no surgery pair has them. The complement theorems follow from the surgery theorem.

## Main results

* `Canon.areHomeoEquivalent_standardCircle_of_surgery_homeomorph_sphere_proved`
* `Canon.areHomeoEquivalent_of_homeomorph_compl_proved`
* `Canon.areAmbientIsotopic_of_orientationPreserving_homeomorph_compl_proved`
-/

noncomputable section

namespace Canon

open GordonLuecke

/-- If surgery along a slope other than the meridian of a knot in the 3-sphere gives the
3-sphere, then the knot is coarsely equivalent to the unknot.
Route: the slope `1 / n` and the diffeomorphism of the complements are
`GordonLuecke.exists_surgeryPair`; Gabai's thin position is
`GordonLuecke.SurgeryPair.exists_isThin_moved`, and his lemma on levels without trivial arcs is
`GordonLuecke.SurgeryPair.exists_goodLevels`. Parry's theorem, that a graph with faces of all
types gives torsion, is
`GordonLuecke.SurgeryPair.GoodLevels.Drawing.exists_periodic_type_not_uniform_region`,
the combinatorial dichotomy is
`GordonLuecke.SurgeryPair.GoodLevels.Drawing.exists_scharlemannCycle`, and the torsion from a
Scharlemann cycle is `GordonLuecke.SurgeryPair.isEmpty_scharlemannCycle`. Departures: `n` is any
non-zero integer, the cyclic surgery theorem is not used, and topological tubes are first
smoothed. -/
theorem areHomeoEquivalent_standardCircle_of_surgery_homeomorph_sphere_proved
    {K : Set SphereThree} {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (hK : tubeCore τ = K)
    {s : Slope} (hs : s ≠ Slope.meridian) {N : Type} [TopologicalSpace N]
    (hN : IsDehnSurgery τ s N) (e : N ≃ₜ SphereThree) :
    AreHomeoEquivalent K standardCircle := by
  subst hK
  by_cases hu : IsUnknotInSphere (tubeCore τ)
  · exact (AreAmbientIsotopic.symm hu).areHomeoEquivalent
  obtain ⟨S, -, hk, hd⟩ := exists_surgeryPair hτ hs hN e hu
  obtain ⟨S₁, hk₁, hd₁, ik, id', -⟩ := S.exists_isThin_moved
  obtain ⟨S₂, ⟨L⟩⟩ := S₁.exists_goodLevels hk₁ hd₁ (fun h => hk (h.trans ik.symm))
    (fun h => hd (h.trans id'.symm))
  exact (S₂.isEmpty_goodLevels.false L).elim

/-- Tame knots in the 3-sphere with homeomorphic complements are coarsely equivalent.
Route: a homeomorphism of the complements gives one of the exteriors unless both knots are
unknots by `GordonLuecke.isUnknotInSphere_or_exists_homeomorph_knotExterior` (Alexander's theorem
on tori in the sphere); the surgery theorem then sends meridian to meridian, in
`GordonLuecke.areHomeoEquivalent_of_homeomorph_compl_of_surgery`. Departure: topological tame
knots stand for smooth or piecewise linear ones. -/
theorem areHomeoEquivalent_of_homeomorph_compl_proved {K₁ K₂ : Set SphereThree}
    (h₁ : IsTameKnot K₁) (h₂ : IsTameKnot K₂) (e : ↥K₁ᶜ ≃ₜ ↥K₂ᶜ) :
    AreHomeoEquivalent K₁ K₂ :=
  areHomeoEquivalent_of_homeomorph_compl_of_surgery
    areHomeoEquivalent_standardCircle_of_surgery_homeomorph_sphere_proved h₁ h₂ e

/-- Tame knots in the 3-sphere with complements that are homeomorphic preserving orientation
are ambient isotopic.
Route: as for the complement theorem, by
`GordonLuecke.areAmbientIsotopic_of_orientationPreserving_of_surgery`; that an orientation
preserving homeomorphism of the sphere is isotopic to the identity is
`areIsotopic_refl_of_isOrientationPreservingAt`. Departure: topological ambient isotopy of tame
knots stands for piecewise linear isotopy. -/
theorem areAmbientIsotopic_of_orientationPreserving_homeomorph_compl_proved
    {K₁ K₂ : Set SphereThree} (h₁ : IsTameKnot K₁) (h₂ : IsTameKnot K₂) (e : ↥K₁ᶜ ≃ₜ ↥K₂ᶜ)
    (he : IsOrientationPreservingComplementMap e) :
    AreAmbientIsotopic K₁ K₂ :=
  areAmbientIsotopic_of_orientationPreserving_of_surgery
    areHomeoEquivalent_standardCircle_of_surgery_homeomorph_sphere_proved h₁ h₂ e he

end Canon
