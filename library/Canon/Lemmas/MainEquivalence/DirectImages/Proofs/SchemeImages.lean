import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PushCounit
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.CrystalOfPoint

/-!
# Direct images of crystals on schemes

Crystals on schemes have direct images along proper maps, and the supports of inverse and direct
images are the preimages and images of the supports.

## Main results

* `SatakeTheory.MainEquivalence.exists_schemeImage`: direct images along proper maps.
* `SatakeTheory.MainEquivalence.vanishesOff_inverseImage`: supports of inverse images.
* `SatakeTheory.MainEquivalence.vanishesOff_schemeImage`: supports of direct images.
* `SatakeTheory.MainEquivalence.isIso_schemeImage`: restrictions of direct images from a closed
  subscheme.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsTheory
open DerivedGeometry.Prestack (schemeDeRham sheafPullback)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

/-- Inverse images of crystals on schemes are inverse images of sheaves. -/
theorem schemeInverse_eq : schemeInverse f = sheafPullback ((schemeDeRham k).map f) :=
  rfl

/-- **Supports of inverse images.** -/
theorem vanishesOff_inverseImage {U : Set Y.left} {M : SchemeCrystals Y}
    (h : vanishesOff Y U M) : vanishesOff X (f.left ⁻¹' U) ((schemeInverse f).obj M) := by
  rw [schemeInverse_eq]
  exact vanishesOff_sheafPullback f h

variable (hY : IsSeparatedFiniteType Y)

include hY

/-- **Direct images** of crystals along proper maps. -/
theorem exists_schemeImage [IsProper f.left] (M : SchemeCrystals X) :
    ∃ (N : SchemeCrystals Y) (η : M ⟶ (schemeInverse f).obj N),
      (schemeInverse f).IsUniversalArrowTo η := by
  rw [schemeInverse_eq]
  exact exists_universalArrow_schemeDeRham_of_isProper f hY M

/-- A crystal that lives where a proper map is an isomorphism is the direct image of its inverse
image. -/
theorem isUniversalArrowTo_id_schemeInverse [IsProper f.left] {U : Scheme.{u}} (j : U ⟶ X.left)
    (i : U ⟶ Y.left) [IsImmersion i] (h : IsPullback j (𝟙 U) f.left i) (M : SchemeCrystals Y)
    (hM : vanishesOff Y (Set.range i) M) :
    (schemeInverse f).IsUniversalArrowTo (𝟙 ((schemeInverse f).obj M)) := by
  rw [schemeInverse_eq]
  exact isUniversalArrowTo_id_of_isPullback f hY j i h M hM

variable {M : SchemeCrystals X} {N : SchemeCrystals Y} {η : M ⟶ (schemeInverse f).obj N}
  (hη : (schemeInverse f).IsUniversalArrowTo η)

include hη

/-- **Supports of direct images.** -/
theorem vanishesOff_schemeImage [IsProper f.left] {U : Set X.left} (hU : IsLocallyClosed U)
    (hM : vanishesOff X U M) : vanishesOff Y (f.left '' U) N := by
  revert η
  rw [schemeInverse_eq]
  exact fun h => vanishesOff_image_of_isProper f hY hU hM h

/-- A crystal on a closed subscheme is the inverse image of its direct image. -/
theorem isIso_schemeImage [IsClosedImmersion f.left] : IsIso η := by
  revert η
  rw [schemeInverse_eq]
  exact fun h => CoarseFunctor.isIso_of_isUniversalArrowTo_sheafPullback f hY h

end SatakeTheory.MainEquivalence

end
