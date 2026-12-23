/-
The Floer groups over the integers of vertices as objects of the theory of signed groups.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnCircles
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnGroups
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnSteps
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.SignedSurfaces
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.UnchangedSteps

/-!
# Floer groups of vertices in the theory of surfaces with signs

The Floer group over the integers of a vertex of a based manifold is the signed group of its path.
The isomorphisms of the steps on one embedded surface are the morphisms of the theory of surfaces of
signed groups.

## Main definitions

* `RefinedNotions.SignedNaturality.signedGroups`: the groups as objects of this theory.
-/

open FloerAnalysis
open FurtherProofs.FloerNaturality hiding circleComplex
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {X : BasedThreeManifold} (s : X.SpinClass)

/-- **The Floer groups** of the vertices as objects of the theory of surfaces of signed groups. -/
def signedGroups : OwnGroups signedSurfaces s where
  iso ho hd := ownIso hd (ho.exists_isAbsolute hd (cls_classMap 0)).choose_spec
  signs _ _ _ hε _ he _ := officialHom_of_differBySigns _ _ hε he
  diffeomorphism _ _ _ _ _ _ hΦ hi _ he _ _ _ hΨ h hκ :=
    officialHom_of_isImageOrientation _ _ hΦ hi he hΨ h (hW := hκ.classMap)
  count _ _ _ _ he hd _ _ := officialHom_comp_pathIso hd _ he _ _ _
  unchanged _ _ hs _ hk _ hΦ hi _ he _ _ _ hΨ _ _ h hκ :=
    exists_officialHom_eq_comp_circleCarry _ _ hs hk hΦ hi he hΨ h (hW := hκ.classMap)
  upper _ _ _ _ he _ _ _ hΨ _ _ H _ h hκ :=
    officialHom_comp_circleUpperHom _ _ he hΨ H h (hW := hκ.classMap)
  lower _ _ _ _ he _ _ _ hΨ _ _ H _ h hκ :=
    officialHom_comp_circleLowerHom _ _ he hΨ H h (hW := hκ.classMap)

end RefinedNotions.SignedNaturality
