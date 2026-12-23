import Canon.Lemmas.MainEquivalence.Centre.Proofs.HalfTwistedCentre
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.RootCoefficients
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TransferredMaps

/-!
# Inverse images of half-twisted crystals as sheaves

Let the pullback of a line along a morphism of prestacks differ from another line by a square.  The
inverse image of half-twisted crystals is additive.  It is the inverse image of sheaves on the de
Rham prestacks of the gerbes of square roots.

## Main results

* `MainEquivalence.LeviTwist.nonempty_halfTwistedAlong_comp_iso`
* `MainEquivalence.LeviTwist.additive_map_halfTwistedAlong`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement SatakeTheory SatakeTheory.MainEquivalence
  LanglandsSpectral LanglandsSpectral.RankOne
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack hiding deRhamMap

namespace MainEquivalence.LeviTwist

variable {k : Type u} [Field k] [CharZero k] {X Y : ClassicalPrestack k} {L : StackLine X}
  {N R : StackLine Y} (J : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
  (ε : StackLine.Iso (N.tensor (R.tensor R)) (L.pullback J))

/-- **Inverse images of half-twisted crystals** are those of sheaves. -/
theorem nonempty_halfTwistedAlong_comp_iso :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted N)
        (halfTwistedAlong J ε) ⋙ halfTwistedSheaf N ≅
      halfTwistedSheaf L ⋙ colourPullback (deRhamMap (rootTwistAlong J ε))) :=
  ⟨(Functor.isoWhiskerRight (eqToIso (map_halfTwistedAlong_comp J ε)) (toSheafColours _) :) ≪≫
    (Functor.isoWhiskerLeft (ofHalfTwisted L)
      (toSheafColoursIso (deRhamMap (rootTwistAlong J ε))) :)⟩

/-- Inverse images of half-twisted crystals are additive. -/
theorem additive_map_halfTwistedAlong :
    (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted N)
      (halfTwistedAlong J ε)).Additive := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (F := halfTwistedAlong J ε)
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_halfTwisted N)
    (preservesSmallColimits_halfTwistedPullback (rootTwistAlong_map_negHom J ε))
  infer_instance

end MainEquivalence.LeviTwist

end
