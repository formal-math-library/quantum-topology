import Canon.Lemmas.InfinityCat.LeftStraighten.ContractibleFibres
import Canon.Lemmas.InfinityCat.LeftStraighten.Cylinder
import Canon.Lemmas.InfinityCat.Straightening.Basic
import Canon.Lemmas.InfinityCat.Straightening.ExtensionAlong

/-!
# Extending a coCartesian family along a monomorphism

A coCartesian family over a simplicial subset, with a map to the restriction of a coCartesian
family that preserves coCartesian edges and is bijective over the vertices, extends exactly to a
coCartesian family over the whole; maps into the given family lift to it relative to prescribed
lifts over the subset.

## Main results

* `InfinityCat.Straightening.isCoCartesianFamily_ofMap`: the fibres of a coCartesian fibration
  form a coCartesian family.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory Limits SSet

namespace SatakeTheory.RankOne.InfinityCat.Straightening

open _root_.InfinityCat _root_.InfinityCat.Straightening
open LeftStraighten Family

/-- The fibres of a coCartesian fibration form a coCartesian family. -/
theorem isCoCartesianFamily_ofMap {X B : SSet.{u}} {p : X ⟶ B} (hp : IsCoCartesianFibration p) :
    IsCoCartesianFamily (ofMap p) :=
  IsCoCartesianFibration.of_isPullback
    (IsPullback.of_horiz_isIso (⟨(ofMapIso_hom_comp p).trans (Category.comp_id _).symm⟩ :
      CommSq (ofMapIso p).hom (ofMap p).proj p (𝟙 B))) hp

end SatakeTheory.RankOne.InfinityCat.Straightening
