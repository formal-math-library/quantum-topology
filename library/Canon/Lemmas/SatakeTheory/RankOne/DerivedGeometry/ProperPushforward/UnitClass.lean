import Canon.Lemmas.DerivedGeometry.BaseChange.Extensions
import Canon.Lemmas.DerivedGeometry.ProperPushforward.ValueHomology
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ProperPushforward.UnitHomology

/-!
# The class of one in the homology of a pushforward

Let `π : W ⟶ Z` be a map of prestacks, `G` a functor on sheaves with a transformation `π^* G ⟶ 𝟭`
and `η : O ⟶ G O` the adjunct of the identity of structure sheaves.  The image of one under `η` is
a class in the homology of degree zero of `G O` at every dg point, natural in the point.  Along an
arrow `c : z ⟶ π x` on which the transformation is bijective it goes to one, so it generates the
homology at `z` as soon as `c` is onto on homology rings of degree zero, with annihilator the
kernel of `c`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

namespace Prestack

open _root_.DerivedGeometry.Prestack

variable [Algebra ℚ k]

variable {W Z : Prestack k} (π : W ⟶ Z)

/-- The structure sheaf pulls back to the structure sheaf. -/
theorem underlyingPullback_structureSheaf :
    (underlyingPullback π).app _ (structureSheaf Z) = structureSheaf W :=
  Subtype.ext (pullback_structureSheaf π)

end Prestack

end SatakeTheory.RankOne.DerivedGeometry

end
