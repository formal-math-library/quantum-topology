import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.MainEquivalence.LineImages.CompletedLine
import Canon.Lemmas.MainEquivalence.LineImages.HasDirectImage

/-!
# Direct images along families of affine lines

A family of affine lines is completed by a point at infinity.  Pullback from the base to the
completed family has a left adjoint.  Its values at the crystals that vanish at infinity give a
functor from crystals on the affine lines to crystals on the base, which is the direct image up to
a shift.

## Main definitions

* `SatakeTheory.MainEquivalence.CompletedLine.IsLineImage`: this functor.
-/

noncomputable section

universe u

open CategoryTheory Limits LanglandsSpectral
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace SatakeTheory.MainEquivalence.CompletedLine

variable {k : Type u} [Field k] [CharZero k] (L : CompletedLine k) {X : ClassicalPrestack k}

variable (X) in
/-- The sheaves on a family of completed lines that vanish at infinity. -/
def vanishesAtInfinity : ObjectProperty (sheafColours (timesFunctor X L.points).deRham) := fun M =>
  IsZero ((colourPullback (deRhamMap (L.lineSection 1 (zeroSection X)))).obj M)

/-- **The direct image along a family of affine lines**: every sheaf `M` on the completed lines that
vanishes at infinity has a natural universal arrow to the inverse image of `R N`, where `N` is its
restriction to the affine lines. -/
def IsLineImage (R : sheafColours (timesFunctor X (forget (CommAlgCat.{u} k))).deRham ⥤
    sheafColours X.deRham) : Prop :=
  (L.vanishesAtInfinity X).HasDirectImage
    (colourPullback (deRhamMap (timesFunctorIncl X (L.chart 0))))
    (colourPullback (deRhamMap (timesFunctorProj X L.points))) R

end SatakeTheory.MainEquivalence.CompletedLine

end
