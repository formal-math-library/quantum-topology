import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.Coefficient
import Canon.Lemmas.MainEquivalence.MovingDivisors.PairsOver
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphMaps

/-!
# Coefficients of sheaves

Crystals are objects of the homotopy category of sheaves and of the monoidal one. Their complexes at
smooth points and their coefficients are read on the second one.

## Main definitions

* `SatakeTheory.MainEquivalence.colourComplex`: the complex at a smooth point.
* `SatakeTheory.MainEquivalence.colourCoefficient`: the coefficient.
-/

noncomputable section

universe u

open CategoryTheory LanglandsSpectral
open DerivedGeometry (ClassicalPrestack differentialOperators)
open SatakeTheory.CoarseFunctor.Joint (chartComplex directImage exponentialTwist)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S : CommAlgCat.{u} k} [Algebra.Smooth k S] {X : ClassicalPrestack k}

omit [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
instance smooth_basePoint : Algebra.Smooth k ((affineBase S).p.obj (basePoint S)) :=
  inferInstanceAs (Algebra.Smooth k S)

/-- The complex of modules over the operators of a sheaf at a smooth point. -/
def colourComplex (z : X.obj) [Algebra.Smooth k (X.p.obj z)] : sheafColours X.deRham ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj z))) :=
  have := isEquivalence_toSheafColours X.deRham
  (toSheafColours X.deRham).inv ⋙ chartComplex z

/-- The coefficient of sheaves along a smooth point and a function. -/
def colourCoefficient (z : X.obj) [Algebra.Smooth k (X.p.obj z)] (f : S ⟶ X.p.obj z)
    (ψ : X.p.obj z) : sheafColours X.deRham ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k S)) :=
  colourComplex z ⋙ exponentialTwist ψ ⋙ directImage f.hom

end SatakeTheory.MainEquivalence

end
