import Canon.Lemmas.MainEquivalence.Coefficients.ExponentialTwist
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.DirectImage
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule

/-!
# Coefficients of crystals

The module of a crystal at a smooth point `w` of a prestack may be twisted by the exponential of a
function `ψ` and then integrated along a map from `w` to a smooth affine scheme.  For `ψ = 0` this
is the direct image.  Constant terms, Fourier transforms and Whittaker coefficients are of this
kind.

## Main definitions

* `SatakeTheory.CoarseFunctor.Joint.exponentialTwist`: the twist.
* `SatakeTheory.CoarseFunctor.Joint.coefficient`: the coefficient.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A S : Type u} [CommRing A] [Algebra k A] [CommRing S] [Algebra k S] [Algebra.Smooth k S]

/-- Complexes of modules over the operators, twisted by the exponential of a function `ψ`: a
derivation `D` acts as `D + D ψ`. -/
def exponentialTwist (ψ : A) : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k A)) :=
  (ModuleCat.restrictScalars (expTwist (k := k) ψ).toRingEquiv.toRingHom).mapDerivedCategory

variable {X : ClassicalPrestack k} (w : X.obj) [Algebra.Smooth k (X.p.obj w)]

/-- **The coefficient of a crystal** along a point `w` and a function `ψ`: the direct image of the
module of the crystal at `w`, twisted by the exponential of `ψ`. -/
def coefficient (f : S →ₐ[k] X.p.obj w) (ψ : X.p.obj w) :
    StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k S)) :=
  chartComplex w ⋙ exponentialTwist ψ ⋙ directImage f

end SatakeTheory.CoarseFunctor.Joint

end
