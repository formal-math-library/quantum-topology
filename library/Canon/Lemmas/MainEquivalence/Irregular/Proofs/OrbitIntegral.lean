import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.Coefficient
import Canon.Lemmas.MainEquivalence.Irregular.OrbitPoint

/-!
# Integrals over Whittaker orbits

Loops change a framed bundle into other bundles.  The complexes of a crystal at these bundles are
compatible with changes of the base and are not changed by arcs.  Such values have integrals over
the Whittaker orbits.

## Main definitions

* `SatakeTheory.MainEquivalence.LoopValues`: complexes at the bundles that loops make.
* `SatakeTheory.MainEquivalence.LoopValues.orbitIntegral`: their integrals.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry HopfAlgebra
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor.Joint (derivedPullback directImage)

namespace SatakeTheory.MainEquivalence

variable {k H R₀ : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing R₀]
  [Algebra k R₀]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

variable (k H R₀) in
/-- Complexes of modules over the operators at the bundles that loops make of a family of framed
bundles over `Spec R₀`, functors on a category of crystals. -/
structure LoopValues (C : Type*) [Category* C] where
  /-- The complex at the bundle of a point, changed by a loop. -/
  obj {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] (φ : R₀ →ₐ[k] S)
    (g : LoopGroup k H S) : C ⥤ DerivedCategory (ModuleCat.{u} (differentialOperators k S))
  pullback {S S' : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] [CommRing S']
    [Algebra k S'] [Algebra.Smooth k S'] (φ : R₀ →ₐ[k] S) (g : LoopGroup k H S) (f : S →ₐ[k] S') :
    Nonempty (obj φ g ⋙ derivedPullback f ≅ obj (f.comp φ) (pointsMap k H (mapCoeffAlgHom f) g))
  arc {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] (φ : R₀ →ₐ[k] S)
    (g : LoopGroup k H S) (c : ArcGroup k H S) :
    Nonempty (obj φ (g * ArcGroup.toLoopGroup k H S c) ≅ obj φ g)

/-- Polynomials over a smooth algebra are smooth. -/
instance smooth_mvPolynomial (σ : Type u) [Finite σ] (S : Type u) [CommRing S] [Algebra k S]
    [Algebra.Smooth k S] : Algebra.Smooth k (MvPolynomial σ S) :=
  have : Algebra.Smooth S (MvPolynomial σ S) := ⟨inferInstance, inferInstance⟩
  Algebra.Smooth.comp k S _

namespace LoopValues

variable {C : Type*} [Category* C] (M : LoopValues k H R₀ C) {ι : Type u} [Finite ι] {X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base) (m : ι → ℤ) (ν : Y)
  {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] (φ : R₀ →ₐ[k] S)
  (g : LoopGroup k H S)

/-- **The orbit integral** at the bundle changed by a loop `g`: over the bundles that `g` times the
orbit of `t ^ ν` makes. -/
def orbitIntegral : C ⥤ DerivedCategory (ModuleCat.{u} (differentialOperators k S)) :=
  let f := IsScalarTower.toAlgHom k S (MvPolynomial (D.OrbitIndex b m ν) S)
  M.obj (f.comp φ) (pointsMap k H (mapCoeffAlgHom f) g * D.orbitPoint b m ν S) ⋙ directImage f

end LoopValues

end SatakeTheory.MainEquivalence

end
