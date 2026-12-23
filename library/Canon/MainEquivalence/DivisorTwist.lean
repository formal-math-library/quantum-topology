import Canon.Lemmas.MainEquivalence.Chart.TwistedFamily
import Canon.Lemmas.MainEquivalence.DeepBundles.LeviCentre

/-!
# Twists of torsors on a curve by a cocharacter

The coordinate `s` of the second chart of a curve has no zeros on the overlap of the charts. So a
cocharacter has a value at `s` there, which is central in the centraliser of the cocharacter. It
changes the gluing of every family of torsors under the centraliser.

## Main definitions

* `LanglandsSpectral.IsCentralPoint.torsorHom`: central points as automorphisms of torsors.
* `ClassicalLanglands.BunG.TwoChartTorsor.divisorTwist`: twists along the zeros of the coordinate.
-/

noncomputable section

universe u

open TensorProduct HopfAlgebra LanglandsSpectral SatakeTheory.Parabolic
open ClassicalLanglands.Picard (TwoChartCurve)

/-- The automorphism of a torsor given by a central point over its base. -/
def LanglandsSpectral.IsCentralPoint.torsorHom {k L R A : Type u} [Field k] [CommRing L]
    [HopfAlgebra k L] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A] {z : Points k L R}
    (hz : IsCentralPoint z) (V : AffineTorsor k L A) (φ : R →ₐ[k] A) :
    AffineTorsor.Hom (AlgHom.id k A) V V where
  toAlgHom := V.act (AlgHom.id k V) (pointsMap k L ((IsScalarTower.toAlgHom k A V).comp φ) z)
  isEquivariant := hz.isEquivariant_act V φ
  map_algebraMap a := V.act_algebraMap _ _ a

namespace ClassicalLanglands

/-- The powers of the coordinate of the second chart over the overlap. -/
def Picard.TwoChartCurve.coordinatePowers {k : Type*} [Field k] (C : TwoChartCurve k) :
    LaurentPolynomial k →ₐ[k] C.A :=
  AddMonoidAlgebra.lift k C.A ℤ ((Units.coeHom C.A).comp (zpowersHom C.Aˣ
    ⟨C.i₁ C.s, C.i₀ C.t, (mul_comm _ _).trans C.mul_eq_one, C.mul_eq_one⟩))

/-- The twist of a family of torsors under the centraliser of a cocharacter `ν` by `ν` along the
zeros of the coordinate of the second chart. -/
def BunG.TwoChartTorsor.divisorTwist {k H X R : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] [CommRing R] [Algebra k R] {C : TwoChartCurve k}
    {φ : H →ₐc[k] AddMonoidAlgebra k X} {ν : X →+ ℤ}
    (T : TwoChartTorsor (H ⧸ fixedIdeal (innerAction φ) ν) C R) :
    TwoChartTorsor (H ⧸ fixedIdeal (innerAction φ) ν) C R :=
  T.twist ((isCentralPoint_torusPoint φ ν k).torsorHom T.P ((Algebra.TensorProduct.includeRight :
    C.A →ₐ[k] R ⊗[k] C.A).comp C.coordinatePowers))

end ClassicalLanglands

end
