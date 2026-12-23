import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.SatakeTheory.Parabolic.Inner
import Canon.MainEquivalence.TorsorAction

/-!
# The action of a cocharacter on induced torsors

A torsor that comes from the centraliser of a cocharacter `l` has automorphisms: at the points of
the smaller torsor they are the translations by the values of `l`.

## Main definitions

* `MainEquivalence.cocharacterValue`: the values of a cocharacter.
* `MainEquivalence.ActsThrough`: the action of a cocharacter on an induced torsor.
-/

noncomputable section

open ClassicalLanglands.BunG HopfAlgebra LanglandsSpectral SatakeTheory.Parabolic
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ}

variable (P) in
/-- The value of the cocharacter `l` at a point `t` of the multiplicative group. -/
def cocharacterValue (l : Λ →+ ℤ) {B : Type u} [CommRing B] [Algebra k B]
    (t : Multiplicative (ULift.{u} ℤ) →* B) : Points k H B :=
  torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
    (t.comp (AddMonoidHom.toMultiplicative (AddEquiv.ulift.symm.toAddMonoidHom.comp l)))

/-- The multiplicative group acts on the torsor `T` through the cocharacter `l`: at the points of
the reduction `L` to the centraliser of `l` it acts by translations. -/
def ActsThrough {l : Λ →+ ℤ} {C : TwoChartCurve k} {T : TwoChartTorsor H C k}
    {L : TwoChartTorsor (H ⧸ fixedIdeal (innerAction P.torus) l) C k}
    (r : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction P.torus) l)) T L) (W : FamilyAction T (ULift.{u} ℤ)) : Prop :=
  ∀ {B : Type u} [CommRing B] [Algebra k B] (t : Multiplicative (ULift ℤ) →* B)
    (y : L.P.A →ₐ[k] B) (g : Points k H B),
      W.act.act t (T.P.isAlgebraCoaction.act (y.comp r.hom.toAlgHom) g) =
        T.P.isAlgebraCoaction.act (y.comp r.hom.toAlgHom) (cocharacterValue P l t * g)

end MainEquivalence

end
