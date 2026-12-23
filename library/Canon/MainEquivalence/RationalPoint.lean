import Canon.AlgebraicSet.Curve
import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Canon.Lemmas.ClassicalLanglands.CurveField.Place
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints

/-!
# Rational points of a torsor on a curve

A torsor on a curve may have points over the field of functions. Such a point is regular at a place
if it extends to a section of the torsor near the place. The points of the group over the ring of
the place keep the regular points.

## Main definitions

* `HopfAlgebra.integralPoints`: the points of a group over the ring of a place.
* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint`: points over the field of functions.
* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.IsRegularAt`: those regular at a place.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

/-- The points of a group over the ring of a place of a field. -/
def HopfAlgebra.integralPoints (k H : Type u) {F : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Field F] [Algebra k F] (x : Place k F) : Subgroup (Points k H F) :=
  (pointsMap k H (IsScalarTower.toAlgHom k x.ring F)).range

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F]
  {C : TwoChartCurve k}

/-- A point of a torsor on a curve over the field `F` of functions of the curve. -/
structure RationalPoint (T : TwoChartTorsor H C k) (ψ : k ⊗[k] C.A →ₐ[k] F) where
  /-- The values of the functions on the torsor over the overlap. -/
  eval : T.P →ₐ[k] F
  eval_algebraMap : ∀ a, eval (algebraMap _ T.P a) = ψ a

namespace RationalPoint

variable {T : TwoChartTorsor H C k} {ψ : k ⊗[k] C.A →ₐ[k] F} (s : T.RationalPoint ψ)

/-- The translate of a rational point by a point of the group over the field of functions. -/
def act (g : Points k H F) : T.RationalPoint ψ where
  eval := T.P.act s.eval g
  eval_algebraMap a := (T.P.act_algebraMap s.eval g a).trans (s.eval_algebraMap a)

/-- A rational point is *regular* at a place if the functions on the torsor over the charts of the
place have no pole there. -/
def IsRegularAt (x : Place k F) : Prop :=
  (ψ (C.coord k) ∈ x.ring → ∀ a, s.eval (T.ι₀.toAlgHom a) ∈ x.ring) ∧
    ((ψ (C.coord k))⁻¹ ∈ x.ring → ∀ a, s.eval (T.ι₁.toAlgHom a) ∈ x.ring)

end RationalPoint

end ClassicalLanglands.BunG.TwoChartTorsor

end
