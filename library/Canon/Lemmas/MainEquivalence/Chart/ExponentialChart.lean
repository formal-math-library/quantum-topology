import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Canon.Lemmas.MainEquivalence.Chart.ExponentialFamily

/-!
# Charts of the stack of bundles along exponentials

Let the multiplicative group act on a bundle on a curve. A chart of the stack of bundles at this
bundle has coordinates of weight zero, on which a family of bundles with an action depends, and
coordinates `x i` of other weights, the coefficients of exponentials that change the gluing. Scaling
the `x i` does not change the bundles.

## Main definitions

* `SatakeTheory.CoarseFunctor.ExponentialChart`: these charts.
* `SatakeTheory.CoarseFunctor.ExponentialChart.bundles`: their bundles.
* `SatakeTheory.CoarseFunctor.ExponentialChart.scaling`: the action on the coordinates.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open DerivedGeometry (CoordinateSystem)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}

/-- **A chart along exponentials** at the bundle `T₀`. The multiplicative group acts on the bundles
of a family over `R`; the bundles of the chart are glued from these after the exponentials of the
derivations times the coordinates. The weights are half of those of the action. -/
structure ExponentialChart (T₀ : TwoChartTorsor H C k) (R : Type u) [CommRing R] [Algebra k R]
    (d n : ℕ) where
  /-- The coordinates of weight zero. -/
  base : CoordinateSystem k R (Fin d)
  /-- The point where they vanish. -/
  point : R →ₐ[k] k
  ker_point : RingHom.ker point = Ideal.span (Set.range base.coord)
  /-- The family with an action of the multiplicative group. -/
  family : TwoChartTorsor H C R
  /-- Its bundle at the point. -/
  toPoint : TwoChartTorsor.Hom point family T₀
  /-- The derivation of the action over the first chart of the curve. -/
  action₀ : Module.End k family.P₀
  /-- The derivation of the action over the second chart of the curve. -/
  action₁ : Module.End k family.P₁
  /-- The derivation of the action over the overlap. -/
  action : Module.End k family.P
  isFamilyGrading : IsFamilyGrading family action₀ action₁ action
  /-- The derivations over the overlap that change the gluing. -/
  derivation : Fin n → nilpotentDerivations family.P
  /-- The weights of the other coordinates. -/
  weight : Fin n → ℤ
  weight_ne_zero : ∀ i, weight i ≠ 0
  mem_weightDerivations : ∀ i,
    (derivation i).1 ∈ weightDerivations family.P action (2 * weight i)
  /-- The function whose zeros are left out. -/
  multiplier : MvPolynomial (Fin n) R
  isWeightedHomogeneous : MvPolynomial.IsWeightedHomogeneous weight multiplier 0
  point_multiplier : point (MvPolynomial.aeval 0 multiplier) = 1
  /-- The family over the chart. -/
  total : TwoChartTorsor H C (Localization.Away multiplier)
  /-- The map to it. -/
  toTotal : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R (Localization.Away multiplier)) family
    total
  isSubmersive : IsSubmersive (total.twist (paramExp toTotal derivation fun i ↦
    algebraMap (MvPolynomial (Fin n) R) (Localization.Away multiplier) (.X i)))

namespace ExponentialChart

variable {T₀ : TwoChartTorsor H C k} {R : Type u} [CommRing R] [Algebra k R] {d n : ℕ}
  (V : ExponentialChart T₀ R d n)

/-- The functions on the chart. -/
abbrev functions : Type u := Localization.Away V.multiplier

/-- The coordinates of weights other than zero. -/
def x (i : Fin n) : V.functions := algebraMap (MvPolynomial (Fin n) R) V.functions (.X i)

/-- **The bundles of the chart.** -/
def bundles : TwoChartTorsor H C V.functions :=
  V.total.twist (paramExp V.toTotal V.derivation V.x)

/-- A function of the coordinates at the coordinates. -/
theorem aeval_x (p : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval V.x p = algebraMap (MvPolynomial (Fin n) R) V.functions p :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext (f := MvPolynomial.aeval V.x)
    (g := IsScalarTower.toAlgHom R (MvPolynomial (Fin n) R) V.functions) fun i ↦ by simp [x]) p

/-- **The action on the coordinates**: `x i` is multiplied by the power `4 * weight i` of the
parameter. -/
def scaling : V.functions →ₐ[R] LaurentPolynomial V.functions :=
  IsLocalization.liftAlgHom (M := Submonoid.powers V.multiplier)
    (f := MvPolynomial.aeval fun i ↦ .C (V.x i) * .T (4 * V.weight i)) <| by
      rintro ⟨_, m, rfl⟩
      rw [map_pow, V.isWeightedHomogeneous.aeval_C_mul_T, aeval_x, mul_zero, LaurentPolynomial.T_zero,
        mul_one]
      exact ((IsLocalization.Away.algebraMap_isUnit V.multiplier).map LaurentPolynomial.C).pow m

theorem scaling_x (i : Fin n) : V.scaling (V.x i) = .C (V.x i) * .T (4 * V.weight i) := by
  rw [scaling, x, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  exact MvPolynomial.aeval_X _ i

end ExponentialChart

end SatakeTheory.CoarseFunctor
