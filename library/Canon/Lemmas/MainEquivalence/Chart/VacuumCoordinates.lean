import Canon.Lemmas.MainEquivalence.Chart.RootedPoints
import Canon.Lemmas.MainEquivalence.Chart.WeightedChart
import Canon.Lemmas.MainEquivalence.Chart.WeightZeroClasses

/-!
# Weighted coordinates of a linear form on deformations

A linear form of weight 2 on the deformations of the bundle at the origin of a chart along
exponentials gives a character of its coordinates: the values of the form on the Kodaira–Spencer
classes of the coordinate fields.

## Main definitions

* `SatakeTheory.CoarseFunctor.ExponentialChart.values`: the character.
* `SatakeTheory.CoarseFunctor.RootedChart.rootWeighted`: the weighted coordinates of the chart as a
  point of the gerbe of square roots.

## Main results

* `SatakeTheory.CoarseFunctor.ExponentialChart.apply_eq_values`: classes of the coordinate fields.
* `SatakeTheory.CoarseFunctor.RootedChart.exists_rootScaling`: scaling.
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Module RightComodule
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry LanglandsStatement

universe u

namespace SatakeTheory.CoarseFunctor

namespace ExponentialChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {T₀ : TwoChartTorsor H C k} {R : Type u} [CommRing R] [Algebra k R] {d n : ℕ}
  (V : ExponentialChart T₀ R d n) (f : Dual k (Module.End k T₀.P))

/-- **The values of a linear form** on the derivations that change the gluing, and zero for the
coordinates of the base. -/
def values : Fin (d + n) → k := Fin.append 0 fun i ↦ f (V.pointDerivation i).1

@[simp]
theorem values_castAdd (i : Fin d) : V.values f (i.castAdd n) = 0 := Fin.append_left _ _ i

@[simp]
theorem values_natAdd (i : Fin n) : V.values f (i.natAdd d) = f (V.pointDerivation i).1 :=
  Fin.append_right _ _ i

variable {V f} {e₀ : Module.End k T₀.P₀} {e₁ : Module.End k T₀.P₁} {e : Module.End k T₀.P}
  (hV : ∀ a, V.toPoint.map (V.action a) = e (V.toPoint.map a))
  (hfe : ∀ m ≠ 2, weightDerivations T₀.P e m ≤ LinearMap.ker f)

include hV hfe

/-- The values of a form of weight 2 are those of coordinates of weight one. -/
theorem values_eq_zero (he : e ∈ verticalDerivations T₀.P) {i : Fin (d + n)}
    (hi : V.weights i ≠ 1) : V.values f i = 0 := by
  induction i using Fin.addCases with
  | left i => exact V.values_castAdd f i
  | right i =>
    rw [values_natAdd]
    exact hfe _ (fun h ↦ hi (by rw [weights_natAdd]; omega)) (pointDerivation_mem hV he i)

/-- **The values of the form** on the Kodaira–Spencer classes of the coordinate fields. -/
theorem apply_eq_values [Algebra.Smooth k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (he : IsFamilyGrading T₀ e₀ e₁ e) (hf : extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ≤ LinearMap.ker f)
    {i : Fin (d + n)} {κ : Module.End k T₀.P}
    (hκ : IsKodairaSpencer V.toOrigin (V.coordinates.deriv i) κ) : f κ = V.values f i := by
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨κ₀, h₀, h⟩ := exists_sub_mem hV hμ he hκ
    have h₁ := hf h
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h₁
    rw [h₁, values_castAdd]
    exact hfe _ (by simp) h₀
  | right i =>
    have h₁ := hf (hκ.sub_mem_sup (isKodairaSpencer_natAdd (fun i ↦ (V.pointDerivation i).2.1)
      (fun i a ↦ (V.pointDerivation_map i a).symm) i))
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h₁
    rw [h₁, values_natAdd]

end ExponentialChart

namespace RootedChart

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {T₀ : TwoChartTorsor H C.toTwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R] {d n : ℕ}
  (V : RootedChart L T₀ R d n)

instance [Algebra.Smooth k R] : Algebra.Smooth k ((squareRootGerbe L).p.obj V.rootPoint) :=
  have : Algebra.Smooth (MvPolynomial (Fin n) R) V.functions :=
    .of_isLocalization_Away V.multiplier
  have : Algebra.Smooth R (MvPolynomial (Fin n) R) := {}
  have : Algebra.Smooth k (MvPolynomial (Fin n) R) := .comp k R _
  show Algebra.Smooth k V.functions from .comp k (MvPolynomial (Fin n) R) V.functions

/-- The coordinates of the chart as a point of the gerbe. -/
def rootCoordinates :
    CoordinateSystem k ((squareRootGerbe L).p.obj V.rootPoint) (Fin (d + n)) :=
  V.coordinates

/-- **The weighted coordinates** of the chart as a point of the gerbe, with a character of those of
weight one. -/
def rootWeighted (c : Fin (d + n) → k) (hc : ∀ i, V.weights i ≠ 1 → c i = 0) :
    V.rootCoordinates.differentialFrame.WeightedCoordinates k :=
  V.weightedCoordinates c hc

open LaurentPolynomial in
/-- **Scaling the weighted coordinates** does not change the point of the gerbe. -/
theorem exists_rootScaling [IsDomain R] {c : Fin (d + n) → k}
    (hc : ∀ i, V.weights i ≠ 1 → c i = 0) :
    ∃ (b : SquareRootPoint L) (i s : V.rootPoint ⟶ b)
      (e : ((squareRootGerbe L).p.obj V.rootPoint)[T;T⁻¹] ≃ₐ[k] (squareRootGerbe L).p.obj b)
      (a : (squareRootGerbe L).p.obj V.rootPoint →ₐ[k]
        ((squareRootGerbe L).p.obj V.rootPoint)[T;T⁻¹]),
      (∀ r, ((squareRootGerbe L).p.map i).hom r = e (.C r)) ∧
      (∀ r, ((squareRootGerbe L).p.map s).hom r = e (a r)) ∧ (∀ r, eval₂ (.id _) 1 (a r) = r) ∧
      ∀ j, a ((V.rootWeighted c hc).coord j) =
        .single (4 * (V.rootWeighted c hc).weight j) ((V.rootWeighted c hc).coord j) := by
  let ρ₀ : V.functions →ₐ[k] LaurentPolynomial V.functions := V.scaling.restrictScalars k
  have h₁ (r : V.functions) : LaurentPolynomial.eval₂ (.id _) 1 (ρ₀ r) = r := by
    refine DFunLike.congr_fun (f := (LaurentPolynomial.eval₂ (.id _) 1).comp ρ₀.toRingHom)
      (g := RingHom.id _) (V.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_) r
    · exact (congrArg _ (V.scaling.commutes r)).trans (LaurentPolynomial.eval₂_C _ _ _)
    · exact (congrArg _ (V.scaling_x i)).trans
        ((LaurentPolynomial.eval₂_C_mul_T _ _ _ _).trans (by simp))
  have h₂ (j) : ρ₀ (V.coordinates.coord j) = .single (4 * V.weights j) (V.coordinates.coord j) := by
    induction j using Fin.addCases with
    | left i =>
      rw [V.coordinates_coord_castAdd, V.weights_castAdd, mul_zero]
      exact V.scaling.commutes _
    | right i =>
      rw [V.coordinates_coord_natAdd, V.weights_natAdd, LaurentPolynomial.single_eq_C_mul_T]
      exact V.scaling_x i
  obtain ⟨b, i, s, a, hi, hs⟩ := V.exists_scale
  exact ⟨b, i, s, a, ρ₀, hi, hs, h₁, h₂⟩

end RootedChart

end SatakeTheory.CoarseFunctor
