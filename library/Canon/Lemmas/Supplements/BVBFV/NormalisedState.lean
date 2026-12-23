/-
The normalised state of the perturbative quantum theory by connected graphs.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory
import Canon.Lemmas.Supplements.BVBFV.ExponentialFormula
import Canon.Lemmas.StatementNotions.BVBFV.ConnectedGraphs
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The normalised state by connected graphs

When the graphs converge, the normalised state of an interaction is its torsion factor times the
exponential of the sum over the connected graphs: those without fields give the exponential of a
power series, and the others an exponential of functionals of the fields.

## Main results

* `Supplements.isNormalisedFeynmanState_iff_exp`
-/

open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.ClusterLimit StatementNotions.BVBFV
open FieldTheoryResults.BVBFV

noncomputable section

/-- A power series with constant term one and logarithmic derivative `r'` is the exponential of
`r`. -/
theorem PowerSeries.eq_exp_subst_of_derivative {A : Type*} [CommRing A] [Algebra ℚ A]
    {u r : PowerSeries A} (hr : constantCoeff r = 0)
    (hu : constantCoeff u = 1) (h : derivative A u = u * derivative A r) :
    u = (exp A).subst r := by
  have := IsAddTorsionFree.of_module_rat A
  have hs : HasSubst r := HasSubst.of_constantCoeff_zero' hr
  have hw : constantCoeff ((exp A).subst r) = 1 := by
    have h0 := constantCoeff_subst_eq_zero hr (exp A - 1) (by simp)
    rw [← coe_substAlgHom hs, map_sub, map_one, map_sub, map_one, coe_substAlgHom] at h0
    exact sub_eq_zero.1 h0
  obtain ⟨w, hwu⟩ := isUnit_iff_constantCoeff.2 (hw.symm ▸ isUnit_one)
  have hd : derivative A (w : PowerSeries A) = w * derivative A r := by
    rw [hwu, derivative_subst hs, derivative_exp]
  have hww : (w : PowerSeries A) * ↑w⁻¹ = 1 := w.mul_inv
  rw [← hwu, ← Units.mul_inv_eq_one]
  refine derivative.ext ?_ ?_
  · rw [Derivation.leibniz, derivative_inv, hd, h, smul_eq_mul, smul_eq_mul,
      Derivation.map_one_eq_zero]
    linear_combination (-(u * ↑w⁻¹ * derivative A r)) * hww
  · have h1 := congrArg constantCoeff hww
    rwa [map_mul, hwu, hw, ← hu, ← map_mul] at h1

namespace Supplements

/-- **The normalised state is the torsion factor times the exponential of the connected graphs**,
those without fields first, where one stands for the empty graph. -/
theorem isNormalisedFeynmanState_iff_exp {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : PolarisedManifold (n + 1)} {gf gf' : GaugeFixing P} {V : Interaction (n + 1) P.M ι}
    {c : ResidualBases gf} {c' : ResidualBases gf'}
    (hint : FeynmanStateConverges V c'.gaugeData P.orientation P.boundaryOrientation)
    {Ψ : List (c.gaugeData.variables ι).Point → StateRing} :
    IsNormalisedFeynmanState V c c' Ψ ↔ ∃ (e : ℤ) (z : ℂ),
      IsTorsionFactor c (Fintype.card ι) (HahnSeries.single e z) ∧
      Ψ = constantCoefficient z e • comap (c.transition ι c') (fun l =>
        (PowerSeries.exp (LaurentPolynomial ℂ)).subst
            (graphClassState V c'.gaugeData IsRootedGraph [] - 1) *
          exp (graphClassState V c'.gaugeData IsConnectedPairing) l) := by
  have hdeg : ∀ r, c'.gaugeData.deg r ≤ n + 1 + 1 := fun r => Nat.lt_succ_iff.1 r.1.2
  have hv : feynmanState V c'.gaugeData P.orientation P.boundaryOrientation [] =
      (PowerSeries.exp (LaurentPolynomial ℂ)).subst
        (graphClassState V c'.gaugeData IsRootedGraph [] - 1) := by
    refine PowerSeries.eq_exp_subst_of_derivative ?_ ?_ ?_
    · have h0 : PowerSeries.coeff 0
          (graphClassState V c'.gaugeData IsRootedGraph []) = 1 := by
        rw [← coeff_zero_feynmanState_empty (V := V) (G := c'.gaugeData) P.orientation
          P.boundaryOrientation, ← graphClassState_true, graphClassState, graphClassState,
          PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        refine congrArg _ (Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Γ _ => ?_)
        rw [if_pos trivial, if_pos]
        exact fun β hβ => hβ.choose.elim0
      rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, sub_self]
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact coeff_zero_feynmanState_empty P.orientation P.boundaryOrientation
    · rw [map_sub, Derivation.map_one_eq_zero, sub_zero]
      exact derivative_feynmanState_nil hdeg fun k τ Γ hΓ => hint k τ [] Γ hΓ
  have he : feynmanState V c'.gaugeData P.orientation P.boundaryOrientation = fun l =>
      (PowerSeries.exp (LaurentPolynomial ℂ)).subst
          (graphClassState V c'.gaugeData IsRootedGraph [] - 1) *
        exp (graphClassState V c'.gaugeData IsConnectedPairing) l :=
    funext fun l => hv ▸ feynmanState_eq_mul_exp hdeg hint l
  rw [IsNormalisedFeynmanState, he]

end Supplements
