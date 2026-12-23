/-
The states along a segment of propagators as one family in the time.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.TwoPointRegion
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.PathExponential
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.EdgeContinuity
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Times

/-!
# The states of a segment of propagators as polynomials in the time

To each order the integral of a graph is a polynomial in the parameter of a segment of
propagators, so the states are the values of one family of series with polynomials in the time as
coefficients, and its derivative has the variations of the edges as values.

## Main results

* `QuantisationTheory.BVBFV.hasDerivAt_coeff_eval`
* `QuantisationTheory.BVBFV.exists_stateFamily`
-/

open scoped Manifold ContDiff Polynomial
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- A polynomial with Laurent polynomials as coefficients at real times has its derivative
coefficientwise. -/
theorem hasDerivAt_coeff_eval (p : (LaurentPolynomial ℂ)[X]) (e : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (p.eval (algebraMap ℝ (LaurentPolynomial ℂ) s)).coeff e)
      (((Polynomial.derivative p).eval (algebraMap ℝ (LaurentPolynomial ℂ) t)).coeff e) t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact hp.fun_add hq
  | monomial k a =>
    have hc : ∀ r : ℝ, (a * algebraMap ℝ (LaurentPolynomial ℂ) r).coeff e =
        (r : ℂ) * a.coeff e := fun r => by
      rw [mul_comm, ← Algebra.smul_def, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        Complex.real_smul]
    have h : HasDerivAt (fun s : ℝ => ((s ^ k : ℝ) : ℂ) * a.coeff e)
        ((((k : ℝ) * t ^ (k - 1) : ℝ) : ℂ) * a.coeff e) t :=
      ((hasDerivAt_pow k t).ofReal_comp).mul_const _
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    · rw [Polynomial.derivative_monomial, Polynomial.eval_monomial, mul_assoc,
        ← map_natCast (algebraMap ℝ (LaurentPolynomial ℂ)), ← map_pow, ← map_mul, hc]
    · beta_reduce
      rw [Polynomial.eval_monomial, ← map_pow, hc]

variable {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {μ : P.PairForm n}
  {ι : Type} {V : Interaction n P.M ι}

/-- **The states of a segment of propagators are the values of one family in the time.** -/
theorem exists_stateFamily (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (hchi : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (G.chi r))
    (hchiDual : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (G.chiDual r))
    (hμ : IsSmoothOnTwoPoints P μ) :
    ∃ ψ : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X],
      (∀ (t : ℝ) l, evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t) (ψ l) =
        feynmanState V (G.withForms (G.eta + t • μ) G.chi G.chiDual) P.orientation
          P.boundaryOrientation l) ∧
      ∀ (t : ℝ) K e l, seriesCoefficient K e
          (evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t) (timeDeriv (ψ l))) =
        (edgeVariation V (G.withForms (G.eta + t • μ) G.chi G.chiDual) μ K l).coeff e := by
  classical
  have hD : (segmentPath G μ).IsSmooth := by
    refine ⟨fun i => ?_, fun i r => ?_, fun i r => ?_⟩ <;> fin_cases i
    exacts [heta, hμ, hchi r, Manifold.isSmoothForm_zero, hchiDual r, Manifold.isSmoothForm_zero]
  have hint : ∀ (K : ℕ) (l : List (G.variables ι).Point) (τ : Fin K → V.Monomial)
      (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length), ∃ p : Polynomial ℂ,
      IsGraph V G τ l Γ → ∀ t : ℝ, configurationIntegral P.orientation P.boundaryOrientation
        (graphIntegrand V (G.withForms (G.eta + t • μ) G.chi G.chiDual) τ l Γ) =
          p.eval (t : ℂ) := by
    intro K l τ Γ
    by_cases hΓ : IsGraph V G τ l Γ
    swap
    · exact ⟨0, fun h => absurd h hΓ⟩
    obtain ⟨p, hp⟩ := exists_polynomial_configurationIntegral hincl heta
      (L := (graphSlots V G τ l Γ).map ((segmentPath G μ).slotFactor Γ)) fun F hF => by
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hF
        exact GaugeFormPath.isRegular_slotFactor hD hΓ s
    refine ⟨Polynomial.C (((graphSign Γ : ℤˣ) : ℤ) : ℂ) * p, fun _ t => ?_⟩
    have hforms := segmentPath_forms (G := G) (μ := μ) t
    simp only [Prod.mk.injEq] at hforms
    obtain ⟨e₁, e₂, e₃⟩ := hforms
    have hat : graphIntegrand V ((segmentPath G μ).at' t) τ l Γ =
        graphIntegrand V (G.withForms (G.eta + t • μ) G.chi G.chiDual) τ l Γ :=
      congr(graphIntegrand V (G.withForms $e₁ $e₂ $e₃) τ l Γ)
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← (hp t).1, ← configurationIntegral_mul_left, ← hat]
    exact congrArg _ (funext fun x => funext fun y => funext fun w =>
      (segmentPath G μ).graphIntegrand_at hΓ t x y w)
  choose p hp using hint
  let q : ℕ → List (G.variables ι).Point → (LaurentPolynomial ℂ)[X] := fun K l =>
    (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      Polynomial.C (hbarMonomial (graphConstant Γ) (graphExponent Γ)) *
        (p K l τ Γ).map (algebraMap ℂ (LaurentPolynomial ℂ))
  have hψ : ∀ (t : ℝ) l, evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t)
      (PowerSeries.mk fun K => q K l) = feynmanState V (G.withForms (G.eta + t • μ) G.chi G.chiDual)
        P.orientation P.boundaryOrientation l := by
    intro t l
    refine PowerSeries.ext fun K => ?_
    rw [coeff_evalTime, PowerSeries.coeff_mk, coeff_feynmanState]
    simp only [q, Polynomial.eval_smul, Polynomial.eval_finsetSum]
    refine congrArg _ (Finset.sum_congr rfl fun τ _ => ?_)
    refine Finset.sum_congr ?_ fun Γ hΓ => ?_
    · exact @Finset.filter_congr _ _ _ (_) (_) _ fun Γ _ => (isGraph_withForms _ _ _).symm
    have hG : IsGraph V G τ l Γ :=
      (isGraph_withForms _ _ _).1 ((@Finset.mem_filter _ _ (_) _ _).1 hΓ).2
    refine Eq.trans ?_
      (graphWeight_eq (G := G.withForms (G.eta + t • μ) G.chi G.chiDual) _ _ (P := Γ)).symm
    refine Eq.trans ?_ (congrArg (fun z => hbarMonomial (graphConstant Γ * z) (graphExponent Γ))
      (hp K l τ Γ hG t).symm)
    rw [Polynomial.eval_mul, Polynomial.eval_C,
      IsScalarTower.algebraMap_apply ℝ ℂ (LaurentPolynomial ℂ), Polynomial.eval_map_apply,
      Complex.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap, hbarMonomial, hbarMonomial,
      map_mul, mul_right_comm]
  refine ⟨fun l => PowerSeries.mk fun K => q K l, hψ, fun t K e l => ?_⟩
  set Gt := G.withForms (G.eta + t • μ) G.chi G.chiDual
  have hstate : ∀ s : ℝ, seriesCoefficient K e (evalTime (algebraMap ℝ (LaurentPolynomial ℂ) s)
      (PowerSeries.mk fun K => q K l)) = ((q K l).eval
        (algebraMap ℝ (LaurentPolynomial ℂ) s)).coeff e := fun s => by
    rw [seriesCoefficient, coeff_evalTime, PowerSeries.coeff_mk]
  have heq : ∀ s : ℝ, seriesCoefficient K e (feynmanState V (Gt.withForms (Gt.eta + s • μ)
      Gt.chi Gt.chiDual) P.orientation P.boundaryOrientation l) =
        ((q K l).eval (algebraMap ℝ (LaurentPolynomial ℂ) (t + s))).coeff e := fun s => by
    have e' : G.eta + t • μ + s • μ = G.eta + (t + s) • μ := by rw [add_smul, add_assoc]
    rw [← hstate]
    refine (Eq.trans ?_ (congrArg (seriesCoefficient K e) (hψ (t + s) l).symm))
    exact congr(seriesCoefficient K e (feynmanState V (G.withForms $e' G.chi G.chiDual)
      P.orientation P.boundaryOrientation l))
  have h₁ := hasDerivAt_edgeVariation (V := V) (G := Gt) hincl (isSmoothOnTwoPointsIn_univ_iff.1
    ((isSmoothOnTwoPointsIn_univ_iff.2 heta).add ((isSmoothOnTwoPointsIn_univ_iff.2 hμ).smul t)))
    hchi hchiDual hμ K e l
  have h₂ : HasDerivAt (fun s : ℝ => ((q K l).eval
      (algebraMap ℝ (LaurentPolynomial ℂ) (t + s))).coeff e)
      (((Polynomial.derivative (q K l)).eval
        (algebraMap ℝ (LaurentPolynomial ℂ) t)).coeff e) 0 :=
    HasDerivAt.comp_const_add t 0 (by simpa using hasDerivAt_coeff_eval (q K l) e t)
  rw [seriesCoefficient, coeff_evalTime, coeff_timeDeriv, PowerSeries.coeff_mk]
  exact (h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => heq s)).unique h₁

end QuantisationTheory.BVBFV

end
