/-
Powers of `ħ` of combinations of coefficients at all times.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Master
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Transport

/-!
# Windows at all times

A combination of coefficients that is polynomial in the time takes functionals with powers of `ħ`
in a window to values in one finite window at all natural times.  A functional is a value of the
operator of the master equation, at a primitive with powers in a window, when every combination of
coefficients that kills these values kills it.

## Main definitions

* `QuantisationTheory.BVBFV.combinationRow`: a combination of coefficients, at all times.

## Main results

* `QuantisationTheory.BVBFV.exists_window_of_mem_timeRows`
* `QuantisationTheory.BVBFV.exists_primitive_of_combinations`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Polynomial
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Windows

variable {P : Type*}

/-- The coefficient of a power of `ħ`, as an additive map. -/
def hbarCoefficient (e : ℤ) : LaurentPolynomial ℂ →+ ℂ :=
  AddMonoidHom.mk' (fun a => a.coeff e) fun a b => by simp

@[simp]
theorem hbarCoefficient_apply (e : ℤ) (a : LaurentPolynomial ℂ) : hbarCoefficient e a = a.coeff e :=
  rfl

/-- The powers of `ħ` of the values of a polynomial at natural times. -/
theorem exists_window_eval (a : (LaurentPolynomial ℂ)[X]) :
    ∃ s : Finset ℤ, ∀ r : ℕ, ∀ e ∉ s, (a.eval (r : LaurentPolynomial ℂ)).coeff e = 0 := by
  classical
  induction a using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨s ∪ t, fun r e he => by
      simp [hs r e fun h => he (Finset.mem_union_left _ h),
        ht r e fun h => he (Finset.mem_union_right _ h)]⟩
  | monomial i x =>
    refine ⟨x.coeff.support, fun r e he => ?_⟩
    rw [Polynomial.eval_monomial, ← Nat.cast_pow, ← nsmul_eq_mul', ← hbarCoefficient_apply,
      map_nsmul, hbarCoefficient_apply, Finsupp.notMem_support_iff.1 he, smul_zero]

/-- **A combination keeps finitely many powers of `ħ` at all natural times.** -/
theorem exists_window_of_mem_timeRows {N : ℕ}
    {φ : (List P → PowerSeries (LaurentPolynomial ℂ)[X]) →+ (LaurentPolynomial ℂ)[X]}
    (hφ : φ ∈ timeRows (LaurentPolynomial ℂ) (List P) N) (w : List P → ℕ → Finset ℤ) :
    ∃ s : Finset ℤ, ∀ x : List P → StateRing, HasWindow w x → ∀ r : ℕ, ∀ e ∉ s,
      ((φ (constTime ∘ x)).eval (r : LaurentPolynomial ℂ)).coeff e = 0 := by
  classical
  induction hφ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, -, rfl⟩ := hy
    exact ⟨w p.1 p.2, fun x hx r e he => by
      simpa [coeff_constTime, seriesCoefficient] using hx p.1 p.2 e he⟩
  | zero => exact ⟨∅, fun x _ r e _ => by simp⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨s, hs⟩ := hy
    obtain ⟨t, ht⟩ := hy'
    exact ⟨s ∪ t, fun x hx r e he => by
      simp [hs x hx r e fun h => he (Finset.mem_union_left _ h),
        ht x hx r e fun h => he (Finset.mem_union_right _ h)]⟩
  | smul a y _ hy =>
    obtain ⟨s, hs⟩ := hy
    obtain ⟨t, ht⟩ := exists_window_eval a
    refine ⟨Finset.image₂ (· + ·) t s, fun x hx r e he => ?_⟩
    rw [AddMonoidHom.smul_apply, smul_eq_mul, Polynomial.eval_mul,
      AddMonoidAlgebra.coeff_mul_apply_left]
    refine Finset.sum_eq_zero fun d hd => ?_
    dsimp only
    have hd' : d ∈ t := by
      by_contra h
      exact Finsupp.mem_support_iff.1 hd (ht r d h)
    rw [hs x hx r (-d + e) (fun h => he (Finset.mem_image₂.2 ⟨d, hd', -d + e, h, by abel⟩)),
      mul_zero]

/-- A combination of coefficients of functionals, at all times. -/
def combinationRow (c : (List P × ℕ × ℤ) →₀ ℂ) :
    (List P → PowerSeries (LaurentPolynomial ℂ)[X]) →+ (LaurentPolynomial ℂ)[X] :=
  ∑ p ∈ c.support,
    Polynomial.C (LaurentPolynomial.C (c p) * LaurentPolynomial.T (-p.2.2)) •
      timeCoordinate (p.1, p.2.1)

/-- It uses the orders of the combination. -/
theorem combinationRow_mem (c : (List P × ℕ × ℤ) →₀ ℂ) :
    combinationRow c ∈
      timeRows (LaurentPolynomial ℂ) (List P) (c.support.sup fun p => p.2.1 + 1) :=
  Submodule.sum_mem _ fun _ hp => Submodule.smul_mem _ _ (timeCoordinate_mem
    (Nat.lt_of_succ_le (Finset.le_sup (f := fun p : List P × ℕ × ℤ => p.2.1 + 1) hp)))

/-- It does not depend on the time. -/
theorem derivative_combinationRow (c : (List P × ℕ × ℤ) →₀ ℂ)
    (G : List P → PowerSeries (LaurentPolynomial ℂ)[X]) :
    Polynomial.derivative (combinationRow c G) = combinationRow c (timeDeriv ∘ G) := by
  simp [combinationRow, AddMonoidHom.finsetSum_apply, coeff_timeDeriv]

/-- Its value is the combination. -/
theorem coeff_eval_combinationRow (c : (List P × ℕ × ℤ) →₀ ℂ)
    (G : List P → PowerSeries (LaurentPolynomial ℂ)[X]) (a : LaurentPolynomial ℂ) :
    ((combinationRow c G).eval a).coeff 0 =
      c.sum fun p x => x * seriesCoefficient p.2.1 p.2.2 (evalTime a (G p.1)) := by
  simp only [combinationRow, AddMonoidHom.finsetSum_apply, Polynomial.eval_finsetSum,
    AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [AddMonoidHom.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C,
    ← LaurentPolynomial.single_eq_C_mul_T, timeCoordinate_apply, seriesCoefficient,
    coeff_evalTime, AddMonoidAlgebra.coeff_single_mul_apply]
  simp

end Windows

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} [Fintype ι] (V : Interaction n M ι) (G : GaugeData n M N)
  (oN : Manifold.Orientation (𝓡 n) N)

/-- **A functional killed by all combinations that kill the values of the operator is exact**,
with a primitive with powers of `ħ` in the window. -/
theorem exists_primitive_of_combinations (hn : n ≠ 0)
    (w : List (G.variables ι).Point → ℕ → Finset ℤ) {y : List (G.variables ι).Point → StateRing}
    (h : ∀ c : (List (G.variables ι).Point × ℕ × ℤ) →₀ ℂ,
      (∀ F ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G F →
          HasDegree (-1) F → HasWindow w F →
        (c.sum fun p x => x * seriesCoefficient p.2.1 p.2.2 (masterOperator V G oN F p.1)) = 0) →
      (c.sum fun p x => x * seriesCoefficient p.2.1 p.2.2 (y p.1)) = 0) :
    ∃ ζ : List (G.variables ι).Point → StateRing,
      ζ ∈ formalFunctionals (G.variables ι) StateRing ∧ IsWordSymmetric G ζ ∧
        HasDegree (-1) ζ ∧ HasWindow w ζ ∧ masterOperator V G oN ζ = y := by
  classical
  obtain ⟨T, hT, hTx⟩ := exists_windowMap w (isFiniteLinear_primitiveExpression V G oN hn)
  obtain ⟨rw', hrow⟩ := exists_rows hT
  let target : PrimitiveEquation (ι := ι) G → StateRing := Sum.elim y fun _ => 0
  have hj : Function.Injective fun p : List (G.variables ι).Point × ℕ × ℤ =>
      ((Sum.inl p.1 : PrimitiveEquation (ι := ι) G), p.2) := fun p q hpq => by
    simp only [Prod.mk.injEq, Sum.inl.injEq] at hpq
    exact Prod.ext hpq.1 hpq.2
  set j := fun p : List (G.variables ι).Point × ℕ × ℤ =>
    ((Sum.inl p.1 : PrimitiveEquation (ι := ι) G), p.2)
  obtain ⟨x, hx⟩ := (exists_linearCombination_row_eq_iff rw'
    fun i => seriesCoefficient i.2.1 i.2.2 (target i.1)).2 fun c hc => by
      have hsplit : ∀ t : PrimitiveEquation (ι := ι) G × ℕ × ℤ → ℂ, (∀ o q, t (.inr o, q) = 0) →
          Finsupp.linearCombination ℂ t c =
            (c.comapDomain j hj.injOn).sum fun p x => x * t (j p) := by
        intro t ht
        rw [Finsupp.linearCombination_apply]
        simp only [Finsupp.sum, smul_eq_mul, Finsupp.comapDomain_apply,
          Finsupp.comapDomain_support]
        refine (Finset.sum_preimage j c.support hj.injOn (fun i => c i * t i) ?_).symm
        rintro ⟨l | o, q⟩ - hi
        · exact absurd ⟨(l, q), rfl⟩ hi
        · simp [ht]
      rw [hsplit _ fun o q => by simp [target, seriesCoefficient]]
      refine h _ fun F hF hw hd hwin => ?_
      have h0 := hsplit (fun i => T (fun p => seriesCoefficient p.2.1 p.2.2 (F p.1)) i) fun o q => by
        rw [hTx, ofWindow_seriesCoefficient hwin, primitiveExpression_inr_eq_zero V G oN hF hw hd o]
        simp [seriesCoefficient]
      simp only [hTx, ofWindow_seriesCoefficient hwin] at h0
      refine h0.symm.trans ?_
      set z : List (G.variables ι).Point × ℕ × ℤ → ℂ := fun p => seriesCoefficient p.2.1 p.2.2 (F p.1)
      have hz : (fun i : PrimitiveEquation (ι := ι) G × ℕ × ℤ => seriesCoefficient i.2.1 i.2.2
          (primitiveExpression V G oN i.1 F)) = fun i => Finsupp.linearCombination ℂ z (rw' i) :=
        funext fun i => by rw [← hrow, hTx, ofWindow_seriesCoefficient hwin]
      rw [hz, ← Finsupp.linearCombination_linearCombination, hc, map_zero]
  obtain ⟨h₁, h₂, h₃⟩ := primitive_of_primitiveExpression_inr_eq_zero V G oN
    (ζ := ofWindow w x) fun o => ext_seriesCoefficient fun K e => by
      rw [← hTx x (.inr o, K, e), hrow, hx]
      rfl
  exact ⟨ofWindow w x, h₁, h₂, h₃, fun l K e he => by rw [seriesCoefficient_ofWindow, if_neg he],
    funext fun l => ext_seriesCoefficient fun K e => by
      rw [show masterOperator V G oN (ofWindow w x) l =
        primitiveExpression V G oN (.inl l) (ofWindow w x) from rfl, ← hTx x (.inl l, K, e), hrow,
        hx]
      rfl⟩

end QuantisationTheory.BVBFV

end
