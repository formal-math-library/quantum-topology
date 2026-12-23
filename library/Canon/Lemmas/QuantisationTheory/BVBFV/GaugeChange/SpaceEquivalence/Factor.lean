/-
The constant factor of a change of propagator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.PathExponential
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.ValueProduct
import Canon.FieldTheoryResults.BVBFV.Conjugation

/-!
# The factor of the closed clusters

The solution `E` of `dE/dt = -k E` starting at one is one if `k = 0`.  If in `k` the number of
vertices is at most twice the power of `ħ`, so it is in `E` at each time, and its value with the
vertex variable at one is a framing series starting with one.

## Main results

* `QuantisationTheory.BVBFV.evalTime_factor_eq_one`: the case `k = 0`.
* `QuantisationTheory.BVBFV.hasOrderBound_evalTime_factor`: the bound.
* `QuantisationTheory.BVBFV.exists_framing_value`, `QuantisationTheory.BVBFV.exists_sumsTo_one`: the
  value at one.
-/

open scoped Polynomial
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {k E : PowerSeries (LaurentPolynomial ℂ)[X]}

/-- **Without closed clusters the factor is one.** -/
theorem evalTime_factor_eq_one (hk : k = 0) (hE : timeDeriv E = -k * E) (hE₀ : evalTime 0 E = 1)
    (t : LaurentPolynomial ℂ) : evalTime t E = 1 := by
  have : CharZero (LaurentPolynomial ℂ) :=
    charZero_of_injective_ringHom (algebraMap ℂ _).injective
  have : IsAddTorsionFree (LaurentPolynomial ℂ) := IsAddTorsionFree.of_isDomain_charZero
  refine PowerSeries.ext fun K => ?_
  have h := congrArg (PowerSeries.coeff K) hE
  rw [hk, neg_zero, zero_mul, map_zero, coeff_timeDeriv] at h
  rw [← hE₀, coeff_evalTime, coeff_evalTime, Polynomial.eq_C_of_derivative_eq_zero h,
    Polynomial.eval_C, Polynomial.eval_C]

/-- **The bound of the factor.** -/
theorem coeff_factor_eq_zero
    (hk : ∀ (K m : ℕ) (e : ℤ), ((PowerSeries.coeff K k).coeff m).coeff e ≠ 0 → (K : ℤ) ≤ 2 * e)
    (hk₀ : PowerSeries.constantCoeff k = 0) (hE : timeDeriv E = -k * E) (hE₀ : evalTime 0 E = 1) :
    ∀ (K m : ℕ) (e : ℤ), 2 * e < K → ((PowerSeries.coeff K E).coeff m).coeff e = 0 := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro m e he
    cases m with
    | zero =>
      rw [Polynomial.coeff_zero_eq_eval_zero, ← coeff_evalTime, hE₀, PowerSeries.coeff_one]
      split
      · next hK =>
        exact (Finsupp.single_apply.trans (if_neg (by omega)))
      · rfl
    | succ m =>
      have h := congrArg (fun x => (Polynomial.coeff (PowerSeries.coeff K x) m).coeff e) hE
      simp only [coeff_timeDeriv, Polynomial.coeff_derivative, neg_mul, map_neg,
        Polynomial.coeff_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at h
      have hzero : ((PowerSeries.coeff K (k * E)).coeff m).coeff e = 0 := by
        rw [PowerSeries.coeff_mul, Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_sum,
          Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Polynomial.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun q _ => ?_
        by_contra hne
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.1
          (AddMonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.2 hne))
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        have hp₁ : p.1 ≠ 0 := fun h0 => by
          rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hk₀, Polynomial.coeff_zero] at ha
          simp at ha
        have h₁ := hk p.1 q.1 a (Finsupp.mem_support_iff.1 ha)
        exact Finsupp.mem_support_iff.1 hb (ih p.2 (by omega) q.2 b (by omega))
      rw [hzero, neg_zero, ← Nat.cast_succ, ← nsmul_eq_mul', AddMonoidAlgebra.coeff_smul,
        Finsupp.smul_apply, smul_eq_zero] at h
      exact h.resolve_left (Nat.succ_ne_zero m)

/-- **The bound of the factor at one time.** -/
theorem hasOrderBound_evalTime_factor
    (hk : ∀ (K m : ℕ) (e : ℤ), ((PowerSeries.coeff K k).coeff m).coeff e ≠ 0 → (K : ℤ) ≤ 2 * e)
    (hk₀ : PowerSeries.constantCoeff k = 0) (hE : timeDeriv E = -k * E) (hE₀ : evalTime 0 E = 1)
    (r : ℕ) : HasOrderBound 0 (evalTime (r : LaurentPolynomial ℂ) E) := by
  intro K e he
  by_contra hlt
  refine he ?_
  rw [coeff_evalTime, Polynomial.eval_eq_sum, Polynomial.sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← Nat.cast_pow, ← nsmul_eq_mul', AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    coeff_factor_eq_zero hk hk₀ hE hE₀ K m e (by omega), smul_zero]

/-- **The value at one of such a series is a framing series.** -/
theorem exists_framing_value {z : StateRing} (hz : HasOrderBound 0 z)
    (hz₀ : PowerSeries.constantCoeff z = 1) :
    ∃ w : LaurentSeries ℂ, w ∈ framingConstants ∧ w.coeff 0 = 1 ∧ Union.SumsTo z w := by
  obtain ⟨f, hf⟩ := exists_isValueAtOne (G := ⟨Empty, fun _ => ℂ, fun i => i.elim⟩)
    (w := fun _ => 0) (c := 0) (f := fun _ => z) fun l => by simpa using hz
  have h0 : (f []).coeff 0 = 1 := by
    rw [(hf [] 0).2, finsum_eq_single _ 0 fun K hK => Union.coeff_eq_zero_of_hasOrderBound hz
      (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, hz₀]
    simp
  refine ⟨f [], ⟨fun e he => ?_, Or.inl h0⟩, h0, hf []⟩
  rw [(hf [] e).2]
  exact finsum_eq_zero_of_forall_eq_zero fun K =>
    Union.coeff_eq_zero_of_hasOrderBound hz (by omega)

/-- The value at one of the series one is one. -/
theorem exists_sumsTo_one : HasOrderBound 0 (1 : StateRing) ∧ Union.SumsTo (1 : StateRing) 1 ∧
    (1 : LaurentSeries ℂ) ∈ signConstants ∩ framingConstants := by
  have h1 : HasOrderBound 0 (1 : StateRing) :=
    map_one (algebraMap ℝ StateRing) ▸ hasOrderBound_algebraMap 1
  obtain ⟨w, hw, -, hzw⟩ := exists_framing_value h1 (map_one _)
  obtain rfl : w = 1 := by
    ext e
    rw [(hzw e).2]
    exact ((Union.sumsTo_intCast 1 e).2.trans (finsum_congr fun K => by simp)).symm.trans
      (by simp)
  exact ⟨h1, hzw, Or.inl rfl, hw⟩

end QuantisationTheory.BVBFV

end
