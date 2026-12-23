/-
Laurent polynomials that a rotation of the variable multiplies by a scalar.
-/
import Canon.Lemmas.QuantumGroup.LaurentSubalgebra
import Canon.Lemmas.RootSystem.FormDenominator
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Laurent polynomials that a rotation of the variable multiplies by a scalar

Let `x` be a Laurent polynomial with integer coefficients in a power of the variable, and `ζ` a root
of unity of order `N`.  If the substitution of `ζ X` for `X` multiplies `x` by a power of `ζ`, then
the exponents of `x` are congruent modulo `N`.

## Main results

* `QuantumInvariant.SignTwist.exists_ringHom_map_X`: the substitution.
* `QuantumInvariant.SignTwist.exists_eq_zpow_mul_of_map_eq`: the exponents.
-/

namespace QuantumInvariant

namespace SignTwist

open QuantumGroup

/-- The substitution of `ζ X` for the variable, as a homomorphism of fields from `ℚ(X)` to
`ℂ(X)`. -/
theorem exists_ringHom_map_X (ζ : ℂˣ) :
    ∃ φ : RatFunc ℚ →+* RatFunc ℂ, φ RatFunc.X = RatFunc.C (ζ : ℂ) * RatFunc.X := by
  have ht : Transcendental ℂ (RatFunc.C (ζ : ℂ) * (RatFunc.X : RatFunc ℂ)) := fun h => by
    have h1 := (isAlgebraic_algebraMap (A := RatFunc ℂ) ((ζ⁻¹ : ℂˣ) : ℂ)).mul h
    rw [RatFunc.algebraMap_eq_C, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at h1
    exact RatFunc.transcendental_X h1
  let φ : Polynomial ℚ →+* RatFunc ℂ :=
    (Polynomial.aeval (R := ℂ) (RatFunc.C (ζ : ℂ) * (RatFunc.X : RatFunc ℂ))).toRingHom.comp
      (Polynomial.mapRingHom (algebraMap ℚ ℂ))
  have hφ : Function.Injective φ := (transcendental_iff_injective.1 ht).comp
    (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective)
  refine ⟨RatFunc.liftRingHom φ (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hφ), ?_⟩
  rw [← RatFunc.algebraMap_X, RatFunc.liftRingHom_algebraMap]
  simp [φ]

/-- The powers of the variable are linearly independent over the constants. -/
theorem linearIndependent_X_zpow :
    LinearIndependent ℂ fun n : ℤ => (RatFunc.X : RatFunc ℂ) ^ n := by
  refine linearIndependent_iff'.2 fun S g hg n hn => ?_
  have h := laurentAEval_injective (R₀ := ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
    (RatFunc.transcendental_X (K := ℂ))
    (a₁ := ∑ n ∈ S, LaurentPolynomial.C (g n) * LaurentPolynomial.T n) (a₂ := 0) (by
      rw [map_sum, map_zero, ← hg]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, laurentAEval_C, laurentAEval_T, Algebra.smul_def, Units.val_zpow_eq_zpow_val]
      rfl)
  have h1 := congrArg (fun P => P.coeff n) h
  simpa [← LaurentPolynomial.single_eq_C_mul_T, Finsupp.single_apply, hn] using h1

/-- **The exponents.**  A Laurent polynomial in `X ^ a` that the substitution of `ζ X` for `X`
multiplies by a power of `ζ` is a power of `X ^ a` times a Laurent polynomial in `X ^ N`, where `N`
is the order of `ζ`. -/
theorem exists_eq_zpow_mul_of_map_eq {a N : ℤ} (ha : a ≠ 0) {x : RatFunc ℚ}
    (hx : x ∈ Subring.closure {(RatFunc.X : RatFunc ℚ) ^ a, (RatFunc.X : RatFunc ℚ) ^ (-a)})
    {ζ : ℂˣ} (hζ : ∀ n : ℤ, ζ ^ n = 1 → N ∣ n) {φ ψ : RatFunc ℚ →+* RatFunc ℂ} (hφ : φ RatFunc.X = RatFunc.X)
    (hψ : ψ RatFunc.X = RatFunc.C (ζ : ℂ) * RatFunc.X) {p : ℤ}
    (h : ψ x = RatFunc.C ((ζ ^ p : ℂˣ) : ℂ) * φ x) :
    ∃ k : ℤ, ∃ f ∈ Subring.closure {(RatFunc.X : RatFunc ℚ) ^ N, (RatFunc.X : RatFunc ℚ) ^ (-N)},
      x = ((RatFunc.X : RatFunc ℚ) ^ a) ^ k * f := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hsub : (Submonoid.closure {(RatFunc.X : RatFunc ℚ) ^ a, (RatFunc.X : RatFunc ℚ) ^ (-a)} :
      Set (RatFunc ℚ)) ⊆ Set.range fun n : ℤ => RatFunc.X ^ (a * n) := fun y hy => by
    induction hy using Submonoid.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
    | one => exact ⟨0, by simp⟩
    | mul y z _ _ hy hz =>
      obtain ⟨m, rfl⟩ := hy
      obtain ⟨n, rfl⟩ := hz
      exact ⟨m + n, by simp only [mul_add, zpow_add₀ hX]⟩
  have hx' := AddSubgroup.closure_mono hsub (Subring.mem_closure_iff.1 hx)
  rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup] at hx'
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx'
  have hmap : ∀ χ : RatFunc ℚ →+* RatFunc ℂ, χ (c.sum fun n r => r • RatFunc.X ^ (a * n)) =
      ∑ n ∈ c.support, c n • χ RatFunc.X ^ (a * n) := fun χ => by
    simp only [Finsupp.sum, map_sum, map_zsmul, map_zpow₀]
  have key : ∀ n ∈ c.support, ζ ^ (a * n) = ζ ^ p := fun n hn => by
    have h1 := linearIndependent_iff'.1 (linearIndependent_X_zpow.comp _ (mul_right_injective₀ ha))
      c.support (fun n => (c n : ℂ) * (((ζ ^ (a * n) : ℂˣ) : ℂ) - ((ζ ^ p : ℂˣ) : ℂ))) (by
        rw [hmap, hmap, hφ, hψ, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
        rw [← h]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Function.comp_apply, mul_zpow, ← map_zpow₀, ← Units.val_zpow_eq_zpow_val,
          Algebra.smul_def, RatFunc.algebraMap_eq_C, map_mul, map_sub, map_intCast, zsmul_eq_mul,
          zsmul_eq_mul]
        ring) n hn
    refine Units.ext (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left ?_))
    exact_mod_cast Finsupp.mem_support_iff.1 hn
  by_cases hc : c.support.Nonempty
  · obtain ⟨k, hk⟩ := hc
    refine ⟨k, c.sum fun n r => r • RatFunc.X ^ (a * (n - k)), Subring.sum_mem _ fun n hn =>
      Subring.zsmul_mem _ ?_ _, ?_⟩
    · obtain ⟨j, hj⟩ := hζ (a * (n - k)) (by
        rw [mul_sub, zpow_sub, key n hn, key k hk, mul_inv_cancel])
      rw [hj, zpow_mul, zpow_neg]
      exact CartanDatum.zpow_mem_closure_pair _ j
    · rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_smul_comm, ← zpow_mul, ← zpow_add₀ hX]
      congr 2
      ring
  · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hc
    exact ⟨0, 0, Subring.zero_mem _, by rw [hc, Finsupp.sum_zero_index, mul_zero]⟩

end SignTwist

end QuantumInvariant
