/-
The flow of a vector field as a homomorphism to power series.
-/
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The flow of a vector field

A derivation of a commutative algebra `H` whose coefficients are power series, and a point of `H`,
determine a homomorphism from `H` to power series: the values of the functions along the flow.

## Main results

* `StatementNotions.exists_flow`: the flow exists.
-/

open scoped PowerSeries

namespace StatementNotions

open PowerSeries in
/-- **The flow of a vector field** that depends on the time, from a point. -/
theorem exists_flow {k R H ι : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    [CommRing H] [Algebra k H] [Fintype ι] (ε : H →ₐ[k] R) (δ : ι → Derivation k H H)
    (q : ι → R⟦X⟧) : ∃ W : H →ₐ[k] R⟦X⟧, ∀ f, constantCoeff (W f) = ε f ∧
      PowerSeries.derivative R (W f) = ∑ i, W (δ i f) * q i := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → H →ₗ[k] R, ∀ n, c n = (if n = 0 then ε.toLinearMap else 0) +
      (n : k)⁻¹ • ∑ i, ∑ j : Fin n, LinearMap.mulRight k (coeff (n - 1 - j) (q i)) ∘ₗ c j ∘ₗ
        (δ i : H →ₗ[k] H) := ⟨Nat.strongRec fun n c ↦ (if n = 0 then ε.toLinearMap else 0) +
      (n : k)⁻¹ • ∑ i, ∑ j : Fin n, LinearMap.mulRight k (coeff (n - 1 - j) (q i)) ∘ₗ c j j.2 ∘ₗ
        (δ i : H →ₗ[k] H), Nat.strongRec_eq _⟩
  let W : H →ₗ[k] R⟦X⟧ :=
    { toFun := fun f ↦ .mk fun n ↦ c n f
      map_add' := fun f g ↦ PowerSeries.ext fun n ↦ by simp
      map_smul' := fun r f ↦ PowerSeries.ext fun n ↦ by simp }
  have hcW (n f) : coeff n (W f) = c n f := coeff_mk n fun n ↦ c n f
  have h0 (f) : constantCoeff (W f) = ε f := by
    rw [← coeff_zero_eq_constantCoeff_apply, hcW, hc]
    simp
  have hn (n : ℕ) (x : R) : x * (n + 1) = (n + 1 : k) • x := by
    rw [Algebra.smul_def, map_add, map_natCast, map_one, mul_comm]
  have hW (f) : PowerSeries.derivative R (W f) = ∑ i, W (δ i f) * q i := by
    ext n
    rw [coeff_derivative, hcW, hc, hn, map_sum]
    simp [coeff_mul, hcW, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range,
      smul_inv_smul₀ (Nat.cast_add_one_ne_zero (R := k) n)]
  -- the flow is determined by its derivative
  have hext (φ : R⟦X⟧) (n) (h0 : constantCoeff φ = 0) (h : X ^ n ∣ PowerSeries.derivative R φ) :
      X ^ (n + 1) ∣ φ := X_pow_dvd_iff.2 fun m hm ↦ by
    cases m with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, h0]
    | succ m =>
      have h1 := X_pow_dvd_iff.1 h m (by omega)
      rw [coeff_derivative, hn] at h1
      exact (smul_eq_zero_iff_right (Nat.cast_add_one_ne_zero (R := k) m)).1 h1
  have hzero (φ : R⟦X⟧) (h : ∀ n, X ^ n ∣ φ) : φ = 0 :=
    PowerSeries.ext fun n ↦ X_pow_dvd_iff.1 (h (n + 1)) n n.lt_succ_self
  have h1 : W 1 = 1 := sub_eq_zero.1 (hzero _ fun n ↦ (pow_dvd_pow X n.le_succ).trans
    (hext _ n (by rw [map_sub, h0, map_one, map_one, sub_self]) (by simp [hW])))
  have hmul (n) : ∀ f g, X ^ n ∣ W (f * g) - W f * W g := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro f g
      refine hext _ n (by rw [map_sub, h0, map_mul, map_mul, h0, h0, sub_self]) ?_
      have h2 : PowerSeries.derivative R (W (f * g) - W f * W g) = ∑ i,
          ((W (f * δ i g) - W f * W (δ i g)) + (W (g * δ i f) - W g * W (δ i f))) * q i := by
        rw [map_sub, Derivation.leibniz, hW, hW, hW, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul]
        ring
      rw [h2]
      exact Finset.dvd_sum fun i _ ↦ ((ih _ _).add (ih _ _)).mul_right _
  exact ⟨.ofLinearMap W h1 fun f g ↦ sub_eq_zero.1 (hzero _ fun n ↦ hmul n f g),
    fun f ↦ ⟨h0 f, hW f⟩⟩

end StatementNotions
