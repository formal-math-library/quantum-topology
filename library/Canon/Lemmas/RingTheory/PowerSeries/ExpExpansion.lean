import Canon.RingTheory.PowerSeries.ExpExpansion
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Properties of the expansion at `T = e^{c h}`

Lemmas on `PowerSeries.expUnitB` and `LaurentPolynomial.expExpansion` for use in proofs.

## Main statements

* `PowerSeries.expUnit_add`, `PowerSeries.expUnit_zpow`: the exponential law.
* `LaurentPolynomial.expExpansion_T_eq_expUnit`: `Tᵏ ↦ e^{k c h}`.
* `LaurentPolynomial.coeff_expExpansion_eq_sum`: the coefficients of the expansion.
* `LaurentPolynomial.expExpansion_mapDomain_mul`: expanding `p(Tᵐ)` at `T = e^{c h}` is
  expanding `p` at `T = e^{m c h}`.
* `LaurentPolynomial.rescale_expSubst`: the substitution `T = e^h` of
  `LaurentPolynomial.expSubstB`, followed by the rescaling of `h` by `c`, is the expansion at
  `T = e^{c h}`.
* `LaurentPolynomial.expExpansion_injective`: for `c ≠ 0` the expansion is injective.
* `LaurentPolynomial.constantCoeff_expExpansion_eq_eval₂`: the constant coefficient of the
  expansion is the value at `T = 1`.
-/

/-- If `∑ i ∈ s, a i * x i ^ n = 0` for all `n`, where the `x i` are distinct elements of a
domain, then all `a i` vanish. -/
theorem Finset.eq_zero_of_forall_sum_mul_pow_eq_zero {ι R : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (a x : ι → R) (hx : Set.InjOn x s)
    (h : ∀ n : ℕ, ∑ i ∈ s, a i * x i ^ n = 0) {i : ι} (hi : i ∈ s) : a i = 0 := by
  classical
  have hP : ∀ P : Polynomial R, ∑ j ∈ s, a j * P.eval (x j) = 0 := by
    intro P
    have h1 : ∀ j ∈ s, a j * P.eval (x j) =
        ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n * (a j * x j ^ n) := by
      intro j _
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [← Finset.mul_sum, h n, mul_zero]
  have h2 := hP (∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (x j)))
  rw [Finset.sum_eq_single_of_mem i hi] at h2
  · rw [Polynomial.eval_prod] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exfalso
      obtain ⟨j, hj, h4⟩ := Finset.prod_eq_zero_iff.mp h3
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h4
      exact (Finset.ne_of_mem_erase hj) (hx (Finset.mem_of_mem_erase hj) hi h4.symm)
  · intro j hj hji
    rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, hj⟩), mul_zero]
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

namespace PowerSeries

/-- The underlying series of the unit `e^{c h}`. -/
theorem coe_expUnit (c : ℚ) :
    ((expUnitB c : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = rescale c (exp ℚ) :=
  rfl

/-- The underlying series of the inverse of the unit `e^{c h}` is `e^{-c h}`. -/
theorem coe_inv_expUnit (c : ℚ) :
    (((expUnitB c)⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = rescale (-c) (exp ℚ) :=
  rfl

/-- `e^{(a + b) h} = e^{a h} e^{b h}` as units. -/
theorem expUnit_add (a b : ℚ) : expUnitB (a + b) = expUnitB a * expUnitB b := by
  apply Units.ext
  rw [Units.val_mul, coe_expUnit, coe_expUnit, coe_expUnit, exp_mul_exp_eq_exp_add]

/-- `e^{-a h}` is the inverse of the unit `e^{a h}`. -/
theorem expUnit_neg (a : ℚ) : expUnitB (-a) = (expUnitB a)⁻¹ :=
  Units.ext rfl

/-- `(e^{a h})ᵏ = e^{k a h}` for every integer `k`. -/
theorem expUnit_zpow (a : ℚ) (k : ℤ) : expUnitB a ^ k = expUnitB (k * a) := by
  have h0 : expUnitB 0 = 1 := by
    apply Units.ext
    rw [coe_expUnit, rescale_zero]
    simp
  induction k with
  | zero => rw [zpow_zero, Int.cast_zero, zero_mul, h0]
  | succ n ih =>
    rw [zpow_add_one, ih, ← expUnit_add]
    congr 1
    push_cast
    ring
  | pred n ih =>
    rw [zpow_sub_one, ih, ← expUnit_neg, ← expUnit_add]
    congr 1
    push_cast
    ring

/-- The coefficients of `e^{c h}` are `cⁿ / n!`. -/
theorem coeff_coe_expUnit (c : ℚ) (n : ℕ) :
    coeff n ((expUnitB c : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = c ^ n / (n.factorial : ℚ) := by
  rw [coe_expUnit, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

end PowerSeries

namespace LaurentPolynomial

open PowerSeries

/-- A monomial `Tᵏ` goes to `e^{k c h}` under the expansion at `T = e^{c h}`. -/
theorem expExpansion_T_eq_expUnit (c : ℚ) (k : ℤ) :
    expExpansion c (T k) = ((expUnitB (k * c) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  rw [expExpansion, eval₂_T, expUnit_zpow]

/-- The expansion of the monomial `a Tᵏ`. -/
theorem expExpansion_C_mul_T_eq (c : ℚ) (a k : ℤ) :
    expExpansion c (C a * T k) =
      (a : PowerSeries ℚ) * ((expUnitB (k * c) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  rw [map_mul, expExpansion_T_eq_expUnit, expExpansion, eval₂_C]
  simp

/-- The coefficient of `hⁿ` in the expansion of `∑ aₖ Tᵏ` at `T = e^{c h}` is
`(∑ aₖ (k c)ⁿ) / n!`. -/
theorem coeff_expExpansion_eq_sum (c : ℚ) (p : LaurentPolynomial ℤ) (n : ℕ) :
    coeff n (expExpansion c p) =
      (∑ k ∈ p.coeff.support, (p.coeff k : ℚ) * ((k : ℚ) * c) ^ n) / (n.factorial : ℚ) := by
  have key : ∀ p : LaurentPolynomial ℤ, coeff n (expExpansion c p) =
      (p.coeff.sum fun k a => (a : ℚ) * ((k : ℚ) * c) ^ n) / (n.factorial : ℚ) := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add, hp, hq, ← add_div]
      congr 1
      symm
      exact Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)
    | C_mul_T k a =>
      rw [expExpansion_C_mul_T_eq, ← single_eq_C_mul_T]
      have h1 : ((a : ℤ) : PowerSeries ℚ) = PowerSeries.C (a : ℚ) := by simp
      rw [h1, PowerSeries.coeff_C_mul, coeff_coe_expUnit, ← mul_div_assoc]
      congr 1
      symm
      exact Finsupp.sum_single_index (by simp)
  rw [key p]
  rfl

/-- Expanding `p(Tᵐ)` at `T = e^{c h}` is expanding `p` at `T = e^{m c h}`. -/
theorem expExpansion_mapDomain_mul (c : ℚ) (m : ℤ) (p : LaurentPolynomial ℤ) :
    expExpansion c (AddMonoidAlgebra.mapDomain (fun k : ℤ => m * k) p) =
      expExpansion (m * c) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, hp, hq]
  | C_mul_T k a =>
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.mapDomain_single, single_eq_C_mul_T,
      single_eq_C_mul_T, expExpansion_C_mul_T_eq, expExpansion_C_mul_T_eq]
    congr 3
    push_cast
    ring

/-- Rescaling `h` to `a h` in the expansion at `T = e^{c h}` gives the expansion at
`T = e^{a c h}`. -/
theorem rescale_expExpansion (a c : ℚ) (p : LaurentPolynomial ℤ) :
    rescale a (expExpansion c p) = expExpansion (a * c) p := by
  ext n
  rw [coeff_rescale, coeff_expExpansion_eq_sum, coeff_expExpansion_eq_sum, ← mul_div_assoc,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The substitution `T = e^h` followed by the rescaling of `h` by `c` is the expansion at
`T = e^{c h}`. -/
theorem rescale_expSubst (c : ℚ) (p : LaurentPolynomial ℤ) :
    rescale c (expSubstB p) = expExpansion c p := by
  rw [expSubstB, rescale_expExpansion, mul_one]

/-- The expansion at `T = e^h`, with `h` rescaled by `c`, is the expansion at `T = e^{c h}`;
with `LaurentPolynomial.expSubstB` unfolded, this turns a statement about the substitution into
one about the expansions. -/
theorem rescale_expExpansion_one (c : ℚ) (p : LaurentPolynomial ℤ) :
    rescale c (expExpansion 1 p) = expExpansion c p :=
  rescale_expSubst c p

/-- Expanding `p(T⁻¹)` at `T = e^{c h}` is expanding `p` at `T = e^{-c h}`. -/
theorem expExpansion_invert_eq (c : ℚ) (p : LaurentPolynomial ℤ) :
    expExpansion c (invert p) = expExpansion (-c) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T k a =>
    rw [map_mul, invert_C, invert_T, expExpansion_C_mul_T_eq, expExpansion_C_mul_T_eq]
    congr 3
    push_cast
    ring

/-- For `c ≠ 0` the expansion at `T = e^{c h}` is injective: an integer Laurent polynomial is
determined by its expansion. -/
theorem expExpansion_injective {c : ℚ} (hc : c ≠ 0) : Function.Injective (expExpansion c) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h : ∀ n : ℕ, ∑ k ∈ p.coeff.support, (p.coeff k : ℚ) * ((k : ℚ) * c) ^ n = 0 := by
    intro n
    have h1 := coeff_expExpansion_eq_sum c p n
    rw [hp, map_zero, eq_comm, div_eq_zero_iff] at h1
    exact h1.resolve_right (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have hinj : Set.InjOn (fun k : ℤ => (k : ℚ) * c) (p.coeff.support : Set ℤ) := by
    intro a _ b _ hab
    exact_mod_cast mul_right_cancel₀ hc hab
  ext k
  by_contra hk
  have hk' : k ∈ p.coeff.support := Finsupp.mem_support_iff.mpr hk
  have h2 := Finset.eq_zero_of_forall_sum_mul_pow_eq_zero p.coeff.support
    (fun k => (p.coeff k : ℚ)) (fun k : ℤ => (k : ℚ) * c) hinj h hk'
  exact hk (by exact_mod_cast h2)

/-- The constant coefficient of the expansion of a Laurent polynomial at `T = e^{c h}` is its
value at `T = 1`. -/
theorem constantCoeff_expExpansion_eq_eval₂ (c : ℚ) (p : LaurentPolynomial ℤ) :
    constantCoeff (expExpansion c p) = ((eval₂ (RingHom.id ℤ) 1 p : ℤ) : ℚ) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, Int.cast_add]
  | C_mul_T k a =>
    rw [expExpansion_C_mul_T_eq, map_mul, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeff_coe_expUnit, map_mul, eval₂_C, eval₂_T]
    simp

end LaurentPolynomial
