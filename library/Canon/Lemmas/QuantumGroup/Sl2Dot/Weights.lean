/-
Weights of the products `E^(a) 1_m F^(b)` and `F^(b) 1_m E^(a)` in the algebra `Uext`.
-/
import Canon.Lemmas.QuantumGroup.Sl2Dot.Basic

/-!
# Products with an idempotent in the middle

In `QuantumGroup.Sl2Dot.Uext` the divided powers move past the idempotents `1_m` with a shift of
the weight.  This file records the consequences for the products `E^(a) 1_m F^(b)` and
`F^(b) 1_m E^(a)`:

* the idempotent can be moved to the right end (`divPow_E_mul_idem_mul_divPow_F`,
  `divPow_F_mul_idem_mul_divPow_E`);
* each product is fixed by one idempotent on the left and by one on the right
  (`idem_mul_divPow_E_mul_idem_mul_divPow_F` and the three lemmas after it);
* an element fixed by two different idempotents on the same side is zero
  (`eq_zero_of_idem_mul_eq`, `eq_zero_of_mul_idem_eq`), so the two weights of a non-zero product
  are determined;
* the elements `E^(a) 1_n` are not zero (`divPow_E_mul_idem_ne_zero`).
-/

namespace QuantumGroup.Sl2Dot

/-- An idempotent in the middle moves to the right past a divided power of `F`:
`E^(a) 1_m F^(b) = E^(a) F^(b) 1_{m+2b}`. -/
theorem divPow_E_mul_idem_mul_divPow_F (a b : ℕ) (m : ℤ) :
    dividedPowerB qUnit E a * idem m * dividedPowerB qUnit F b =
      dividedPowerB qUnit E a * dividedPowerB qUnit F b * idem (m + 2 * b) := by
  rw [mul_assoc (dividedPowerB qUnit E a) (dividedPowerB qUnit F b),
    divPow_F_mul_idem b (m + 2 * b), add_sub_cancel_right, mul_assoc]

/-- An idempotent in the middle moves to the right past a divided power of `E`:
`F^(b) 1_m E^(a) = F^(b) E^(a) 1_{m-2a}`. -/
theorem divPow_F_mul_idem_mul_divPow_E (a b : ℕ) (m : ℤ) :
    dividedPowerB qUnit F b * idem m * dividedPowerB qUnit E a =
      dividedPowerB qUnit F b * dividedPowerB qUnit E a * idem (m - 2 * a) := by
  rw [mul_assoc (dividedPowerB qUnit F b) (dividedPowerB qUnit E a),
    divPow_E_mul_idem a (m - 2 * a), sub_add_cancel, mul_assoc]

/-- The product `E^(a) 1_m F^(b)` is fixed by `1_{m+2a}` on the left. -/
theorem idem_mul_divPow_E_mul_idem_mul_divPow_F (a b : ℕ) (m : ℤ) :
    idem (m + 2 * a) * (dividedPowerB qUnit E a * idem m * dividedPowerB qUnit F b) =
      dividedPowerB qUnit E a * idem m * dividedPowerB qUnit F b := by
  rw [divPow_E_mul_idem a m, ← mul_assoc, ← mul_assoc, idem_mul_idem]

/-- The product `E^(a) 1_m F^(b)` is fixed by `1_{m+2b}` on the right. -/
theorem divPow_E_mul_idem_mul_divPow_F_mul_idem (a b : ℕ) (m : ℤ) :
    dividedPowerB qUnit E a * idem m * dividedPowerB qUnit F b * idem (m + 2 * b) =
      dividedPowerB qUnit E a * idem m * dividedPowerB qUnit F b := by
  rw [divPow_E_mul_idem_mul_divPow_F, mul_assoc, idem_mul_idem]

/-- The product `F^(b) 1_m E^(a)` is fixed by `1_{m-2b}` on the left. -/
theorem idem_mul_divPow_F_mul_idem_mul_divPow_E (a b : ℕ) (m : ℤ) :
    idem (m - 2 * b) * (dividedPowerB qUnit F b * idem m * dividedPowerB qUnit E a) =
      dividedPowerB qUnit F b * idem m * dividedPowerB qUnit E a := by
  rw [divPow_F_mul_idem b m, ← mul_assoc, ← mul_assoc, idem_mul_idem]

/-- The product `F^(b) 1_m E^(a)` is fixed by `1_{m-2a}` on the right. -/
theorem divPow_F_mul_idem_mul_divPow_E_mul_idem (a b : ℕ) (m : ℤ) :
    dividedPowerB qUnit F b * idem m * dividedPowerB qUnit E a * idem (m - 2 * a) =
      dividedPowerB qUnit F b * idem m * dividedPowerB qUnit E a := by
  rw [divPow_F_mul_idem_mul_divPow_E, mul_assoc, idem_mul_idem]

/-- An element of `Uext` that is fixed by two different idempotents on the left is zero. -/
theorem eq_zero_of_idem_mul_eq {x : Uext} {m m' : ℤ} (hne : m ≠ m') (h : idem m * x = x)
    (h' : idem m' * x = x) : x = 0 :=
  calc x = idem m * (idem m' * x) := by rw [h', h]
    _ = 0 := by rw [← mul_assoc, rels.p_mul_p, if_neg hne, zero_mul]

/-- An element of `Uext` that is fixed by two different idempotents on the right is zero. -/
theorem eq_zero_of_mul_idem_eq {x : Uext} {m m' : ℤ} (hne : m ≠ m') (h : x * idem m = x)
    (h' : x * idem m' = x) : x = 0 :=
  calc x = x * idem m * idem m' := by rw [h, h']
    _ = 0 := by rw [mul_assoc, rels.p_mul_p, if_neg hne, mul_zero]

/-- The element `E^(a) 1_n` of `Uext` is not zero. -/
theorem divPow_E_mul_idem_ne_zero (a : ℕ) (n : ℤ) : dividedPowerB qUnit E a * idem n ≠ 0 := by
  have h := linearIndependent_pbw.ne_zero (0, a, n)
  intro h0
  apply h
  have h1 : dividedPowerB qUnit E a * idem n = (qFact q a)⁻¹ • (E ^ a * idem n) := by
    rw [divPow_eq, smul_mul_assoc]
  rw [h1] at h0
  rcases smul_eq_zero.1 h0 with h2 | h2
  · exact absurd h2 (inv_ne_zero (qFact_q_ne_zero a))
  · change F ^ 0 * E ^ a * idem n = 0
    rw [pow_zero, one_mul]
    exact h2

end QuantumGroup.Sl2Dot
