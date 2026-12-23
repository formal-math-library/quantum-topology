import Canon.Lemmas.EichlerIntegral.TorusValue
import Canon.QuantumModular.PeriodicSign

/-!
# The periodic sign of a torus knot

The proofs on the coloured Jones values of the torus knot `T(p, q)` use a sign of period `2pq`. It
is the official sign of the minimal model `M(p, q)` at the label `(p - 1, 1)`.

## Main results

* `torusSign_eq`
-/

open EichlerIntegral QuantumModular

namespace Published3.Links.TorusKnotSign

/-- **The sign of a torus knot** `T(p, q)` is the official sign of the minimal model `M(p, q)` at
the label `(p - 1, 1)`. -/
theorem torusSign_eq {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (h : p.Coprime q) (n : ℕ) :
    torusSign p q n = minimalModelSign p q (p - 1) 1 n := by
  have hlt := add_lt_mul_of_coprime hp hq h
  have h2 : 2 * p * q = p * q + p * q := by ring
  have h1 : (((p - 1) * q : ℕ) : ℤ) = p * q - q := by rw [Nat.sub_one_mul]; omega
  have key (e₁ e₂ : ℤˣ) (r : ℕ) (k : ℤ) (hr : r < 2 * p * q)
      (hk : (e₁ * ((p - 1) * q : ℕ) + e₂ * (1 * p : ℕ) : ℤ) - r = 2 * p * q * k) :
      (if (n : ℤ) ≡ e₁ * ((p - 1) * q : ℕ) + e₂ * (1 * p : ℕ) [ZMOD 2 * p * q]
        then -((e₁ * e₂ : ℤˣ) : ℤ) else 0) = -((e₁ * e₂ : ℤˣ) : ℤ) * residueInd (2 * p * q) r n := by
    have hc := Int.modEq_iff_dvd.2 ⟨k, hk⟩
    have e : n % (2 * p * q) = r ↔ n ≡ r [MOD 2 * p * q] := by rw [Nat.ModEq, Nat.mod_eq_of_lt hr]
    rw [residueInd, mul_ite, mul_one, mul_zero]
    refine if_congr (Iff.symm (e.trans ((Int.natCast_modEq_iff (n := 2 * p * q)).symm.trans ?_)))
      rfl rfl
    push_cast
    exact ⟨fun h => h.trans hc, fun h => h.trans hc.symm⟩
  rw [torusSign, minimalModelSign, Fintype.sum_prod_type, UnitsInt.univ]
  simp only [Finset.sum_insert (show (1 : ℤˣ) ∉ {-1} by decide), Finset.sum_singleton]
  have c1 : ((p * q + p - q : ℕ) : ℤ) = p * q + p - q := by omega
  have c2 : ((p * q - p - q : ℕ) : ℤ) = p * q - p - q := by omega
  have c3 : ((p * q + q - p : ℕ) : ℤ) = p * q + q - p := by omega
  rw [key 1 1 (p * q + p - q) 0 (by omega) (by rw [h1, c1]; simp; ring),
    key 1 (-1) (p * q - p - q) 0 (by omega) (by rw [h1, c2]; simp; ring),
    key (-1) 1 (p * q + p + q) (-1) (by omega) (by rw [h1]; simp; ring),
    key (-1) (-1) (p * q + q - p) (-1) (by omega) (by rw [h1, c3]; simp; ring)]
  simp
  ring

end Published3.Links.TorusKnotSign
