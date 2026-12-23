/-
The sign of a torus knot in the proofs as the sign of a minimal model.
-/
import Canon.Lemmas.EichlerIntegral.TorusModular
import Canon.QuantumModular.PeriodicSign

/-!
# The sign of a torus knot

The coloured Jones value of the torus knot `T(p, q)` is the limit of an Eichler integral whose
coefficients are a sign of period `2pq`.  It is the sign of the minimal model `M(p, q)` at the label
`(p - 1, 1)`.

## Main result

* `Published3.Links.TorusSign.torusChar_eq`
-/

open EichlerIntegral QuantumModular

namespace Published3.Links.TorusSign

/-- **The sign of the torus knot `T(p, q)`**, for coprime `p, q ≥ 2`, is the official sign of the
minimal model `M(p, q)` at the label `(p - 1, 1)`. -/
theorem torusChar_eq {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p.Coprime q) (n : ℤ) :
    torusChar p q n = minimalModelSign p q (p - 1) 1 n := by
  have : NeZero (2 * p * q) := ⟨by positivity⟩
  have hlt := add_lt_mul_of_coprime hp hq hpq
  have hM : 2 * p * q = p * q + p * q := by ring
  have key (k : ℕ) (hk : k < 2 * p * q) (m : ℤ) (hm : m ≡ k [ZMOD (2 * p * q : ℕ)]) :
      residueInd (2 * p * q) k (n : ZMod (2 * p * q)).val =
        if n ≡ m [ZMOD (2 * p * q : ℕ)] then 1 else 0 := by
    rw [residueInd, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    refine if_congr ?_ rfl rfl
    have h : (n : ZMod (2 * p * q)) = (k : ℤ) ↔ n ≡ m [ZMOD (2 * p * q : ℕ)] := by
      rw [ZMod.intCast_eq_intCast_iff]
      exact ⟨fun h => h.trans hm.symm, fun h => h.trans hm⟩
    rw [← h, Int.cast_natCast]
    exact ⟨fun h => by rw [← h, ZMod.natCast_zmod_val], fun h => by rw [h, ZMod.val_cast_of_lt hk]⟩
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  have h1 : (((p - 1) * q : ℕ) : ℤ) = p * q - q := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, sub_mul, one_mul]
  rw [torusChar, torusSign, Int.cast_inj,
    key (p * q - p - q) (by omega) (p * q - q - p) (by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      exact Int.modEq_iff_dvd.2 ⟨0, by push_cast; ring⟩),
    key (p * q + p + q) (by omega) (-(p * q - q) + p)
      (Int.modEq_iff_dvd.2 ⟨1, by push_cast; ring⟩),
    key (p * q + p - q) (by omega) (p * q - q + p) (by
      rw [Nat.cast_sub (by omega)]
      exact Int.modEq_iff_dvd.2 ⟨0, by push_cast; ring⟩),
    key (p * q + q - p) (by omega) (-(p * q - q) - p) (by
      rw [Nat.cast_sub (by omega)]
      exact Int.modEq_iff_dvd.2 ⟨1, by push_cast; ring⟩),
    minimalModelSign, Fintype.sum_prod_type, huniv]
  simp only [Finset.sum_insert (show (1 : ℤˣ) ∉ ({-1} : Finset ℤˣ) by decide),
    Finset.sum_singleton, h1]
  push_cast
  simp only [one_mul, neg_mul, ← sub_eq_add_neg]
  split_ifs <;> rfl

end Published3.Links.TorusSign
