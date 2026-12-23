/-
The Weyl modules of quantum `sl₂` in the divided-power basis, as representations of the quantum
group `QuantumGroup.QuantumSlTwo`.
-/
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Presentation
import Canon.Lemmas.QuantumGroup.Sl2Weyl
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.GenericParameter
import Mathlib.Data.Matrix.Mul

/-!
# Weyl modules of `U_q(sl₂)`

Let `q` be a unit of a field `k` with `q - q⁻¹ ≠ 0`.  The matrices `Sl2Weyl.E`, `Sl2Weyl.F`,
`Sl2Weyl.K` and `Sl2Weyl.Kinv` of size `n + 1` satisfy the relations of the quantum group
`QuantumGroup.QuantumSlTwo q`, so they define a representation `weylRep q n` of it on `k^(n+1)`:
the module of highest weight `n` in its basis of divided powers `e_j = F^(j) e_0`.

## Main results

* `QuantumGroup.QuantumSlTwo.weylRep`: the representation.
* `QuantumGroup.QuantumSlTwo.weylRep_dividedPower_E`, `weylRep_dividedPower_F`: when `q` is not
  a root of unity, the divided powers act by the matrices `Sl2Weyl.EDiv`, `Sl2Weyl.FDiv` of
  Gaussian binomial coefficients.
* `QuantumGroup.QuantumSlTwo.FDiv_mulVec_single_zero`: `F^(j) e_0 = e_j`.
-/

namespace QuantumGroup

namespace QuantumSlTwo

open Matrix

variable {k : Type*} [Field k] (q : kˣ) (n : ℕ)

/-- The relation `K E K⁻¹ = q² E` for the matrices of the Weyl module. -/
theorem weyl_K_mul_E_mul_Kinv :
    Sl2Weyl.K q n * Sl2Weyl.E q n * Sl2Weyl.Kinv q n = (q : k) ^ 2 • Sl2Weyl.E q n := by
  rw [Sl2Weyl.K_mul_E, Matrix.smul_mul, mul_assoc, Sl2Weyl.K_mul_Kinv, mul_one,
    Units.val_zpow_eq_zpow_val, zpow_ofNat]

/-- The relation `K F K⁻¹ = q⁻² F` for the matrices of the Weyl module. -/
theorem weyl_K_mul_F_mul_Kinv :
    Sl2Weyl.K q n * Sl2Weyl.F q n * Sl2Weyl.Kinv q n = (q : k) ^ (-2 : ℤ) • Sl2Weyl.F q n := by
  rw [Sl2Weyl.K_mul_F, Matrix.smul_mul, mul_assoc, Sl2Weyl.K_mul_Kinv, mul_one,
    Units.val_zpow_eq_zpow_val]

/-- The relation `E F - F E = (K - K⁻¹) / (q - q⁻¹)` for the matrices of the Weyl module. -/
theorem weyl_commutator (hq : (q : k) - (q : k)⁻¹ ≠ 0) :
    Sl2Weyl.E q n * Sl2Weyl.F q n - Sl2Weyl.F q n * Sl2Weyl.E q n =
      ((q : k) - (q : k)⁻¹)⁻¹ • (Sl2Weyl.K q n - Sl2Weyl.Kinv q n) := by
  have h := Sl2Weyl.commutator q n
  rw [Units.val_inv_eq_inv_val] at h
  rw [← h, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- The Weyl module of highest weight `n` of the quantum group of `sl₂` at a unit `q` with
`q - q⁻¹ ≠ 0`, in its basis of divided powers: the algebra map to matrices of size `n + 1` that
sends `E`, `F`, `K`, `K⁻¹` to `Sl2Weyl.E`, `Sl2Weyl.F`, `Sl2Weyl.K`, `Sl2Weyl.Kinv`. -/
noncomputable def weylRep (hq : (q : k) - (q : k)⁻¹ ≠ 0) :
    QuantumSlTwo q →ₐ[k] Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  lift q (Sl2Weyl.E q n) (Sl2Weyl.F q n) (Sl2Weyl.K q n) (Sl2Weyl.Kinv q n)
    (Sl2Weyl.K_mul_Kinv q n) (Sl2Weyl.Kinv_mul_K q n) (weyl_K_mul_E_mul_Kinv q n)
    (weyl_K_mul_F_mul_Kinv q n) (weyl_commutator q n hq)

variable (hq : (q : k) - (q : k)⁻¹ ≠ 0)

/-- The Weyl representation sends `E` to the matrix `Sl2Weyl.E`. -/
@[simp]
theorem weylRep_E : weylRep q n hq (E q) = Sl2Weyl.E q n :=
  lift_E q _ _ _ _ _ _ _ _ _

/-- The Weyl representation sends `F` to the matrix `Sl2Weyl.F`. -/
@[simp]
theorem weylRep_F : weylRep q n hq (F q) = Sl2Weyl.F q n :=
  lift_F q _ _ _ _ _ _ _ _ _

/-- The Weyl representation sends `K` to the matrix `Sl2Weyl.K`. -/
@[simp]
theorem weylRep_K : weylRep q n hq (K q) = Sl2Weyl.K q n :=
  lift_K q _ _ _ _ _ _ _ _ _

/-- The Weyl representation sends `K⁻¹` to the matrix `Sl2Weyl.Kinv`. -/
@[simp]
theorem weylRep_Kinv : weylRep q n hq (Kinv q) = Sl2Weyl.Kinv q n :=
  lift_Kinv q _ _ _ _ _ _ _ _ _

/-- When `q` is not a root of unity, the Weyl representation sends the divided power `E^(r)` to
the matrix `Sl2Weyl.EDiv` of Gaussian binomial coefficients. -/
theorem weylRep_dividedPower_E (hv : ∀ m : ℤ, q ^ m = 1 → m = 0) (r : ℕ) :
    weylRep q n hq (dividedPowerB q (E q) r) = Sl2Weyl.EDiv q n r := by
  rw [map_dividedPower, weylRep_E, dividedPower_eq_inv_smul, Sl2Weyl.E_pow, smul_smul,
    inv_mul_cancel₀ (qFactorial_ne_zero q hv r), one_smul]

/-- When `q` is not a root of unity, the Weyl representation sends the divided power `F^(r)` to
the matrix `Sl2Weyl.FDiv` of Gaussian binomial coefficients. -/
theorem weylRep_dividedPower_F (hv : ∀ m : ℤ, q ^ m = 1 → m = 0) (r : ℕ) :
    weylRep q n hq (dividedPowerB q (F q) r) = Sl2Weyl.FDiv q n r := by
  rw [map_dividedPower, weylRep_F, dividedPower_eq_inv_smul, Sl2Weyl.F_pow, smul_smul,
    inv_mul_cancel₀ (qFactorial_ne_zero q hv r), one_smul]

/-- The divided powers of `F` carry the highest weight vector `e_0` to the basis vectors:
`F^(j) e_0 = e_j`. -/
theorem FDiv_mulVec_single_zero (j : Fin (n + 1)) :
    Sl2Weyl.FDiv q n j *ᵥ Pi.single 0 1 = Pi.single j 1 := by
  funext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Sl2Weyl.FDiv_apply, Pi.single_apply]
  by_cases h : i = j
  · subst h
    simp
  · have hne : ¬ (i : ℕ) = ((0 : Fin (n + 1)) : ℕ) + (j : ℕ) :=
      fun e => h (Fin.ext (by simpa using e))
    rw [if_neg h, if_neg hne]

/-- The divided powers of `F` of order larger than `n` kill the highest weight vector. -/
theorem FDiv_mulVec_single_zero_of_lt {r : ℕ} (h : n < r) :
    Sl2Weyl.FDiv q n r *ᵥ (Pi.single 0 1 : Fin (n + 1) → k) = 0 := by
  rw [Sl2Weyl.FDiv_eq_zero_of_lt q n h, Matrix.zero_mulVec]

/-- `E` kills the highest weight vector `e_0`. -/
theorem E_mulVec_single_zero : Sl2Weyl.E q n *ᵥ (Pi.single 0 1 : Fin (n + 1) → k) = 0 := by
  funext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Sl2Weyl.E_apply, if_neg (by simp), Pi.zero_apply]

/-- `K` acts on the basis vector `e_j` by `q ^ (n - 2 j)`. -/
theorem K_mulVec_single (j : Fin (n + 1)) :
    Sl2Weyl.K q n *ᵥ Pi.single j 1 = (q : k) ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) • Pi.single j 1 := by
  funext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Sl2Weyl.K, Matrix.diagonal_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, Units.val_zpow_eq_zpow_val]
  by_cases h : i = j
  · subst h
    simp
  · rw [if_neg h, if_neg h, mul_zero]

/-- An entry of a matrix is a coordinate of its value on a basis vector. -/
theorem apply_eq_mulVec_single {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m k)
    (i j : m) : M i j = (M *ᵥ Pi.single j 1) i := by
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

/-- `F^(c) e_l = 0` when `l + c > n`. -/
theorem FDiv_mulVec_single_of_lt (l : Fin (n + 1)) {c : ℕ} (h : n < (l : ℕ) + c) :
    Sl2Weyl.FDiv q n c *ᵥ (Pi.single l 1 : Fin (n + 1) → k) = 0 := by
  funext i
  have hi := i.isLt
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Sl2Weyl.FDiv_apply, if_neg (by omega),
    Pi.zero_apply]

/-- `F^(c) e_l = [n choose c] e_n` when `l + c = n`. -/
theorem FDiv_mulVec_single_of_eq (l : Fin (n + 1)) {c : ℕ} (h : (l : ℕ) + c = n) :
    Sl2Weyl.FDiv q n c *ᵥ Pi.single l 1 = qBinomial q n c • Pi.single (Fin.last n) 1 := by
  funext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Sl2Weyl.FDiv_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul]
  by_cases hi : i = Fin.last n
  · subst hi
    rw [if_pos (by simp [h]), if_pos rfl, mul_one, Fin.val_last]
  · have hne : ¬ (i : ℕ) = (l : ℕ) + c := fun e => hi (Fin.ext (by simp [e, h]))
    rw [if_neg hne, if_neg hi, mul_zero]

/-- `E^(n) e_n = e_0`: the top divided power of `E` carries the lowest weight vector to the
highest weight vector. -/
theorem EDiv_mulVec_single_last :
    Sl2Weyl.EDiv q n n *ᵥ Pi.single (Fin.last n) 1 = (Pi.single 0 1 : Fin (n + 1) → k) := by
  funext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Sl2Weyl.EDiv_apply, Pi.single_apply,
    Fin.val_last]
  by_cases hi : i = 0
  · subst hi
    simp
  · have hne : ¬ (i : ℕ) + n = n := fun e => hi (Fin.ext (by simpa using e))
    rw [if_neg hne, if_neg hi]

/-- The entries of the matrix of `F^(a) E^(m) F^(c)` on the Weyl module of highest weight `n`,
in the column `l`, when `c` is at least `n - l` and, in case of equality, `m` is at least `n`:
the entry in the row `k` is `[n choose c]` if `m = n`, `c = n - l` and `k = a`, and `0`
otherwise. -/
theorem FDiv_mul_EDiv_mul_FDiv_apply (k' l : Fin (n + 1)) (a m c : ℕ) (hc : n - (l : ℕ) ≤ c)
    (hm : n - (l : ℕ) = c → n ≤ m) :
    (Sl2Weyl.FDiv q n a * Sl2Weyl.EDiv q n m * Sl2Weyl.FDiv q n c) k' l =
      if n = m ∧ n - (l : ℕ) = c ∧ (k' : ℕ) = a then qBinomial q n c else 0 := by
  have hl := l.isLt
  have hk := k'.isLt
  rw [apply_eq_mulVec_single (Sl2Weyl.FDiv q n a * Sl2Weyl.EDiv q n m * Sl2Weyl.FDiv q n c) k' l,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  by_cases h1 : n - (l : ℕ) = c
  · rw [FDiv_mulVec_single_of_eq q n l (by omega), Matrix.mulVec_smul]
    by_cases h2 : n = m
    · subst h2
      rw [EDiv_mulVec_single_last, Matrix.mulVec_smul]
      by_cases h3 : a < n + 1
      · have h4 := FDiv_mulVec_single_zero q n ⟨a, h3⟩
        rw [Fin.val_mk] at h4
        rw [h4, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases h5 : (k' : ℕ) = a
        · rw [if_pos (Fin.ext h5), if_pos ⟨rfl, h1, h5⟩, mul_one]
        · rw [if_neg (fun e => h5 (by rw [e])), if_neg (fun e => h5 e.2.2), mul_zero]
      · rw [FDiv_mulVec_single_zero_of_lt q n (by omega), smul_zero, Pi.zero_apply,
          if_neg (fun e => by omega)]
    · rw [Sl2Weyl.EDiv_eq_zero_of_lt q n (lt_of_le_of_ne (hm h1) h2), Matrix.zero_mulVec,
        smul_zero, Matrix.mulVec_zero, Pi.zero_apply, if_neg (fun e => h2 e.1)]
  · rw [FDiv_mulVec_single_of_lt q n l (by omega), Matrix.mulVec_zero, Matrix.mulVec_zero,
      Pi.zero_apply, if_neg (fun e => h1 e.2.1)]

end QuantumSlTwo

end QuantumGroup
