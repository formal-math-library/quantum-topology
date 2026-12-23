/-
The partial quantum trace over the fundamental module of a morphism of weight modules with
divided powers commutes with the divided powers.
-/
import Canon.QuantumSl2.Lusztig
import Canon.Lemmas.QuantumSl2.DividedPower

/-!
# The partial trace over the fundamental module commutes with the divided powers

Let `X`, `Y` be weight modules of quantum `sl₂` with divided powers and `V` the fundamental
module.  The partial quantum trace over `V` of a morphism `h : X ⊗ V ⟶ Y ⊗ V`, the partial trace
of `(1 ⊗ K) h`, is a morphism `X ⟶ Y` of weight modules.  It commutes with the divided powers:
on `X ⊗ V` the coproduct of `E^(r)` is `E^(r) ⊗ K ^ r + q ^ (r - 1) E^(r - 1) ⊗ E K ^ (r - 1)`,
and the partial traces of `(1 ⊗ C) h` for the matrices `C = K ^ (1 - r)` and
`C = K ^ (1 - r) E` give the two relations that are needed; likewise for `F^(r)`.

## Main results

* `QuantumSl2.LusztigModule.tensorDivE_std_right_succ`,
  `QuantumSl2.LusztigModule.tensorDivF_std_right_succ`: the two terms of the coproduct of the
  divided powers on `X ⊗ V`.
* `QuantumSl2.LusztigModule.partialTrace_std_mem`: the partial quantum trace over `V` of a
  morphism `X ⊗ V ⟶ Y ⊗ V` of weight modules with divided powers commutes with the divided
  powers.
* `QuantumSl2.LusztigModule.partialTraceStd`: this partial trace as a morphism `X ⟶ Y`.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB

open scoped Kronecker

universe u

variable {k : Type u} [Field k]

namespace LusztigModule

variable {q : kˣ}

/-- The divided powers of `E` on the fundamental module. -/
theorem std_divE (r : ℕ) :
    (std q).divE r = if r = 0 then 1 else if r = 1 then (stdModule q).E else 0 :=
  rfl

/-- The divided powers of `F` on the fundamental module. -/
theorem std_divF (r : ℕ) :
    (std q).divF r = if r = 0 then 1 else if r = 1 then (stdModule q).F else 0 :=
  rfl

/-- The coproduct of `E^(0)` has one term. -/
theorem tensorDivE_zero (X Y : LusztigModule q) :
    tensorDivE X Y 0 = X.divE 0 ⊗ₖ Y.divE 0 := by
  simp [tensorDivE]

/-- The coproduct of `F^(0)` has one term. -/
theorem tensorDivF_zero (X Y : LusztigModule q) :
    tensorDivF X Y 0 = X.divF 0 ⊗ₖ Y.divF 0 := by
  simp [tensorDivF]

/-- When the divided powers `E^(b)`, `b ≥ 2`, vanish on `Y`, the coproduct of `E^(r + 1)` on
`X ⊗ Y` has two terms. -/
theorem tensorDivE_succ_of_eq_zero (X Y : LusztigModule q) (hY : ∀ b, 2 ≤ b → Y.divE b = 0)
    (r : ℕ) :
    tensorDivE X Y (r + 1) = X.divE (r + 1) ⊗ₖ (Y.divE 0 * Y.obj.K ^ (r + 1)) +
      (q : k) ^ r • (X.divE r ⊗ₖ (Y.divE 1 * Y.obj.K ^ r)) := by
  rw [tensorDivE, Finset.Nat.sum_antidiagonal_succ', Finset.sum_eq_single (r, 0)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have hb : b ≠ 0 := by
      rintro rfl
      rw [Finset.mem_antidiagonal] at hab
      exact hne (by simp at hab; simp [hab])
    simp [hY (b + 1) (by omega)]
  · intro h
    exact absurd (by simp) h

/-- When the divided powers `F^(b)`, `b ≥ 2`, vanish on `Y`, the coproduct of `F^(r + 1)` on
`X ⊗ Y` has two terms. -/
theorem tensorDivF_succ_of_eq_zero (X Y : LusztigModule q) (hY : ∀ b, 2 ≤ b → Y.divF b = 0)
    (r : ℕ) :
    tensorDivF X Y (r + 1) = X.divF (r + 1) ⊗ₖ Y.divF 0 +
      (q : k) ^ r • ((X.divF r * X.obj.Kinv) ⊗ₖ Y.divF 1) := by
  rw [tensorDivF, Finset.Nat.sum_antidiagonal_succ', Finset.sum_eq_single (r, 0)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have hb : b ≠ 0 := by
      rintro rfl
      rw [Finset.mem_antidiagonal] at hab
      exact hne (by simp at hab; simp [hab])
    simp [hY (b + 1) (by omega)]
  · intro h
    exact absurd (by simp) h

/-- On `X ⊗ V` the divided power `E^(0)` is `E^(0) ⊗ 1`. -/
theorem tensorDivE_std_right_zero (X : LusztigModule q) :
    tensorDivE X (std q) 0 = X.divE 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k) :=
  tensorDivE_zero X (std q)

/-- On `X ⊗ V` the divided power `E^(r + 1)` is
`E^(r + 1) ⊗ K ^ (r + 1) + q ^ r E^(r) ⊗ E K ^ r`. -/
theorem tensorDivE_std_right_succ (X : LusztigModule q) (r : ℕ) :
    tensorDivE X (std q) (r + 1) = X.divE (r + 1) ⊗ₖ (stdK q ^ (r + 1)) +
      (q : k) ^ r • (X.divE r ⊗ₖ (stdE q * stdK q ^ r)) := by
  rw [tensorDivE_succ_of_eq_zero X (std q) fun b hb => by
    rw [std_divE, if_neg (by omega), if_neg (by omega)]
    rfl]
  change X.divE (r + 1) ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) k) * stdK q ^ (r + 1)) + _ = _
  rw [Matrix.one_mul]
  rfl

/-- On `X ⊗ V` the divided power `F^(0)` is `F^(0) ⊗ 1`. -/
theorem tensorDivF_std_right_zero (X : LusztigModule q) :
    tensorDivF X (std q) 0 = X.divF 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k) :=
  tensorDivF_zero X (std q)

/-- On `X ⊗ V` the divided power `F^(r + 1)` is `F^(r + 1) ⊗ 1 + q ^ r F^(r) K⁻¹ ⊗ F`. -/
theorem tensorDivF_std_right_succ (X : LusztigModule q) (r : ℕ) :
    tensorDivF X (std q) (r + 1) = X.divF (r + 1) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k) +
      (q : k) ^ r • ((X.divF r * X.obj.Kinv) ⊗ₖ stdF q) :=
  tensorDivF_succ_of_eq_zero X (std q) (fun b hb => by
    rw [std_divF, if_neg (by omega), if_neg (by omega)]
    rfl) r

section PartialTrace

variable {l m p : Type*}

/-- The partial trace of `(1 ⊗ C) H (a ⊗ B)` is that of `(1 ⊗ B C) H` followed by `a`. -/
theorem partialTrace_sandwich_right [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
    [Fintype p] (C B : Matrix p p k) (H : Matrix (m × p) (l × p) k)
    (a : Matrix l l k) :
    partialTrace (((1 : Matrix m m k) ⊗ₖ C) * (H * (a ⊗ₖ B))) =
      partialTrace (((1 : Matrix m m k) ⊗ₖ (B * C)) * H) * a := by
  rw [← Matrix.mul_assoc, partialTrace_mul_kronecker, ← partialTrace_one_kronecker_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The partial trace of `(1 ⊗ C) (a ⊗ B) H` is `a` followed by that of `(1 ⊗ C B) H`. -/
theorem partialTrace_sandwich_left [Fintype m] [DecidableEq m] [Fintype p] (C B : Matrix p p k) (H : Matrix (m × p) (l × p) k)
    (a : Matrix m m k) :
    partialTrace (((1 : Matrix m m k) ⊗ₖ C) * ((a ⊗ₖ B) * H)) =
      a * partialTrace (((1 : Matrix m m k) ⊗ₖ (C * B)) * H) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, partialTrace_kronecker_mul]

end PartialTrace

/-- On the fundamental module `E D E = 0` for every diagonal matrix `D`. -/
theorem stdE_mul_diagonal_mul_stdE (d : Fin 2 → k) :
    stdE q * Matrix.diagonal d * stdE q = 0 := by
  rw [stdE_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]

/-- On the fundamental module `F D F = 0` for every diagonal matrix `D`. -/
theorem stdF_mul_diagonal_mul_stdF (d : Fin 2 → k) :
    stdF q * Matrix.diagonal d * stdF q = 0 := by
  rw [stdF_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]

/-- Powers of `K` and `K⁻¹` cancel. -/
theorem K_pow_mul_Kinv_pow (X : WeightModuleB q) (n : ℕ) : X.K ^ n * X.Kinv ^ n = 1 := by
  have hc : Commute X.K X.Kinv := (K_mul_Kinv X).trans (Kinv_mul_K X).symm
  rw [← hc.mul_pow, K_mul_Kinv, one_pow]

/-- Powers of `K⁻¹` and `K` cancel. -/
theorem Kinv_pow_mul_K_pow (X : WeightModuleB q) (n : ℕ) : X.Kinv ^ n * X.K ^ n = 1 := by
  have hc : Commute X.Kinv X.K := (Kinv_mul_K X).trans (K_mul_Kinv X).symm
  rw [← hc.mul_pow, Kinv_mul_K, one_pow]

/-- On the fundamental module `K K⁻¹ = 1`. -/
theorem stdK_mul_stdKinv : stdK q * stdKinv q = 1 :=
  K_mul_Kinv (stdModule q)

/-- On the fundamental module `K⁻¹ K = 1`. -/
theorem stdKinv_mul_stdK : stdKinv q * stdK q = 1 :=
  Kinv_mul_K (stdModule q)

/-- On the fundamental module powers of `K` and `K⁻¹` cancel. -/
theorem stdK_pow_mul_stdKinv_pow (n : ℕ) : stdK q ^ n * stdKinv q ^ n = 1 :=
  K_pow_mul_Kinv_pow (stdModule q) n

/-- On the fundamental module powers of `K⁻¹` and `K` cancel. -/
theorem stdKinv_pow_mul_stdK_pow (n : ℕ) : stdKinv q ^ n * stdK q ^ n = 1 :=
  Kinv_pow_mul_K_pow (stdModule q) n

/-- On the fundamental module `K` is a diagonal matrix. -/
theorem exists_stdK_eq_diagonal : ∃ d : Fin 2 → k, stdK q = Matrix.diagonal d :=
  ⟨fun i : Fin 2 => ((q ^ ((![1, -1] : Fin 2 → ℤ) i) : kˣ) : k), rfl⟩

/-- A product of powers of `K` and `K⁻¹` on the fundamental module is a diagonal matrix. -/
theorem exists_stdK_pow_mul_stdKinv_pow (a b : ℕ) :
    ∃ d : Fin 2 → k, stdK q ^ a * stdKinv q ^ b = Matrix.diagonal d := by
  have h1 : stdK q =
      Matrix.diagonal fun i : Fin 2 => ((q ^ ((![1, -1] : Fin 2 → ℤ) i) : kˣ) : k) := rfl
  have h2 : stdKinv q =
      Matrix.diagonal fun i : Fin 2 => ((q ^ (-(![1, -1] : Fin 2 → ℤ) i) : kˣ) : k) := rfl
  rw [h1, h2, Matrix.diagonal_pow, Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal]
  exact ⟨_, rfl⟩

/-- The partial trace of the zero matrix vanishes. -/
theorem partialTrace_zero {l m p : Type*} [Fintype p] :
    partialTrace (0 : Matrix (m × p) (l × p) k) = 0 := by
  ext i j
  simp [partialTrace]

section Core

variable {l m : Type*} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]

/-- Let `H` intertwine the families `e r ⊗ K ^ r + q ^ (r - 1) e (r - 1) ⊗ E K ^ (r - 1)` and
`e' r ⊗ K ^ r + q ^ (r - 1) e' (r - 1) ⊗ E K ^ (r - 1)` of matrices on the tensor products with
the fundamental module.  Then the partial trace of `(1 ⊗ K) H` intertwines `e r` and `e' r`. -/
theorem partialTrace_mul_divE_of_intertwine (e : ℕ → Matrix l l k) (e' : ℕ → Matrix m m k)
    (H : Matrix (m × Fin 2) (l × Fin 2) k)
    (h0 : H * (e 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k)) =
      (e' 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k)) * H)
    (hS : ∀ r, H * (e (r + 1) ⊗ₖ (stdK q ^ (r + 1)) +
        (q : k) ^ r • (e r ⊗ₖ (stdE q * stdK q ^ r))) =
      (e' (r + 1) ⊗ₖ (stdK q ^ (r + 1)) + (q : k) ^ r • (e' r ⊗ₖ (stdE q * stdK q ^ r))) * H)
    (r : ℕ) :
    partialTrace (((1 : Matrix m m k) ⊗ₖ stdK q) * H) * e r =
      e' r * partialTrace (((1 : Matrix m m k) ⊗ₖ stdK q) * H) := by
  have hT : ∀ n, partialTrace (((1 : Matrix m m k) ⊗ₖ stdE q) * H) * e n =
      e' n * partialTrace (((1 : Matrix m m k) ⊗ₖ
        (stdKinv q ^ n * (stdE q * stdK q ^ n))) * H) := by
    intro n
    cases n with
    | zero =>
      have h1 := congrArg (fun M => partialTrace (((1 : Matrix m m k) ⊗ₖ stdE q) * M)) h0
      simp only at h1
      rw [partialTrace_sandwich_right, partialTrace_sandwich_left, Matrix.one_mul,
        Matrix.mul_one] at h1
      rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
      exact h1
    | succ n =>
      have h1 := congrArg (fun M => partialTrace
        (((1 : Matrix m m k) ⊗ₖ (stdKinv q ^ (n + 1) * stdE q)) * M)) (hS n)
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, partialTrace_add, partialTrace_smul] at h1
      rw [partialTrace_sandwich_right, partialTrace_sandwich_right, partialTrace_sandwich_left,
        partialTrace_sandwich_left] at h1
      have e1 : stdK q ^ (n + 1) * (stdKinv q ^ (n + 1) * stdE q) = stdE q := by
        rw [← Matrix.mul_assoc, stdK_pow_mul_stdKinv_pow, Matrix.one_mul]
      have e2 : stdE q * stdK q ^ n * (stdKinv q ^ (n + 1) * stdE q) = 0 := by
        obtain ⟨d, hd⟩ := exists_stdK_pow_mul_stdKinv_pow (q := q) n (n + 1)
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (stdK q ^ n), hd, ← Matrix.mul_assoc,
          stdE_mul_diagonal_mul_stdE]
      have e3 : stdKinv q ^ (n + 1) * stdE q * (stdE q * stdK q ^ n) = 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (stdE q), stdE_mul_stdE, Matrix.zero_mul,
          Matrix.mul_zero]
      have e4 : stdKinv q ^ (n + 1) * stdE q * stdK q ^ (n + 1) =
          stdKinv q ^ (n + 1) * (stdE q * stdK q ^ (n + 1)) := Matrix.mul_assoc _ _ _
      rw [e1, e2, e3, e4, Matrix.kronecker_zero, Matrix.zero_mul, partialTrace_zero,
        Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero, add_zero] at h1
      exact h1
  cases r with
  | zero =>
    have h1 := congrArg (fun M => partialTrace (((1 : Matrix m m k) ⊗ₖ stdK q) * M)) h0
    simp only at h1
    rw [partialTrace_sandwich_right, partialTrace_sandwich_left, Matrix.one_mul,
      Matrix.mul_one] at h1
    exact h1
  | succ n =>
    have h2 := congrArg (fun M => partialTrace
      (((1 : Matrix m m k) ⊗ₖ (stdKinv q ^ n)) * M)) (hS n)
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, partialTrace_add, partialTrace_smul] at h2
    rw [partialTrace_sandwich_right, partialTrace_sandwich_right, partialTrace_sandwich_left,
      partialTrace_sandwich_left] at h2
    have e1 : stdK q ^ (n + 1) * stdKinv q ^ n = stdK q := by
      rw [pow_succ', Matrix.mul_assoc, stdK_pow_mul_stdKinv_pow, Matrix.mul_one]
    have e2 : stdE q * stdK q ^ n * stdKinv q ^ n = stdE q := by
      rw [Matrix.mul_assoc, stdK_pow_mul_stdKinv_pow, Matrix.mul_one]
    have e3 : stdKinv q ^ n * stdK q ^ (n + 1) = stdK q := by
      rw [pow_succ, ← Matrix.mul_assoc, stdKinv_pow_mul_stdK_pow, Matrix.one_mul]
    rw [e1, e2, e3, hT n] at h2
    exact add_right_cancel h2

/-- Let `H` intertwine `Ki ⊗ K⁻¹` and `Ki' ⊗ K⁻¹` and the families
`f r ⊗ 1 + q ^ (r - 1) f (r - 1) Ki ⊗ F` and `f' r ⊗ 1 + q ^ (r - 1) f' (r - 1) Ki' ⊗ F` of
matrices on the tensor products with the fundamental module.  Then the partial trace of
`(1 ⊗ K) H` intertwines `f r` and `f' r`. -/
theorem partialTrace_mul_divF_of_intertwine (f : ℕ → Matrix l l k) (f' : ℕ → Matrix m m k)
    (Ki : Matrix l l k) (Ki' : Matrix m m k) (H : Matrix (m × Fin 2) (l × Fin 2) k)
    (hKi : H * (Ki ⊗ₖ stdKinv q) = (Ki' ⊗ₖ stdKinv q) * H)
    (h0 : H * (f 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k)) =
      (f' 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k)) * H)
    (hS : ∀ r, H * (f (r + 1) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k) +
        (q : k) ^ r • ((f r * Ki) ⊗ₖ stdF q)) =
      (f' (r + 1) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k) +
        (q : k) ^ r • ((f' r * Ki') ⊗ₖ stdF q)) * H)
    (r : ℕ) :
    partialTrace (((1 : Matrix m m k) ⊗ₖ stdK q) * H) * f r =
      f' r * partialTrace (((1 : Matrix m m k) ⊗ₖ stdK q) * H) := by
  obtain ⟨d, hd⟩ := exists_stdK_eq_diagonal (q := q)
  have hFKF : stdF q * stdK q * stdF q = 0 := by
    rw [hd, stdF_mul_diagonal_mul_stdF]
  have hT : ∀ n, partialTrace (((1 : Matrix m m k) ⊗ₖ (stdF q * stdK q)) * H) * f n =
      f' n * partialTrace (((1 : Matrix m m k) ⊗ₖ (stdF q * stdK q)) * H) := by
    intro n
    cases n with
    | zero =>
      have h1 := congrArg (fun M => partialTrace
        (((1 : Matrix m m k) ⊗ₖ (stdF q * stdK q)) * M)) h0
      simp only at h1
      rw [partialTrace_sandwich_right, partialTrace_sandwich_left, Matrix.one_mul,
        Matrix.mul_one] at h1
      exact h1
    | succ n =>
      have h1 := congrArg (fun M => partialTrace
        (((1 : Matrix m m k) ⊗ₖ (stdF q * stdK q)) * M)) (hS n)
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, partialTrace_add, partialTrace_smul] at h1
      rw [partialTrace_sandwich_right, partialTrace_sandwich_right, partialTrace_sandwich_left,
        partialTrace_sandwich_left] at h1
      have e2 : stdF q * (stdF q * stdK q) = 0 := by
        rw [← Matrix.mul_assoc, stdF_mul_stdF, Matrix.zero_mul]
      rw [e2, hFKF, Matrix.one_mul, Matrix.mul_one, Matrix.kronecker_zero, Matrix.zero_mul,
        partialTrace_zero, Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero, add_zero] at h1
      exact h1
  have hSK : partialTrace (((1 : Matrix m m k) ⊗ₖ (stdF q * stdK q)) * H) * Ki =
      Ki' * partialTrace (((1 : Matrix m m k) ⊗ₖ (stdK q * stdF q)) * H) := by
    have h1 := congrArg (fun M => partialTrace
      (((1 : Matrix m m k) ⊗ₖ (stdK q * (stdF q * stdK q))) * M)) hKi
    simp only at h1
    rw [partialTrace_sandwich_right, partialTrace_sandwich_left] at h1
    have e1 : stdKinv q * (stdK q * (stdF q * stdK q)) = stdF q * stdK q := by
      rw [← Matrix.mul_assoc, stdKinv_mul_stdK, Matrix.one_mul]
    have e2 : stdK q * (stdF q * stdK q) * stdKinv q = stdK q * stdF q := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, stdK_mul_stdKinv, Matrix.mul_one]
    rw [e1, e2] at h1
    exact h1
  cases r with
  | zero =>
    have h1 := congrArg (fun M => partialTrace (((1 : Matrix m m k) ⊗ₖ stdK q) * M)) h0
    simp only at h1
    rw [partialTrace_sandwich_right, partialTrace_sandwich_left, Matrix.one_mul,
      Matrix.mul_one] at h1
    exact h1
  | succ n =>
    have h2 := congrArg (fun M => partialTrace
      (((1 : Matrix m m k) ⊗ₖ stdK q) * M)) (hS n)
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, partialTrace_add, partialTrace_smul] at h2
    rw [partialTrace_sandwich_right, partialTrace_sandwich_right, partialTrace_sandwich_left,
      partialTrace_sandwich_left] at h2
    have e : partialTrace (((1 : Matrix m m k) ⊗ₖ (stdF q * stdK q)) * H) * (f n * Ki) =
        f' n * Ki' * partialTrace (((1 : Matrix m m k) ⊗ₖ (stdK q * stdF q)) * H) := by
      rw [← Matrix.mul_assoc, hT n, Matrix.mul_assoc, hSK, ← Matrix.mul_assoc]
    rw [Matrix.one_mul, Matrix.mul_one, e] at h2
    exact add_right_cancel h2

end Core

section Main

variable {X Y : LusztigModule q}

/-- The matrix of a morphism `X ⊗ V ⟶ Y ⊗ V`, with the index sets of the basis of the fundamental
module `V` written as `Fin 2`. -/
abbrev stdMatrix (h : X ⊗ std q ⟶ Y ⊗ std q) : Matrix (Y.obj.ι × Fin 2) (X.obj.ι × Fin 2) k :=
  h.1.1

/-- A morphism `X ⊗ V ⟶ Y ⊗ V` intertwines `E^(0) ⊗ 1`. -/
theorem stdMatrix_mul_divE_zero (h : X ⊗ std q ⟶ Y ⊗ std q) :
    stdMatrix h * (X.divE 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k)) =
      (Y.divE 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k)) * stdMatrix h := by
  have h0 : h.1.1 * tensorDivE X (std q) 0 = tensorDivE Y (std q) 0 * h.1.1 := hom_mul_divE h 0
  rw [tensorDivE_std_right_zero, tensorDivE_std_right_zero] at h0
  exact h0

/-- A morphism `X ⊗ V ⟶ Y ⊗ V` intertwines the two terms of the coproduct of `E^(r + 1)`. -/
theorem stdMatrix_mul_divE_succ (h : X ⊗ std q ⟶ Y ⊗ std q) (r : ℕ) :
    stdMatrix h * (X.divE (r + 1) ⊗ₖ (stdK q ^ (r + 1)) +
        (q : k) ^ r • (X.divE r ⊗ₖ (stdE q * stdK q ^ r))) =
      (Y.divE (r + 1) ⊗ₖ (stdK q ^ (r + 1)) +
        (q : k) ^ r • (Y.divE r ⊗ₖ (stdE q * stdK q ^ r))) * stdMatrix h := by
  have h0 : h.1.1 * tensorDivE X (std q) (r + 1) = tensorDivE Y (std q) (r + 1) * h.1.1 :=
    hom_mul_divE h (r + 1)
  rw [tensorDivE_std_right_succ, tensorDivE_std_right_succ] at h0
  exact h0

/-- A morphism `X ⊗ V ⟶ Y ⊗ V` intertwines `F^(0) ⊗ 1`. -/
theorem stdMatrix_mul_divF_zero (h : X ⊗ std q ⟶ Y ⊗ std q) :
    stdMatrix h * (X.divF 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k)) =
      (Y.divF 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k)) * stdMatrix h := by
  have h0 : h.1.1 * tensorDivF X (std q) 0 = tensorDivF Y (std q) 0 * h.1.1 := hom_mul_divF h 0
  rw [tensorDivF_std_right_zero, tensorDivF_std_right_zero] at h0
  exact h0

/-- A morphism `X ⊗ V ⟶ Y ⊗ V` intertwines the two terms of the coproduct of `F^(r + 1)`. -/
theorem stdMatrix_mul_divF_succ (h : X ⊗ std q ⟶ Y ⊗ std q) (r : ℕ) :
    stdMatrix h * (X.divF (r + 1) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k) +
        (q : k) ^ r • ((X.divF r * X.obj.Kinv) ⊗ₖ stdF q)) =
      (Y.divF (r + 1) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k) +
        (q : k) ^ r • ((Y.divF r * Y.obj.Kinv) ⊗ₖ stdF q)) * stdMatrix h := by
  have h0 : h.1.1 * tensorDivF X (std q) (r + 1) = tensorDivF Y (std q) (r + 1) * h.1.1 :=
    hom_mul_divF h (r + 1)
  rw [tensorDivF_std_right_succ, tensorDivF_std_right_succ] at h0
  exact h0

/-- A morphism `X ⊗ V ⟶ Y ⊗ V` intertwines `K⁻¹ ⊗ K⁻¹`. -/
theorem stdMatrix_mul_Kinv (h : X ⊗ std q ⟶ Y ⊗ std q) :
    stdMatrix h * (X.obj.Kinv ⊗ₖ stdKinv q) = (Y.obj.Kinv ⊗ₖ stdKinv q) * stdMatrix h := by
  have h1 := WeightModuleB.hom_mul_Kinv h.1
  rw [show (X ⊗ std q).obj.Kinv = X.obj.Kinv ⊗ₖ stdKinv q from
      tensorObj_Kinv X.obj (stdModule q),
    show (Y ⊗ std q).obj.Kinv = Y.obj.Kinv ⊗ₖ stdKinv q from
      tensorObj_Kinv Y.obj (stdModule q)] at h1
  exact h1

/-- The partial quantum trace over the fundamental module `V` of a morphism `X ⊗ V ⟶ Y ⊗ V` of
weight modules with divided powers commutes with the divided powers of `E`. -/
theorem partialTrace_std_mul_divE (h : X ⊗ std q ⟶ Y ⊗ std q) (r : ℕ) :
    partialTrace (((1 : Matrix Y.obj.ι Y.obj.ι k) ⊗ₖ stdK q) * stdMatrix h) * X.divE r =
      Y.divE r * partialTrace (((1 : Matrix Y.obj.ι Y.obj.ι k) ⊗ₖ stdK q) * stdMatrix h) :=
  partialTrace_mul_divE_of_intertwine X.divE Y.divE (stdMatrix h) (stdMatrix_mul_divE_zero h)
    (stdMatrix_mul_divE_succ h) r

/-- The partial quantum trace over the fundamental module `V` of a morphism `X ⊗ V ⟶ Y ⊗ V` of
weight modules with divided powers commutes with the divided powers of `F`. -/
theorem partialTrace_std_mul_divF (h : X ⊗ std q ⟶ Y ⊗ std q) (r : ℕ) :
    partialTrace (((1 : Matrix Y.obj.ι Y.obj.ι k) ⊗ₖ stdK q) * stdMatrix h) * X.divF r =
      Y.divF r * partialTrace (((1 : Matrix Y.obj.ι Y.obj.ι k) ⊗ₖ stdK q) * stdMatrix h) :=
  partialTrace_mul_divF_of_intertwine X.divF Y.divF X.obj.Kinv Y.obj.Kinv (stdMatrix h)
    (stdMatrix_mul_Kinv h) (stdMatrix_mul_divF_zero h) (stdMatrix_mul_divF_succ h) r

/-- The partial quantum trace over the fundamental module `V` of a morphism `X ⊗ V ⟶ Y ⊗ V` of
weight modules with divided powers is a morphism `X ⟶ Y` of weight modules with divided
powers. -/
theorem partialTrace_std_mem (h : X ⊗ std q ⟶ Y ⊗ std q) :
    (⟨partialTrace (((1 : Matrix Y.obj.ι Y.obj.ι k) ⊗ₖ stdK q) * stdMatrix h),
      WeightModuleB.partialTrace_mem (X := X.obj) (Y := Y.obj) (Z := stdModule q) h.1⟩ :
        X.obj ⟶ Y.obj) ∈ homSubmodule X Y :=
  fun r => ⟨partialTrace_std_mul_divE h r, partialTrace_std_mul_divF h r⟩

/-- The partial quantum trace over the fundamental module `V` of a morphism `X ⊗ V ⟶ Y ⊗ V` of
weight modules with divided powers, as a morphism `X ⟶ Y`. -/
def partialTraceStd (h : X ⊗ std q ⟶ Y ⊗ std q) : X ⟶ Y :=
  ⟨_, partialTrace_std_mem h⟩

end Main

end LusztigModule

end QuantumSl2
