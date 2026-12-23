/-
Duals of the tilting modules of quantum `sl₂`: the antipode of Lusztig's form on the divided
powers, and the rigidity of the category of tilting modules.
-/
import Canon.Lemmas.QuantumSl2.Dual
import Canon.Lemmas.QuantumSl2.DividedPower
import Canon.Lemmas.QuantumSl2.TiltingStdSquare
import Canon.Lemmas.QuantumSl2.TiltingSum
import Canon.Lemmas.QuantumSl2.TiltingTrace

/-!
# Duals of tilting modules

The antipode of Lusztig's form of quantum `sl₂` is

`S E^(r) = (-1)^r q ^ (-r (r - 1)) E^(r) K ^ (-r)`,
`S F^(r) = (-1)^r q ^ (r (r - 1)) K ^ r F^(r)`,

and the dual of a weight module with divided powers is the dual weight module on which the
divided powers act by the transposes of these matrices.  On a tilting module the antipode
satisfies its defining identities `∑ h₁ S(h₂) = ε(h) = ∑ S(h₁) h₂` for every divided power
`h` (`QuantumSl2.IsTilting.isAntipodal`): they hold on the unit, pass from `X` to `V ⊗ X` for
the fundamental module `V`, and pass to retracts of finite sums.  These identities say that the
canonical pairings of a module with its dual commute with the divided powers, so every tilting
module has a dual, which is again tilting, and the tilting modules form a rigid category
(`QuantumSl2.TiltingCat.rightRigidCategory`), for every parameter `q`.

* `QuantumSl2.LusztigModule.dual`: the dual of a weight module with divided powers.
* `QuantumSl2.LusztigModule.tensorDivE_std`, `QuantumSl2.LusztigModule.tensorDivF_std`: the
  coproduct of the divided powers on `V ⊗ X` has two terms.
* `QuantumSl2.IsTilting.dual`: the dual of a tilting module is tilting.
* `QuantumSl2.TiltingCat.rightRigidCategory`: the tilting modules are right rigid.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB

open scoped Kronecker

universe u

variable {k : Type u} [Field k] {q : kˣ}

namespace LusztigModule

/-! ### The coproduct of the divided powers on `V ⊗ X` -/

/-- In the coproduct of a divided power on `V ⊗ X` only the terms `(0, r + 1)` and `(1, r)` can
be nonzero: the divided powers of order at least two vanish on `V`. -/
private theorem std_div_eq_zero {a : ℕ} {b r : ℕ} (hab : (a, b) ∈ Finset.antidiagonal (r + 1))
    (h0 : (a, b) ≠ (0, r + 1)) (h1 : (a, b) ≠ (1, r)) :
    (std q).divE a = 0 ∧ (std q).divF a = 0 := by
  simp only [Finset.mem_antidiagonal] at hab
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (by rw [zero_add] at hab; rw [hab])
  have ha1 : a ≠ 1 := by
    rintro rfl
    exact h1 (by rw [show b = r by omega])
  constructor
  · change (if a = 0 then 1 else if a = 1 then stdE q else 0) = 0
    rw [if_neg ha0, if_neg ha1]
  · change (if a = 0 then 1 else if a = 1 then stdF q else 0) = 0
    rw [if_neg ha0, if_neg ha1]

/-- On `V ⊗ X` the coproduct of the divided powers of `E` has two terms. -/
theorem tensorDivE_std (X : LusztigModule q) (r : ℕ) :
    tensorDivE (std q) X r = stepE X.obj X.divE r := by
  cases r with
  | zero =>
    rw [tensorDivE, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [Nat.zero_mul, pow_zero, one_smul, Matrix.mul_one]
    rfl
  | succ r =>
    rw [tensorDivE, Finset.sum_eq_add (0, r + 1) (1, r)]
    · simp only [Nat.zero_mul, Nat.one_mul, pow_zero, pow_one, one_smul, Matrix.mul_one]
      rfl
    · simp
    · rintro ⟨a, b⟩ hab ⟨h0, h1⟩
      change (q : k) ^ (a * b) • ((std q).divE a ⊗ₖ (X.divE b * X.obj.K ^ a)) = 0
      rw [(std_div_eq_zero hab h0 h1).1, Matrix.zero_kronecker, smul_zero]
    · intro h
      exact absurd (by simp [Finset.mem_antidiagonal]) h
    · intro h
      exact absurd (by simp [Finset.mem_antidiagonal, add_comm]) h

/-- On `V ⊗ X` the coproduct of the divided powers of `F` has two terms. -/
theorem tensorDivF_std (X : LusztigModule q) (r : ℕ) :
    tensorDivF (std q) X r = stepF X.obj X.divF r := by
  have h0 : (std q).divF 0 = 1 := rfl
  cases r with
  | zero =>
    rw [tensorDivF, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [Nat.zero_mul, pow_zero, one_smul, Matrix.mul_one]
    rfl
  | succ r =>
    rw [tensorDivF, Finset.sum_eq_add (0, r + 1) (1, r)]
    · simp only [Nat.zero_mul, Nat.one_mul, pow_zero, one_smul]
      rw [h0, Matrix.one_mul]
      rfl
    · simp
    · rintro ⟨a, b⟩ hab ⟨h0, h1⟩
      change (q : k) ^ (a * b) • (((std q).divF a * (std q).obj.Kinv ^ b) ⊗ₖ X.divF b) = 0
      rw [(std_div_eq_zero hab h0 h1).2, Matrix.zero_mul, Matrix.zero_kronecker, smul_zero]
    · intro h
      exact absurd (by simp [Finset.mem_antidiagonal]) h
    · intro h
      exact absurd (by simp [Finset.mem_antidiagonal, add_comm]) h

/-! ### The antipode and the dual -/

/-- The coefficient `(-1)^r q ^ (-r (r - 1))` of the antipode of `E^(r)`. -/
def antipodeCoeffE (q : kˣ) (r : ℕ) : k :=
  (-1) ^ r * ((q⁻¹ : kˣ) : k) ^ (r * (r - 1))

/-- The coefficient `(-1)^r q ^ (r (r - 1))` of the antipode of `F^(r)`. -/
def antipodeCoeffF (q : kˣ) (r : ℕ) : k :=
  (-1) ^ r * (q : k) ^ (r * (r - 1))

/-- The action of the antipode `S E^(r) = (-1)^r q ^ (-r (r - 1)) E^(r) K ^ (-r)`. -/
def antipodeE (X : LusztigModule q) (r : ℕ) : Matrix X.obj.ι X.obj.ι k :=
  antipodeCoeffE q r • (X.divE r * X.obj.Kinv ^ r)

/-- The action of the antipode `S F^(r) = (-1)^r q ^ (r (r - 1)) K ^ r F^(r)`. -/
def antipodeF (X : LusztigModule q) (r : ℕ) : Matrix X.obj.ι X.obj.ι k :=
  antipodeCoeffF q r • (X.obj.K ^ r * X.divF r)

/-- The dual of a weight module with divided powers: the dual weight module, on which the
divided powers act by the transposes of their antipodes. -/
abbrev dual (X : LusztigModule q) : LusztigModule q :=
  mk X.obj.dual (fun r => (antipodeE X r).transpose) (fun r => (antipodeF X r).transpose)

/-- The sum `∑ h₁ S(h₂)` over the coproduct of `h = E^(r)`. -/
def antipodeSumE (X : LusztigModule q) (r : ℕ) : Matrix X.obj.ι X.obj.ι k :=
  ∑ p ∈ Finset.antidiagonal r,
    (q : k) ^ (p.1 * p.2) • (X.divE p.1 * X.obj.Kinv ^ p.1 * antipodeE X p.2)

/-- The sum `∑ S(h₁) h₂` over the coproduct of `h = E^(r)`, up to the order of commuting
factors. -/
def antipodeSumE' (X : LusztigModule q) (r : ℕ) : Matrix X.obj.ι X.obj.ι k :=
  ∑ p ∈ Finset.antidiagonal r,
    (q : k) ^ (p.1 * p.2) • (antipodeE X p.1 * (X.divE p.2 * X.obj.K ^ p.1))

/-- The sum `∑ h₁ S(h₂)` over the coproduct of `h = F^(r)`. -/
def antipodeSumF (X : LusztigModule q) (r : ℕ) : Matrix X.obj.ι X.obj.ι k :=
  ∑ p ∈ Finset.antidiagonal r,
    (q : k) ^ (p.1 * p.2) • (X.divF p.1 * X.obj.Kinv ^ p.2 * antipodeF X p.2)

/-- The sum `∑ S(h₁) h₂` over the coproduct of `h = F^(r)`. -/
def antipodeSumF' (X : LusztigModule q) (r : ℕ) : Matrix X.obj.ι X.obj.ι k :=
  ∑ p ∈ Finset.antidiagonal r,
    (q : k) ^ (p.1 * p.2) • (X.obj.K ^ p.2 * antipodeF X p.1 * X.divF p.2)

/-- The divided powers satisfy the identities of the antipode, `∑ h₁ S(h₂) = ε(h)` and
`∑ S(h₁) h₂ = ε(h)`. -/
structure IsAntipodal (X : LusztigModule q) : Prop where
  /-- `∑ h₁ S(h₂) = ε(h)` for `h = E^(r)`. -/
  sumE : ∀ r, antipodeSumE X r = if r = 0 then 1 else 0
  /-- `∑ S(h₁) h₂ = ε(h)` for `h = E^(r)`. -/
  sumE' : ∀ r, antipodeSumE' X r = if r = 0 then 1 else 0
  /-- `∑ h₁ S(h₂) = ε(h)` for `h = F^(r)`. -/
  sumF : ∀ r, antipodeSumF X r = if r = 0 then 1 else 0
  /-- `∑ S(h₁) h₂ = ε(h)` for `h = F^(r)`. -/
  sumF' : ∀ r, antipodeSumF' X r = if r = 0 then 1 else 0

/-- The coefficient of the antipode at `r + 1` from the one at `r`, for `E`. -/
theorem antipodeCoeffE_succ (q : kˣ) (r : ℕ) :
    antipodeCoeffE q (r + 1) = -(((q⁻¹ : kˣ) : k) ^ (2 * r) * antipodeCoeffE q r) := by
  rcases r with _ | r
  · simp [antipodeCoeffE]
  · simp only [antipodeCoeffE, Nat.add_sub_cancel]
    ring

/-- The coefficient of the antipode at `r + 1` from the one at `r`, for `F`. -/
theorem antipodeCoeffF_succ (q : kˣ) (r : ℕ) :
    antipodeCoeffF q (r + 1) = -((q : k) ^ (2 * r) * antipodeCoeffF q r) := by
  rcases r with _ | r
  · simp [antipodeCoeffF]
  · simp only [antipodeCoeffF, Nat.add_sub_cancel]
    ring

/-- The powers of `q` and `q⁻¹` cancel. -/
theorem val_pow_mul_inv_val_pow (q : kˣ) (n : ℕ) :
    (q : k) ^ n * ((q⁻¹ : kˣ) : k) ^ n = 1 := by
  rw [← mul_pow, Units.mul_inv, one_pow]

/-! ### The fundamental module -/

/-- The powers of `K⁻¹` on the fundamental module. -/
theorem stdKinv_pow (n : ℕ) :
    stdKinv q ^ n = Matrix.diagonal ![((q⁻¹ : kˣ) : k) ^ n, (q : k) ^ n] := by
  have h : stdKinv q = Matrix.diagonal ![((q⁻¹ : kˣ) : k), (q : k)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [WeightModuleB.Kinv, stdModule]
  rw [h, Matrix.diagonal_pow]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The powers of `K` on the fundamental module. -/
theorem stdK_pow (n : ℕ) :
    stdK q ^ n = Matrix.diagonal ![(q : k) ^ n, ((q⁻¹ : kˣ) : k) ^ n] := by
  have h : stdK q = Matrix.diagonal ![(q : k), ((q⁻¹ : kˣ) : k)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [WeightModuleB.K, stdModule]
  rw [h, Matrix.diagonal_pow]
  congr 1
  funext i
  fin_cases i <;> simp

/-- `K ^ (-n) E = q ^ (-n) E` on the fundamental module. -/
theorem stdKinv_pow_mul_stdE (n : ℕ) :
    stdKinv q ^ n * stdE q = ((q⁻¹ : kˣ) : k) ^ n • stdE q := by
  rw [stdKinv_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stdE, stdModule, Matrix.mul_apply, Fin.sum_univ_two]

/-- `E K ^ (-n) = q ^ n E` on the fundamental module. -/
theorem stdE_mul_stdKinv_pow (n : ℕ) : stdE q * stdKinv q ^ n = (q : k) ^ n • stdE q := by
  rw [stdKinv_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stdE, stdModule, Matrix.mul_apply, Fin.sum_univ_two]

/-- `E K ^ n = q ^ (-n) E` on the fundamental module. -/
theorem stdE_mul_stdK_pow (n : ℕ) : stdE q * stdK q ^ n = ((q⁻¹ : kˣ) : k) ^ n • stdE q := by
  rw [stdK_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stdE, stdModule, Matrix.mul_apply, Fin.sum_univ_two]

/-- `K ^ (-n) F = q ^ n F` on the fundamental module. -/
theorem stdKinv_pow_mul_stdF (n : ℕ) : stdKinv q ^ n * stdF q = (q : k) ^ n • stdF q := by
  rw [stdKinv_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stdF, stdModule, Matrix.mul_apply, Fin.sum_univ_two]

/-- `F K ^ (-n) = q ^ (-n) F` on the fundamental module. -/
theorem stdF_mul_stdKinv_pow (n : ℕ) :
    stdF q * stdKinv q ^ n = ((q⁻¹ : kˣ) : k) ^ n • stdF q := by
  rw [stdKinv_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stdF, stdModule, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### The identities pass from `X` to `V ⊗ X` -/

section Step

variable (X : LusztigModule q)

/-- The part of `E^(r)` on `V ⊗ X` that moves the first factor: `q ^ (r - 1) E^(r - 1) K`. -/
def lowerE : ℕ → Matrix X.obj.ι X.obj.ι k
  | 0 => 0
  | r + 1 => (q : k) ^ r • (X.divE r * X.obj.K)

/-- The part of `F^(r)` on `V ⊗ X` that moves the first factor: `F^(r - 1)`. -/
def lowerF : ℕ → Matrix X.obj.ι X.obj.ι k
  | 0 => 0
  | r + 1 => X.divF r

/-- The divided powers of `E` on `V ⊗ X`, split by the action on the first factor. -/
theorem std_tensor_divE (r : ℕ) : (std q ⊗ X).divE r =
    (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ X.divE r + stdE q ⊗ₖ lowerE X r := by
  refine (tensorDivE_std X r).trans ?_
  cases r with
  | zero =>
    change (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ X.divE 0 =
      (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ X.divE 0 + stdE q ⊗ₖ (0 : Matrix X.obj.ι X.obj.ι k)
    rw [Matrix.kronecker_zero, add_zero]
  | succ r =>
    simp only [stepE, lowerE, Matrix.kronecker_smul]
    rfl

/-- The divided powers of `F` on `V ⊗ X`, split by the action on the first factor. -/
theorem std_tensor_divF (r : ℕ) : (std q ⊗ X).divF r =
    (stdKinv q ^ r) ⊗ₖ X.divF r + stdF q ⊗ₖ lowerF X r := by
  refine (tensorDivF_std X r).trans ?_
  cases r with
  | zero =>
    change (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ X.divF 0 =
      (stdKinv q ^ 0) ⊗ₖ X.divF 0 + stdF q ⊗ₖ (0 : Matrix X.obj.ι X.obj.ι k)
    rw [Matrix.kronecker_zero, add_zero, pow_zero]
  | succ r =>
    simp only [stepF, lowerF]
    rw [stdF_mul_stdKinv_pow, Matrix.smul_kronecker, smul_smul, val_pow_mul_inv_val_pow, one_smul]

/-- The powers of `K⁻¹` on `V ⊗ X`. -/
theorem std_tensor_Kinv_pow (n : ℕ) :
    (std q ⊗ X).obj.Kinv ^ n = (stdKinv q ^ n) ⊗ₖ (X.obj.Kinv ^ n) := by
  rw [← kronecker_pow]
  exact congrArg (· ^ n) (WeightModuleB.tensorObj_Kinv (stdModule q) X.obj)

/-- The powers of `K` on `V ⊗ X`. -/
theorem std_tensor_K_pow (n : ℕ) :
    (std q ⊗ X).obj.K ^ n = (stdK q ^ n) ⊗ₖ (X.obj.K ^ n) := by
  rw [← kronecker_pow]
  exact congrArg (· ^ n) (WeightModuleB.tensorObj_K (stdModule q) X.obj)

/-- The term of `antipodeSumE` on `V ⊗ X`, with the coefficient removed. -/
theorem kronecker_term_E {m : Type*} [Fintype m] [DecidableEq m] (A A' P B B' R : Matrix m m k)
    (a b : ℕ) :
    ((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ A + stdE q ⊗ₖ A') * ((stdKinv q ^ a) ⊗ₖ P) *
        (((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ B + stdE q ⊗ₖ B') * ((stdKinv q ^ b) ⊗ₖ R)) =
      (stdKinv q ^ (a + b)) ⊗ₖ (A * P * (B * R)) +
        stdE q ⊗ₖ ((q : k) ^ (a + b) • (A' * P * (B * R)) +
          (((q⁻¹ : kˣ) : k) ^ a * (q : k) ^ b) • (A * P * (B' * R))) := by
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.kronecker_add, Matrix.kronecker_smul, stdE_mul_stdKinv_pow, stdKinv_pow_mul_stdE,
    Matrix.smul_mul, Matrix.mul_smul, ← pow_add, stdE_mul_stdE, Matrix.smul_kronecker,
    smul_smul, smul_zero, Matrix.zero_kronecker, add_zero]
  module

/-- The term of `antipodeSumE'` on `V ⊗ X`, with the coefficient removed. -/
theorem kronecker_term_E' {m : Type*} [Fintype m] [DecidableEq m] (A A' P B B' R : Matrix m m k)
    (a : ℕ) :
    ((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ A + stdE q ⊗ₖ A') * ((stdKinv q ^ a) ⊗ₖ P) *
        (((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ B + stdE q ⊗ₖ B') * ((stdK q ^ a) ⊗ₖ R)) =
      (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ (A * P * (B * R)) +
        stdE q ⊗ₖ (A' * P * (B * R) +
          ((q⁻¹ : kˣ) : k) ^ (2 * a) • (A * P * (B' * R))) := by
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.kronecker_add, Matrix.kronecker_smul, stdE_mul_stdKinv_pow, stdKinv_pow_mul_stdE,
    stdE_mul_stdK_pow, Matrix.smul_mul, Matrix.mul_smul, stdKinv_pow_mul_stdK_pow,
    stdE_mul_stdE, Matrix.smul_kronecker, smul_smul, smul_zero, Matrix.zero_kronecker, add_zero,
    val_pow_mul_inv_val_pow, one_smul]
  rw [← pow_add, two_mul]
  abel

/-- The term of the sums for `F` on `V ⊗ X`. -/
theorem kronecker_term_F {m : Type*} [Fintype m] [DecidableEq m] (A A' B B' : Matrix m m k)
    (a b : ℕ) :
    ((stdKinv q ^ a) ⊗ₖ A + stdF q ⊗ₖ A') * ((stdKinv q ^ b) ⊗ₖ B + stdF q ⊗ₖ B') =
      (stdKinv q ^ (a + b)) ⊗ₖ (A * B) +
        stdF q ⊗ₖ (((q⁻¹ : kˣ) : k) ^ b • (A' * B) + (q : k) ^ a • (A * B')) := by
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← pow_add,
    Matrix.kronecker_add, Matrix.kronecker_smul, stdF_mul_stdKinv_pow, stdKinv_pow_mul_stdF,
    stdF_mul_stdF, Matrix.smul_kronecker, Matrix.zero_kronecker, add_zero]
  abel

/-- A product of four square matrices depends on the factors alone. -/
private theorem term_congr {n : Type*} [Fintype n] {A A' P P' B B' R R' : Matrix n n k}
    (hA : A = A') (hP : P = P') (hB : B = B') (hR : R = R') :
    A * P * (B * R) = A' * P' * (B' * R') := by
  subst hA hP hB hR; rfl

variable {X}

/-- The identity `∑ h₁ S(h₂) = ε(h)` for `h = E^(r)` passes from `X` to `V ⊗ X`. -/
theorem antipodeSumE_std_tensor (h : ∀ r, antipodeSumE X r = if r = 0 then 1 else 0) (r : ℕ) :
    antipodeSumE (std q ⊗ X) r = if r = 0 then 1 else 0 := by
  let T : ℕ × ℕ → Matrix X.obj.ι X.obj.ι k := fun p =>
    ((q : k) ^ (p.1 * p.2) * antipodeCoeffE q p.2) •
      ((q : k) ^ r • (lowerE X p.1 * X.obj.Kinv ^ p.1 * (X.divE p.2 * X.obj.Kinv ^ p.2)) +
        (((q⁻¹ : kˣ) : k) ^ p.1 * (q : k) ^ p.2) •
          (X.divE p.1 * X.obj.Kinv ^ p.1 * (lowerE X p.2 * X.obj.Kinv ^ p.2)))
  have main : antipodeSumE (std q ⊗ X) r =
      (stdKinv q ^ r) ⊗ₖ antipodeSumE X r + stdE q ⊗ₖ ∑ p ∈ Finset.antidiagonal r, T p := by
    have e : antipodeSumE (std q ⊗ X) r = ∑ p ∈ Finset.antidiagonal r,
        ((q : k) ^ (p.1 * p.2) * antipodeCoeffE q p.2) •
          (((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ X.divE p.1 + stdE q ⊗ₖ lowerE X p.1) *
              ((stdKinv q ^ p.1) ⊗ₖ (X.obj.Kinv ^ p.1)) *
            (((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ X.divE p.2 + stdE q ⊗ₖ lowerE X p.2) *
              ((stdKinv q ^ p.2) ⊗ₖ (X.obj.Kinv ^ p.2)))) :=
      Finset.sum_congr rfl fun p _ =>
        (congrArg ((q : k) ^ (p.1 * p.2) • ·) (Matrix.mul_smul _ _ _)).trans
          ((smul_smul _ _ _).trans (congrArg (_ • ·) (term_congr (std_tensor_divE X p.1)
            (std_tensor_Kinv_pow X p.1) (std_tensor_divE X p.2) (std_tensor_Kinv_pow X p.2))))
    rw [e, antipodeSumE, kronecker_sum, kronecker_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [antipodeE, Matrix.mul_smul, smul_smul]
    rw [kronecker_term_E, Finset.mem_antidiagonal.mp hp, smul_add, ← Matrix.kronecker_smul,
      ← Matrix.kronecker_smul]
  have hT : ∑ p ∈ Finset.antidiagonal r, T p = 0 := by
    cases r with
    | zero => simp [T, lowerE]
    | succ n =>
      simp only [T, smul_add]
      rw [Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.sum_antidiagonal_succ', ← add_add_add_comm]
      simp only [lowerE, Matrix.zero_mul, Matrix.mul_zero, smul_zero, zero_add]
      rw [← Finset.sum_add_distrib]
      have e : ∀ p ∈ Finset.antidiagonal n,
          ((q : k) ^ ((p.1 + 1) * p.2) * antipodeCoeffE q p.2) •
              (q : k) ^ (n + 1) • ((q : k) ^ p.1 • (X.divE p.1 * X.obj.K) * X.obj.Kinv ^ (p.1 + 1) *
                (X.divE p.2 * X.obj.Kinv ^ p.2)) +
            ((q : k) ^ (p.1 * (p.2 + 1)) * antipodeCoeffE q (p.2 + 1)) •
              (((q⁻¹ : kˣ) : k) ^ p.1 * (q : k) ^ (p.2 + 1)) •
                (X.divE p.1 * X.obj.Kinv ^ p.1 *
                  ((q : k) ^ p.2 • (X.divE p.2 * X.obj.K) * X.obj.Kinv ^ (p.2 + 1))) =
          ((q : k) ^ (2 * n + 1) - q) • ((q : k) ^ (p.1 * p.2) •
            (X.divE p.1 * X.obj.Kinv ^ p.1 * antipodeE X p.2)) := by
        rintro ⟨a, b⟩ hab
        rw [Finset.mem_antidiagonal] at hab
        obtain rfl : a + b = n := hab
        have hK : ∀ (M : Matrix X.obj.ι X.obj.ι k) (i : ℕ),
            M * X.obj.K * X.obj.Kinv ^ (i + 1) = M * X.obj.Kinv ^ i := fun M i => by
          rw [pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc X.obj.K, K_mul_Kinv,
            Matrix.one_mul]
        simp only [antipodeE, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hK, ← add_smul]
        congr 1
        rw [antipodeCoeffE_succ]
        have h1 := val_pow_mul_inv_val_pow q a
        have h2 := val_pow_mul_inv_val_pow q b
        linear_combination
          (-(q : k) ^ (a * b) * (q : k) * antipodeCoeffE q b *
            (q : k) ^ b * ((q⁻¹ : kˣ) : k) ^ b *
            (q : k) ^ b * ((q⁻¹ : kˣ) : k) ^ b) * h1 +
          (-(q : k) ^ (a * b) * (q : k) * antipodeCoeffE q b *
            ((q : k) ^ b * ((q⁻¹ : kˣ) : k) ^ b + 1)) * h2
      rw [Finset.sum_congr rfl e, ← Finset.smul_sum]
      change ((q : k) ^ (2 * n + 1) - q) • antipodeSumE X n = 0
      rw [h]
      rcases n with _ | n <;> simp
  rw [main, hT, h, Matrix.kronecker_zero, add_zero]
  rcases r with _ | r
  · simp
    rfl
  · simp
    rfl

/-- The identity `∑ S(h₁) h₂ = ε(h)` for `h = E^(r)` passes from `X` to `V ⊗ X`. -/
theorem antipodeSumE'_std_tensor (h : ∀ r, antipodeSumE' X r = if r = 0 then 1 else 0) (r : ℕ) :
    antipodeSumE' (std q ⊗ X) r = if r = 0 then 1 else 0 := by
  let T : ℕ × ℕ → Matrix X.obj.ι X.obj.ι k := fun p =>
    ((q : k) ^ (p.1 * p.2) * antipodeCoeffE q p.1) •
      (lowerE X p.1 * X.obj.Kinv ^ p.1 * (X.divE p.2 * X.obj.K ^ p.1) +
        ((q⁻¹ : kˣ) : k) ^ (2 * p.1) •
          (X.divE p.1 * X.obj.Kinv ^ p.1 * (lowerE X p.2 * X.obj.K ^ p.1)))
  have main : antipodeSumE' (std q ⊗ X) r =
      (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ antipodeSumE' X r +
        stdE q ⊗ₖ ∑ p ∈ Finset.antidiagonal r, T p := by
    have e : antipodeSumE' (std q ⊗ X) r = ∑ p ∈ Finset.antidiagonal r,
        ((q : k) ^ (p.1 * p.2) * antipodeCoeffE q p.1) •
          (((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ X.divE p.1 + stdE q ⊗ₖ lowerE X p.1) *
              ((stdKinv q ^ p.1) ⊗ₖ (X.obj.Kinv ^ p.1)) *
            (((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ X.divE p.2 + stdE q ⊗ₖ lowerE X p.2) *
              ((stdK q ^ p.1) ⊗ₖ (X.obj.K ^ p.1)))) :=
      Finset.sum_congr rfl fun p _ =>
        (congrArg ((q : k) ^ (p.1 * p.2) • ·) (Matrix.smul_mul _ _ _)).trans
          ((smul_smul _ _ _).trans (congrArg (_ • ·) (term_congr (std_tensor_divE X p.1)
            (std_tensor_Kinv_pow X p.1) (std_tensor_divE X p.2) (std_tensor_K_pow X p.1))))
    rw [e, antipodeSumE', kronecker_sum, kronecker_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [antipodeE, Matrix.smul_mul, smul_smul]
    rw [kronecker_term_E', smul_add, ← Matrix.kronecker_smul, ← Matrix.kronecker_smul]
  have hT : ∑ p ∈ Finset.antidiagonal r, T p = 0 := by
    cases r with
    | zero => simp [T, lowerE]
    | succ n =>
      simp only [T, smul_add]
      rw [Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.sum_antidiagonal_succ']
      simp only [lowerE, Matrix.zero_mul, Matrix.mul_zero, smul_zero, zero_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun p _ => ?_
      obtain ⟨a, b⟩ := p
      have hK1 : ∀ (M : Matrix X.obj.ι X.obj.ι k),
          M * X.obj.K * X.obj.Kinv ^ (a + 1) = M * X.obj.Kinv ^ a := fun M => by
        rw [pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc X.obj.K, K_mul_Kinv, Matrix.one_mul]
      have hK2 : ∀ (M : Matrix X.obj.ι X.obj.ι k),
          M * X.obj.K * X.obj.K ^ a = M * X.obj.K ^ (a + 1) := fun M => by
        rw [pow_succ', Matrix.mul_assoc]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hK1, hK2, ← add_smul]
      rw [antipodeCoeffE_succ]
      convert zero_smul k _ using 2
      ring
  rw [main, hT, h, Matrix.kronecker_zero, add_zero]
  rcases r with _ | r
  · simp
    rfl
  · simp
    rfl

/-- `∑ h₁ S(h₂)` for `h = F^(r)` with the powers of `K` cancelled. -/
theorem antipodeSumF_eq (Y : LusztigModule q) (r : ℕ) :
    antipodeSumF Y r = ∑ p ∈ Finset.antidiagonal r,
      ((q : k) ^ (p.1 * p.2) * antipodeCoeffF q p.2) • (Y.divF p.1 * Y.divF p.2) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [antipodeF, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (_ ^ p.2),
    Kinv_pow_mul_K_pow, Matrix.one_mul]

/-- `∑ S(h₁) h₂` for `h = F^(r)` with the powers of `K` collected on the left. -/
theorem antipodeSumF'_eq (Y : LusztigModule q) (r : ℕ) :
    antipodeSumF' Y r = Y.obj.K ^ r * ∑ p ∈ Finset.antidiagonal r,
      ((q : k) ^ (p.1 * p.2) * antipodeCoeffF q p.1) • (Y.divF p.1 * Y.divF p.2) := by
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h : p.2 + p.1 = r := (add_comm _ _).trans (Finset.mem_antidiagonal.mp hp)
  simp only [antipodeF, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Matrix.mul_assoc,
    ← pow_add, h]

/-- The identity `∑ h₁ S(h₂) = ε(h)` for `h = F^(r)` passes from `X` to `V ⊗ X`. -/
theorem antipodeSumF_std_tensor (h : ∀ r, antipodeSumF X r = if r = 0 then 1 else 0) (r : ℕ) :
    antipodeSumF (std q ⊗ X) r = if r = 0 then 1 else 0 := by
  let T : ℕ × ℕ → Matrix X.obj.ι X.obj.ι k := fun p =>
    ((q : k) ^ (p.1 * p.2) * antipodeCoeffF q p.2) •
      (((q⁻¹ : kˣ) : k) ^ p.2 • (lowerF X p.1 * X.divF p.2) +
        (q : k) ^ p.1 • (X.divF p.1 * lowerF X p.2))
  have main : antipodeSumF (std q ⊗ X) r =
      (stdKinv q ^ r) ⊗ₖ antipodeSumF X r + stdF q ⊗ₖ ∑ p ∈ Finset.antidiagonal r, T p := by
    have e : antipodeSumF (std q ⊗ X) r = ∑ p ∈ Finset.antidiagonal r,
        ((q : k) ^ (p.1 * p.2) * antipodeCoeffF q p.2) •
          (((stdKinv q ^ p.1) ⊗ₖ X.divF p.1 + stdF q ⊗ₖ lowerF X p.1) *
            ((stdKinv q ^ p.2) ⊗ₖ X.divF p.2 + stdF q ⊗ₖ lowerF X p.2)) :=
      (antipodeSumF_eq _ r).trans (Finset.sum_congr rfl fun p _ => congrArg (_ • ·)
        (congrArg₂ (· * ·) (std_tensor_divF X p.1) (std_tensor_divF X p.2)))
    rw [e, antipodeSumF_eq, kronecker_sum, kronecker_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [kronecker_term_F, Finset.mem_antidiagonal.mp hp, smul_add, ← Matrix.kronecker_smul,
      ← Matrix.kronecker_smul]
  have hT : ∑ p ∈ Finset.antidiagonal r, T p = 0 := by
    cases r with
    | zero => simp [T, lowerF]
    | succ n =>
      simp only [T, smul_add]
      rw [Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.sum_antidiagonal_succ']
      simp only [lowerF, Matrix.zero_mul, Matrix.mul_zero, smul_zero, zero_add]
      rw [← Finset.sum_add_distrib]
      have e : ∀ p ∈ Finset.antidiagonal n,
          ((q : k) ^ ((p.1 + 1) * p.2) * antipodeCoeffF q p.2) •
              ((q⁻¹ : kˣ) : k) ^ p.2 • (X.divF p.1 * X.divF p.2) +
            ((q : k) ^ (p.1 * (p.2 + 1)) * antipodeCoeffF q (p.2 + 1)) •
              (q : k) ^ p.1 • (X.divF p.1 * X.divF p.2) =
          (1 - (q : k) ^ (2 * n)) •
            ((q : k) ^ (p.1 * p.2) * antipodeCoeffF q p.2) • (X.divF p.1 * X.divF p.2) := by
        rintro ⟨a, b⟩ hab
        rw [Finset.mem_antidiagonal] at hab
        obtain rfl : a + b = n := hab
        simp only [smul_smul, ← add_smul]
        congr 1
        rw [antipodeCoeffF_succ]
        linear_combination
          (q : k) ^ (a * b) * antipodeCoeffF q b * val_pow_mul_inv_val_pow q b
      rw [Finset.sum_congr rfl e, ← Finset.smul_sum, ← antipodeSumF_eq, h]
      rcases n with _ | n <;> simp
  rw [main, hT, h, Matrix.kronecker_zero, add_zero]
  rcases r with _ | r
  · simp
    rfl
  · simp
    rfl

/-- The identity `∑ S(h₁) h₂ = ε(h)` for `h = F^(r)` passes from `X` to `V ⊗ X`. -/
theorem antipodeSumF'_std_tensor (h : ∀ r, antipodeSumF' X r = if r = 0 then 1 else 0) (r : ℕ) :
    antipodeSumF' (std q ⊗ X) r = if r = 0 then 1 else 0 := by
  let T : ℕ × ℕ → Matrix X.obj.ι X.obj.ι k := fun p =>
    ((q : k) ^ (p.1 * p.2) * antipodeCoeffF q p.1) •
      (((q⁻¹ : kˣ) : k) ^ p.2 • (lowerF X p.1 * X.divF p.2) +
        (q : k) ^ p.1 • (X.divF p.1 * lowerF X p.2))
  have main : antipodeSumF' (std q ⊗ X) r =
      ((stdK q ^ r) * (stdKinv q ^ r)) ⊗ₖ antipodeSumF' X r +
        (stdK q ^ r * stdF q) ⊗ₖ (X.obj.K ^ r * ∑ p ∈ Finset.antidiagonal r, T p) := by
    have e : antipodeSumF' (std q ⊗ X) r = ((stdK q ^ r) ⊗ₖ (X.obj.K ^ r)) *
        ∑ p ∈ Finset.antidiagonal r, ((q : k) ^ (p.1 * p.2) * antipodeCoeffF q p.1) •
          (((stdKinv q ^ p.1) ⊗ₖ X.divF p.1 + stdF q ⊗ₖ lowerF X p.1) *
            ((stdKinv q ^ p.2) ⊗ₖ X.divF p.2 + stdF q ⊗ₖ lowerF X p.2)) :=
      (antipodeSumF'_eq _ r).trans (congrArg₂ (· * ·) (std_tensor_K_pow X r)
        (Finset.sum_congr rfl fun p _ => congrArg (_ • ·)
          (congrArg₂ (· * ·) (std_tensor_divF X p.1) (std_tensor_divF X p.2))))
    rw [e, antipodeSumF'_eq, Matrix.mul_kronecker_mul,
      Matrix.mul_kronecker_mul, ← Matrix.mul_add, kronecker_sum, kronecker_sum,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [kronecker_term_F, Finset.mem_antidiagonal.mp hp, smul_add, ← Matrix.kronecker_smul,
      ← Matrix.kronecker_smul]
  have hT : ∑ p ∈ Finset.antidiagonal r, T p = 0 := by
    cases r with
    | zero => simp [T, lowerF]
    | succ n =>
      simp only [T, smul_add]
      rw [Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.sum_antidiagonal_succ']
      simp only [lowerF, Matrix.zero_mul, Matrix.mul_zero, smul_zero, zero_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun p _ => ?_
      obtain ⟨a, b⟩ := p
      simp only [smul_smul, ← add_smul]
      rw [antipodeCoeffF_succ]
      convert zero_smul k _ using 2
      linear_combination
        -((q : k) ^ (a * b) * (q : k) ^ (2 * a) * antipodeCoeffF q a) *
          val_pow_mul_inv_val_pow q b
  rw [main, hT, h, Matrix.mul_zero, Matrix.kronecker_zero, add_zero, stdK_pow_mul_stdKinv_pow]
  rcases r with _ | r
  · simp
    rfl
  · simp
    rfl

/-- The identities of the antipode pass from `X` to `V ⊗ X`. -/
theorem IsAntipodal.std_tensor (h : IsAntipodal X) : IsAntipodal (std q ⊗ X) :=
  ⟨antipodeSumE_std_tensor h.sumE, antipodeSumE'_std_tensor h.sumE',
    antipodeSumF_std_tensor h.sumF, antipodeSumF'_std_tensor h.sumF'⟩

end Step

/-! ### The unit and retracts -/

/-- On the unit the identities of the antipode hold. -/
theorem isAntipodal_unit : IsAntipodal (𝟙_ (LusztigModule q)) := by
  let e : ℕ → Matrix Unit Unit k := fun r => if r = 0 then 1 else 0
  have h0 : ∀ {f : ℕ × ℕ → Matrix Unit Unit k} (r : ℕ), (∀ p, p ≠ (0, 0) → f p = 0) →
      f (0, 0) = 1 → ∑ p ∈ Finset.antidiagonal r, f p = if r = 0 then 1 else 0 := by
    intro f r hf h1
    rcases r with _ | r
    · simp [h1]
    · rw [if_neg (Nat.succ_ne_zero r)]
      refine Finset.sum_eq_zero fun p hp => hf p ?_
      rintro rfl
      simp at hp
  have he : ∀ p : ℕ × ℕ, p ≠ (0, 0) → e p.1 = 0 ∨ e p.2 = 0 := by
    rintro ⟨a, b⟩ h
    rcases a with _ | a
    · exact .inr (if_neg fun hb : b = 0 => h (by rw [hb]))
    · exact .inl (if_neg (Nat.succ_ne_zero a))
  have hE : ∀ r, (𝟙_ (LusztigModule q)).divE r = e r := fun _ => rfl
  have hF : ∀ r, (𝟙_ (LusztigModule q)).divF r = e r := fun _ => rfl
  have h1 : e 0 = 1 := if_pos rfl
  refine ⟨fun r => h0 r ?_ ?_, fun r => h0 r ?_ ?_, fun r => h0 r ?_ ?_, fun r => h0 r ?_ ?_⟩
  · intro p hp
    rcases he p hp with h | h <;> simp [antipodeE, hE, h]
  · simp [antipodeE, antipodeCoeffE, hE, h1]
  · intro p hp
    rcases he p hp with h | h <;> simp [antipodeE, hE, h]
  · simp [antipodeE, antipodeCoeffE, hE, h1]
  · intro p hp
    rcases he p hp with h | h <;> simp [antipodeF, hF, h]
  · simp [antipodeF, antipodeCoeffF, hF, h1]
  · intro p hp
    rcases he p hp with h | h <;> simp [antipodeF, hF, h]
  · simp [antipodeF, antipodeCoeffF, hF, h1]

section Retract

variable {X Y : LusztigModule q} (f : X ⟶ Y)

/-- A morphism intertwines the antipodes of the divided powers of `E`. -/
theorem hom_mul_antipodeE (r : ℕ) : f.1.1 * antipodeE X r = antipodeE Y r * f.1.1 := by
  rw [antipodeE, antipodeE, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hom_mul_divE,
    Matrix.mul_assoc, hom_mul_Kinv_pow, ← Matrix.mul_assoc]

/-- A morphism intertwines the antipodes of the divided powers of `F`. -/
theorem hom_mul_antipodeF (r : ℕ) : f.1.1 * antipodeF X r = antipodeF Y r * f.1.1 := by
  rw [antipodeF, antipodeF, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hom_mul_K_pow,
    Matrix.mul_assoc, hom_mul_divF, ← Matrix.mul_assoc]

/-- A morphism intertwines the sums of the identities of the antipode. -/
theorem hom_mul_antipodeSum (r : ℕ) :
    f.1.1 * antipodeSumE X r = antipodeSumE Y r * f.1.1 ∧
      f.1.1 * antipodeSumE' X r = antipodeSumE' Y r * f.1.1 ∧
      f.1.1 * antipodeSumF X r = antipodeSumF Y r * f.1.1 ∧
      f.1.1 * antipodeSumF' X r = antipodeSumF' Y r * f.1.1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [antipodeSumE, antipodeSumE', antipodeSumF, antipodeSumF', Matrix.mul_sum,
      Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul] <;>
    refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hom_mul_divE, Matrix.mul_assoc (Y.divE p.1),
      hom_mul_Kinv_pow, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (antipodeE X p.2),
      hom_mul_antipodeE, ← Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, hom_mul_antipodeE, Matrix.mul_assoc, ← Matrix.mul_assoc f.1.1,
      hom_mul_divE, Matrix.mul_assoc, hom_mul_K_pow]
    simp only [Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hom_mul_divF, Matrix.mul_assoc (Y.divF p.1),
      hom_mul_Kinv_pow, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (antipodeF X p.2),
      hom_mul_antipodeF, ← Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hom_mul_K_pow, Matrix.mul_assoc (Y.obj.K ^ p.2),
      hom_mul_antipodeF, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (X.divF p.2),
      hom_mul_divF, ← Matrix.mul_assoc]

end Retract

/-- A weight module with divided powers whose identity is a finite sum of morphisms that factor
through modules satisfying the identities of the antipode satisfies them. -/
theorem IsAntipodal.of_sum {X : LusztigModule q} {R : Type} [Fintype R] (B : R → LusztigModule q)
    (hB : ∀ j, IsAntipodal (B j)) (u : ∀ j, X ⟶ B j) (v : ∀ j, B j ⟶ X)
    (h : ∑ j, u j ≫ v j = 𝟙 X) : IsAntipodal X := by
  have h1 : ∑ j, (v j).1.1 * (u j).1.1 = 1 := by
    have hval : ∀ (t : Finset R), (∑ j ∈ t, u j ≫ v j).1.1 = ∑ j ∈ t, (v j).1.1 * (u j).1.1 := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => rfl
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    rw [← hval, h]
    rfl
  have key : ∀ (M : Matrix X.obj.ι X.obj.ι k) (N : ∀ j, Matrix (B j).obj.ι (B j).obj.ι k) (r : ℕ),
      (∀ j, (v j).1.1 * N j = M * (v j).1.1) → (∀ j, N j = if r = 0 then 1 else 0) →
      M = if r = 0 then 1 else 0 := by
    intro M N r hv hN
    calc M = M * ∑ j, (v j).1.1 * (u j).1.1 := by rw [h1, Matrix.mul_one]
      _ = ∑ j, (v j).1.1 * N j * (u j).1.1 := by
        rw [Matrix.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hv, Matrix.mul_assoc]
      _ = if r = 0 then 1 else 0 := by
        simp only [hN]
        split_ifs with hr
        · simp only [Matrix.mul_one, h1]
        · simp
  exact ⟨fun r => key _ _ r (fun j => (hom_mul_antipodeSum (v j) r).1) fun j => (hB j).sumE r,
    fun r => key _ _ r (fun j => (hom_mul_antipodeSum (v j) r).2.1) fun j => (hB j).sumE' r,
    fun r => key _ _ r (fun j => (hom_mul_antipodeSum (v j) r).2.2.1) fun j => (hB j).sumF r,
    fun r => key _ _ r (fun j => (hom_mul_antipodeSum (v j) r).2.2.2) fun j => (hB j).sumF' r⟩

/-- The tensor powers of the fundamental module satisfy the identities of the antipode. -/
theorem isAntipodal_tensorPow : ∀ n : ℕ, IsAntipodal (BraidRep.tensorPow (std q) n)
  | 0 => isAntipodal_unit
  | n + 1 => (isAntipodal_tensorPow n).std_tensor

end LusztigModule

/-- A tilting module satisfies the identities of the antipode. -/
theorem IsTilting.isAntipodal {X : LusztigModule q} (hX : IsTilting q X) : X.IsAntipodal := by
  obtain ⟨J, _, a, i, p, h⟩ := hX
  exact LusztigModule.IsAntipodal.of_sum _ (fun j => LusztigModule.isAntipodal_tensorPow (a j))
    i p h

/-! ### The pairings of a module with its dual -/

namespace LusztigModule

variable (X : LusztigModule q)

/-- The transposes of the powers of `K` are these powers. -/
theorem transpose_K_pow (n : ℕ) : (X.obj.K ^ n).transpose = X.obj.K ^ n := by
  rw [Matrix.transpose_pow, WeightModuleB.K, Matrix.diagonal_transpose]

/-- The transposes of the powers of `K⁻¹` are these powers. -/
theorem transpose_Kinv_pow (n : ℕ) : (X.obj.Kinv ^ n).transpose = X.obj.Kinv ^ n := by
  rw [Matrix.transpose_pow, WeightModuleB.Kinv, Matrix.diagonal_transpose]

/-- The value at the identity pairing of the identity or of zero. -/
theorem ite_apply_eq (r : ℕ) (i j : X.obj.ι) :
    (if r = 0 then (1 : Matrix X.obj.ι X.obj.ι k) else 0) i j =
      if r = 0 then (if i = j then 1 else 0) else 0 := by
  rcases r with _ | r
  · exact Matrix.one_apply
  · rfl

variable {X}

/-- When the identities of the antipode hold, the canonical vector of `X ⊗ X^*` commutes with
the divided powers. -/
theorem IsAntipodal.coevaluation_mem (h : X.IsAntipodal) :
    WeightModuleB.coevaluation X.obj ∈ homSubmodule (𝟙_ (LusztigModule q)) (X ⊗ X.dual) := by
  intro r
  have hL : ∀ i j, (pairingMatrix k X.obj.ι * (if r = 0 then (1 : Matrix Unit Unit k) else 0))
      (i, j) () = if r = 0 then (if i = j then 1 else 0) else 0 := by
    intro i j
    split_ifs <;> simp_all [pairingMatrix_apply]
  constructor
  · change pairingMatrix k X.obj.ι * (if r = 0 then (1 : Matrix Unit Unit k) else 0) =
      (∑ p ∈ Finset.antidiagonal r, (q : k) ^ (p.1 * p.2) •
        (X.divE p.1 ⊗ₖ ((antipodeE X p.2).transpose * X.obj.Kinv ^ p.1))) *
        pairingMatrix k X.obj.ι
    ext ⟨i, j⟩ ⟨⟩
    rw [hL, ← ite_apply_eq, ← h.sumE r, antipodeSumE, Matrix.sum_mul, Matrix.sum_apply,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, kronecker_mul_pairingMatrix,
      Matrix.transpose_mul, Matrix.transpose_transpose, transpose_Kinv_pow, ← Matrix.mul_assoc]
  · change pairingMatrix k X.obj.ι * (if r = 0 then (1 : Matrix Unit Unit k) else 0) =
      (∑ p ∈ Finset.antidiagonal r, (q : k) ^ (p.1 * p.2) •
        ((X.divF p.1 * X.obj.Kinv ^ p.2) ⊗ₖ (antipodeF X p.2).transpose)) *
        pairingMatrix k X.obj.ι
    ext ⟨i, j⟩ ⟨⟩
    rw [hL, ← ite_apply_eq, ← h.sumF r, antipodeSumF, Matrix.sum_mul, Matrix.sum_apply,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, kronecker_mul_pairingMatrix,
      Matrix.transpose_transpose]

/-- When the identities of the antipode hold, the evaluation of `X^* ⊗ X` commutes with the
divided powers. -/
theorem IsAntipodal.evaluation_mem (h : X.IsAntipodal) :
    WeightModuleB.evaluation X.obj ∈ homSubmodule (X.dual ⊗ X) (𝟙_ (LusztigModule q)) := by
  intro r
  have hR : ∀ i j, ((if r = 0 then (1 : Matrix Unit Unit k) else 0) *
      (pairingMatrix k X.obj.ι).transpose) () (i, j) =
        if r = 0 then (if i = j then 1 else 0) else 0 := by
    intro i j
    split_ifs <;> simp_all [pairingMatrix_apply]
  constructor
  · change (pairingMatrix k X.obj.ι).transpose * (∑ p ∈ Finset.antidiagonal r,
        (q : k) ^ (p.1 * p.2) • ((antipodeE X p.1).transpose ⊗ₖ (X.divE p.2 * X.obj.K ^ p.1))) =
      (if r = 0 then (1 : Matrix Unit Unit k) else 0) * (pairingMatrix k X.obj.ι).transpose
    ext ⟨⟩ ⟨i, j⟩
    rw [hR, ← ite_apply_eq, ← h.sumE' r, antipodeSumE', Matrix.mul_sum, Matrix.sum_apply,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply,
      pairingMatrix_transpose_mul_kronecker, Matrix.transpose_transpose]
  · change (pairingMatrix k X.obj.ι).transpose * (∑ p ∈ Finset.antidiagonal r,
        (q : k) ^ (p.1 * p.2) •
          (((antipodeF X p.1).transpose * X.obj.dual.Kinv ^ p.2) ⊗ₖ X.divF p.2)) =
      (if r = 0 then (1 : Matrix Unit Unit k) else 0) * (pairingMatrix k X.obj.ι).transpose
    ext ⟨⟩ ⟨i, j⟩
    rw [hR, ← ite_apply_eq, ← h.sumF' r, antipodeSumF', Matrix.mul_sum, Matrix.sum_apply,
      Matrix.sum_apply, WeightModuleB.dual_Kinv]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply,
      pairingMatrix_transpose_mul_kronecker, Matrix.transpose_mul, Matrix.transpose_transpose,
      transpose_K_pow]

/-- When the identities of the antipode hold, the dual is a right dual in the category of weight
modules with divided powers. -/
@[instance_reducible]
def IsAntipodal.exactPairing (h : X.IsAntipodal) : ExactPairing X X.dual where
  coevaluation' := ⟨WeightModuleB.coevaluation X.obj, h.coevaluation_mem⟩
  evaluation' := ⟨WeightModuleB.evaluation X.obj, h.evaluation_mem⟩
  coevaluation_evaluation' := hom_ext (by
    simp only [comp_val, whiskerLeft_val, whiskerRight_val]
    exact (WeightModuleB.exactPairing X.obj).coevaluation_evaluation')
  evaluation_coevaluation' := hom_ext (by
    simp only [comp_val, whiskerLeft_val, whiskerRight_val]
    exact (WeightModuleB.exactPairing X.obj).evaluation_coevaluation')

/-- The transpose of a morphism, as a morphism between the duals. -/
def dualMap {Y : LusztigModule q} (f : X ⟶ Y) : Y.dual ⟶ X.dual :=
  ⟨WeightModuleB.dualMap f.1, fun r => by
    constructor
    · change f.1.1.transpose * (antipodeE Y r).transpose =
        (antipodeE X r).transpose * f.1.1.transpose
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hom_mul_antipodeE]
    · change f.1.1.transpose * (antipodeF Y r).transpose =
        (antipodeF X r).transpose * f.1.1.transpose
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hom_mul_antipodeF]⟩

/-- The fundamental module with its divided powers is its own right dual. -/
@[instance_reducible]
def stdExactPairing (q : kˣ) : ExactPairing (std q) (std q) where
  coevaluation' := ⟨coev q, coev_mem_homSubmodule q⟩
  evaluation' := ⟨-ev q, Submodule.neg_mem _ (ev_mem_homSubmodule q)⟩
  coevaluation_evaluation' := hom_ext (by
    simp only [comp_val, whiskerLeft_val, whiskerRight_val]
    exact WeightModuleB.whiskerLeft_coev_comp_neg_ev_whiskerRight q)
  evaluation_coevaluation' := hom_ext (by
    simp only [comp_val, whiskerLeft_val, whiskerRight_val]
    exact WeightModuleB.coev_whiskerRight_comp_whiskerLeft_neg_ev q)

/-- The duals of the tensor powers of the fundamental module are tilting. -/
theorem isTilting_dual_tensorPow (n : ℕ) : IsTilting q (BraidRep.tensorPow (std q) n).dual := by
  have retract : ∀ {A B : LusztigModule q}, IsTilting q B → (A ≅ B) → IsTilting q A :=
    fun {A B} hB e => IsTilting.of_sum (R := Unit) (fun _ => B) (fun _ => hB) (fun _ => e.hom)
      (fun _ => e.inv) (by rw [Finset.univ_unique, Finset.sum_singleton, e.hom_inv_id])
  induction n with
  | zero =>
    exact retract isTilting_unit
      (rightDualIso (isAntipodal_tensorPow 0).exactPairing
        (exactPairingUnit : ExactPairing (𝟙_ (LusztigModule q)) (𝟙_ (LusztigModule q))))
  | succ n ih =>
    let _ := stdExactPairing q
    let _ := (isAntipodal_tensorPow (q := q) n).exactPairing
    exact retract (ih.tensor isTilting_std)
      (rightDualIso (isAntipodal_tensorPow (n + 1)).exactPairing
        (ExactPairing.tensor : ExactPairing (std q ⊗ BraidRep.tensorPow (std q) n)
          ((BraidRep.tensorPow (std q) n).dual ⊗ std q)))

end LusztigModule

/-- The dual of a tilting module is a tilting module. -/
theorem IsTilting.dual {X : LusztigModule q} (hX : IsTilting q X) : IsTilting q X.dual := by
  obtain ⟨J, _, a, i, p, h⟩ := hX
  refine IsTilting.of_sum (fun j => (BraidRep.tensorPow (LusztigModule.std q) (a j)).dual)
    (fun j => LusztigModule.isTilting_dual_tensorPow (a j)) (fun j => LusztigModule.dualMap (p j))
    (fun j => LusztigModule.dualMap (i j)) ?_
  apply LusztigModule.hom_ext
  have hs := congrArg (fun φ => WeightModuleB.dualMap φ)
    (congrArg ((LusztigModule.forget q).map) h)
  change (LusztigModule.forget q).map _ = _
  rw [Functor.map_sum] at hs ⊢
  rw [WeightModuleB.dualMap_sum] at hs
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (hs.trans (WeightModuleB.dualMap_id X.obj))
  exact (WeightModuleB.dualMap_comp (i j).1 (p j).1).symm

/-- The tilting modules of quantum `sl₂` are right rigid, for every parameter: the dual of a
tilting module is the dual module, on which the divided powers act through the antipode, with
the pairings `1 ↦ ∑ᵢ eᵢ ⊗ eⁱ` and `eⁱ ⊗ eⱼ ↦ δᵢⱼ`. -/
instance TiltingCat.rightRigidCategory (q : kˣ) : RightRigidCategory (TiltingCat q) where
  rightDual X :=
    { rightDual := ⟨X.obj.dual, X.property.dual⟩
      exact :=
        { coevaluation' := ObjectProperty.homMk
            ⟨WeightModuleB.coevaluation X.obj.obj, X.property.isAntipodal.coevaluation_mem⟩
          evaluation' := ObjectProperty.homMk
            ⟨WeightModuleB.evaluation X.obj.obj, X.property.isAntipodal.evaluation_mem⟩
          coevaluation_evaluation' := ObjectProperty.hom_ext _
            X.property.isAntipodal.exactPairing.coevaluation_evaluation'
          evaluation_coevaluation' := ObjectProperty.hom_ext _
            X.property.isAntipodal.exactPairing.evaluation_coevaluation' } }

end QuantumSl2
