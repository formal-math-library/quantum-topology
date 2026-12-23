/-
Evaluation of Verma modules of quantum affine sl(2).
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.LinearCombination

/-!
# The evaluation Verma modules of quantum affine `sl(2)`

For a Cartan datum on one index, `v = q ^ d` with `v² ≠ 1`, a unit `μ` and a point `a`, the
functions on `ℕ` carry operators with Drinfeld's relations: with `p_j = a v^(-2j)` the current
`x⁻_r` sends `δ_j` to `p_j ^ r δ_(j+1)`, `x⁺_r` sends `δ_(j+1)` to
`p_j ^ r [j+1] (μ v^(-j) - μ⁻¹ v^j) / (v - v⁻¹) δ_j`, and `k` is `μ v^(-2j)` at `j`.
-/

namespace QuantumGroup

namespace QuantumAffine

/-- The exponential coefficients turn sums into products of series. -/
theorem mk_expCoeff_add (b c : ℕ → ℂ) :
    PowerSeries.mk (expCoeff fun m => b m + c m) =
      PowerSeries.mk (expCoeff b) * PowerSeries.mk (expCoeff c) := by
  have h0 : ∀ a : ℕ → ℂ, expCoeff a 0 = 1 := fun a => by simp [expCoeff]
  have hd : ∀ a : ℕ → ℂ, PowerSeries.derivative ℂ (PowerSeries.mk (expCoeff a)) =
      PowerSeries.mk (fun i => ((i : ℂ) + 1) * a (i + 1)) * PowerSeries.mk (expCoeff a) := by
    intro a
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, mul_comm, expCoeff_succ,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp
  set P := PowerSeries.mk (expCoeff b) * PowerSeries.mk (expCoeff c) with hP
  have hPd : PowerSeries.derivative ℂ P =
      PowerSeries.mk (fun i => ((i : ℂ) + 1) * (b (i + 1) + c (i + 1))) * P := by
    rw [hP, Derivation.leibniz, hd b, hd c, smul_eq_mul, smul_eq_mul,
      show PowerSeries.mk (fun i : ℕ => ((i : ℂ) + 1) * (b (i + 1) + c (i + 1))) =
        PowerSeries.mk (fun i : ℕ => ((i : ℂ) + 1) * b (i + 1)) +
          PowerSeries.mk (fun i : ℕ => ((i : ℂ) + 1) * c (i + 1)) by ext n; simp [mul_add]]
    ring
  clear_value P
  ext n
  rw [PowerSeries.coeff_mk]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [h0, hP, PowerSeries.coeff_mul]
      simp [h0]
    · apply mul_left_cancel₀ (Nat.cast_add_one_ne_zero n : (n : ℂ) + 1 ≠ 0)
      have h := congrArg (PowerSeries.coeff n) hPd
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
      rw [expCoeff_succ, mul_comm _ (PowerSeries.coeff (n + 1) P), h]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [PowerSeries.coeff_mk, ih _ (by simp at hi; omega)]

/-- The series `∑ c^n u^n` is inverse to `1 - c u`. -/
theorem one_sub_mul_geom (c : ℂ) :
    (1 - PowerSeries.C c * PowerSeries.X) * PowerSeries.mk (fun n => c ^ n) = 1 := by
  ext n
  rcases n with _ | n
  · simp
  · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ',
      sub_self, PowerSeries.coeff_one, if_neg n.succ_ne_zero]

/-- The exponential of `∑ (p₁^m + p₂^m - p₃^m - p₄^m) / m u^m`, in partial fractions. -/
theorem expCoeff_two_ratio (b : ℕ → ℂ) {p₁ p₂ p₃ p₄ κ X Y : ℂ} (h₁ : p₁ ≠ 0) (h₂ : p₂ ≠ 0)
    (hb : ∀ m : ℕ, m ≠ 0 → (m : ℂ) * b m = p₁ ^ m + p₂ ^ m - p₃ ^ m - p₄ ^ m)
    (e₁ : X * p₁ - Y * p₂ = κ * (p₁ + p₂ - p₃ - p₄))
    (e₂ : κ * (p₃ * p₄) = (κ - X + Y) * (p₁ * p₂)) (n : ℕ) :
    κ * expCoeff b n = if n = 0 then κ else X * p₁ ^ n - Y * p₂ ^ n := by
  let f : ℂ → ℂ → ℕ → ℂ := fun p r m => (p ^ m - r ^ m) / m
  have hsum : expCoeff b = expCoeff fun m => f p₁ p₃ m + f p₂ p₄ m := by
    funext N
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 3
    ext m
    simp only [PowerSeries.coeff_mk]
    split_ifs with hm
    · rfl
    · have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
      apply mul_left_cancel₀ hm'
      rw [hb m hm]
      simp only [f]
      field_simp
      ring
  have hser : ∀ p r : ℂ, p ≠ 0 → PowerSeries.mk (expCoeff (f p r)) =
      (1 - PowerSeries.C r * PowerSeries.X) * PowerSeries.mk (fun n => p ^ n) := by
    intro p r hp
    ext N
    rw [PowerSeries.coeff_mk, expCoeff_ratio (f p r) p (r / p) (fun m hm => by
      have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
      simp only [f]
      rw [div_pow]
      field_simp)]
    rcases N with _ | N
    · simp
    · rw [if_neg N.succ_ne_zero, sub_mul (1 : PowerSeries ℂ), one_mul, map_sub,
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ]
      field_simp
  have key : PowerSeries.mk (fun n => κ * expCoeff b n) =
      PowerSeries.mk (fun n => if n = 0 then κ else X * p₁ ^ n - Y * p₂ ^ n) := by
    have hdec : PowerSeries.mk (fun n => if n = 0 then κ else X * p₁ ^ n - Y * p₂ ^ n) =
        PowerSeries.C (κ - X + Y) + PowerSeries.C X * PowerSeries.mk (fun n => p₁ ^ n) -
          PowerSeries.C Y * PowerSeries.mk (fun n => p₂ ^ n) := by
      ext N
      rcases N with _ | N <;> simp
      ring
    rw [hdec, show PowerSeries.mk (fun n => κ * expCoeff b n) =
      PowerSeries.C κ * PowerSeries.mk (expCoeff b) by ext; simp, hsum, mk_expCoeff_add,
      hser _ _ h₁, hser _ _ h₂]
    have g₁ := one_sub_mul_geom p₁
    have g₂ := one_sub_mul_geom p₂
    have E₁ := congrArg (PowerSeries.C (R := ℂ)) e₁
    have E₂ := congrArg (PowerSeries.C (R := ℂ)) e₂
    simp only [map_mul, map_sub, map_add] at E₁ E₂ ⊢
    linear_combination
      (-(PowerSeries.X * (PowerSeries.mk fun n => p₁ ^ n) *
        (PowerSeries.mk fun n => p₂ ^ n))) * E₁ +
      (PowerSeries.X ^ 2 * (PowerSeries.mk fun n => p₁ ^ n) *
        (PowerSeries.mk fun n => p₂ ^ n)) * E₂ +
      (PowerSeries.C κ - PowerSeries.C X + PowerSeries.C Y -
        PowerSeries.C Y * (PowerSeries.mk fun n => p₂ ^ n)) * g₁ +
      ((PowerSeries.C κ - PowerSeries.C X + PowerSeries.C Y) *
        ((1 - PowerSeries.C p₁ * PowerSeries.X) * PowerSeries.mk fun n => p₁ ^ n) +
        PowerSeries.C X * (PowerSeries.mk fun n => p₁ ^ n)) * g₂
  simpa using congrArg (PowerSeries.coeff n) key

variable (C : CartanDatum (Fin 1)) (q : ℂˣ) (μ a : ℂˣ)

/-- The point `p_j = a v^(-2j)`, for an integer `j`. -/
def vermaPoint (j : ℤ) : ℂˣ :=
  a * qPow C q 0 ^ (-2 * j)

/-- The eigenvalue `μ v^(-2j)` of `k` at `j`. -/
def vermaWeight (j : ℤ) : ℂˣ :=
  μ * qPow C q 0 ^ (-2 * j)

/-- The coefficient `[j+1] (μ v^(-j) - μ⁻¹ v^j) / (v - v⁻¹)` of the raising current. -/
noncomputable def vermaCoeff (j : ℤ) : ℂ :=
  qInt (qPow C q 0) (j + 1) *
    (((μ * qPow C q 0 ^ (-j) : ℂˣ) : ℂ) - ((μ⁻¹ * qPow C q 0 ^ j : ℂˣ) : ℂ)) *
      ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ))⁻¹

/-- The eigenvalue of `h_r` at `j`, times `r (v - v⁻¹)`. -/
noncomputable def vermaLog (r : ℤ) (j : ℤ) : ℂ :=
  ((vermaPoint C q a j ^ r : ℂˣ) : ℂ) + ((vermaPoint C q a (j - 1) ^ r : ℂˣ) : ℂ) -
    (((a * μ⁻¹ * μ⁻¹) ^ r : ℂˣ) : ℂ) - ((vermaPoint C q a (-1) ^ r : ℂˣ) : ℂ)

/-- The operator `δ_j ↦ p_j ^ r δ_(j+1)`. -/
def vermaLower (r : ℤ) : Module.End ℂ (ℕ → ℂ) where
  toFun f
    | 0 => 0
    | j + 1 => ((vermaPoint C q a j ^ r : ℂˣ) : ℂ) * f j
  map_add' f g := by
    funext j
    rcases j with _ | j <;> simp [mul_add]
  map_smul' c f := by
    funext j
    rcases j with _ | j <;> simp [mul_left_comm]

/-- The operator `δ_(j+1) ↦ p_j ^ r N_j δ_j`. -/
noncomputable def vermaRaise (r : ℤ) : Module.End ℂ (ℕ → ℂ) where
  toFun f j := vermaCoeff C q μ j * ((vermaPoint C q a j ^ r : ℂˣ) : ℂ) * f (j + 1)
  map_add' f g := by funext j; simp [mul_add]
  map_smul' c f := by funext j; simp [mul_left_comm]

/-- The values of the evaluation Verma module on the generators. -/
noncomputable def vermaGen : Gen (Fin 1) → Module.End ℂ (ℕ → ℂ)
  | .inl (s, _, r) => if s = 1 then vermaRaise C q μ a r else vermaLower C q a r
  | .inr (.inl (_, r)) => Algebra.lmul ℂ (ℕ → ℂ) fun j =>
      ((r : ℤ) : ℂ)⁻¹ * ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ))⁻¹ * vermaLog C q μ a r j
  | .inr (.inr (.inl (s, _))) => Algebra.lmul ℂ (ℕ → ℂ) fun j =>
      ((vermaWeight C q μ j ^ (s : ℤ) : ℂˣ) : ℂ)
  | .inr (.inr (.inr _)) => 1

variable {C q μ a} (hv : (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) ≠ 0)

/-- The powers of the central generator act as `1`. -/
theorem verma_freeCPow (n : ℤ) : FreeAlgebra.lift ℂ (vermaGen C q μ a) (freeCPow n) = 1 := by
  unfold freeCPow freeC
  split <;> simp [vermaGen]

include hv in
/-- The coefficient of the raising current without quantum integers. -/
theorem vermaCoeff_mul (j : ℤ) :
    ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)) * ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)) *
      vermaCoeff C q μ j =
    ((qPow C q 0 : ℂ) * (qPow C q 0 : ℂ) ^ j - ((qPow C q 0 : ℂ) * (qPow C q 0 : ℂ) ^ j)⁻¹) *
      ((μ : ℂ) / (qPow C q 0 : ℂ) ^ j - (qPow C q 0 : ℂ) ^ j / μ) := by
  have h1 := sub_inv_mul_qInt (qPow C q 0) (j + 1)
  have hne := (qPow C q 0).ne_zero
  set c := (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)
  have h1' : c * qInt (qPow C q 0) (j + 1) = (qPow C q 0 : ℂ) * (qPow C q 0 : ℂ) ^ j -
      ((qPow C q 0 : ℂ) * (qPow C q 0 : ℂ) ^ j)⁻¹ := by
    rw [h1, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, neg_add, zpow_add₀ hne,
      zpow_add₀ hne, zpow_one, zpow_neg_one, zpow_neg, mul_inv_rev, mul_comm, mul_comm _⁻¹]
  rw [vermaCoeff, ← h1']
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, zpow_neg]
  have hμ := μ.ne_zero
  have hc' : (qPow C q 0 : ℂ) - ((qPow C q 0 : ℂ))⁻¹ = c := by
    simp [c, Units.val_inv_eq_inv_val]
  rw [hc']
  calc c * c * (qInt (qPow C q 0) (j + 1) * ((μ : ℂ) * ((qPow C q 0 : ℂ) ^ j)⁻¹ -
        (μ : ℂ)⁻¹ * (qPow C q 0 : ℂ) ^ j) * c⁻¹)
      = c * (c * c⁻¹) * (qInt (qPow C q 0) (j + 1) * ((μ : ℂ) * ((qPow C q 0 : ℂ) ^ j)⁻¹ -
        (μ : ℂ)⁻¹ * (qPow C q 0 : ℂ) ^ j)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hv]; ring

include hv in
/-- The coefficients of the raising current differ by `k - k⁻¹`. -/
theorem vermaCoeff_sub (j : ℤ) :
    ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)) * (vermaCoeff C q μ j - vermaCoeff C q μ (j - 1)) =
      (vermaWeight C q μ j : ℂ) - ((vermaWeight C q μ j)⁻¹ : ℂˣ) := by
  apply mul_left_cancel₀ hv
  rw [← mul_assoc, mul_sub, vermaCoeff_mul hv, vermaCoeff_mul hv]
  have hne := (qPow C q 0).ne_zero
  have hμ := μ.ne_zero
  simp only [vermaWeight, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]
  rw [show j - 1 = j + -1 by ring, show -2 * j = -j + -j by ring]
  simp only [zpow_add₀ hne, zpow_neg, zpow_one]
  field_simp
  ring

include hv in
/-- The value of the series `φ^s` at a point. -/
theorem verma_expCoeff (s : ℤˣ) (j : ℕ) (n : ℕ) :
    ((vermaWeight C q μ j ^ (s : ℤ) : ℂˣ) : ℂ) * expCoeff (fun m : ℕ => if m = 0 then 0 else
      (m : ℂ)⁻¹ * vermaLog C q μ a ((s : ℤ) * m) j) n =
      if n = 0 then ((vermaWeight C q μ j ^ (s : ℤ) : ℂˣ) : ℂ)
      else ((s : ℤ) : ℂ) * ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)) *
        (vermaCoeff C q μ j * ((vermaPoint C q a j ^ ((s : ℤ) * n) : ℂˣ) : ℂ) -
          vermaCoeff C q μ ((j : ℤ) - 1) *
            ((vermaPoint C q a ((j : ℤ) - 1) ^ ((s : ℤ) * n) : ℂˣ) : ℂ)) := by
  have hne := (qPow C q 0).ne_zero
  have hμ := μ.ne_zero
  have ha := a.ne_zero
  set c := (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)
  have hpow : ∀ (u : ℂˣ) (m : ℕ), ((u ^ ((s : ℤ) * m) : ℂˣ) : ℂ) = ((u ^ (s : ℤ) : ℂˣ) : ℂ) ^ m :=
    fun u m => by rw [zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  rw [expCoeff_two_ratio _ (p₁ := ((vermaPoint C q a j ^ (s : ℤ) : ℂˣ) : ℂ))
    (p₂ := ((vermaPoint C q a ((j : ℤ) - 1) ^ (s : ℤ) : ℂˣ) : ℂ))
    (p₃ := (((a * μ⁻¹ * μ⁻¹) ^ (s : ℤ) : ℂˣ) : ℂ))
    (p₄ := ((vermaPoint C q a (-1) ^ (s : ℤ) : ℂˣ) : ℂ))
    (X := ((s : ℤ) : ℂ) * c * vermaCoeff C q μ j)
    (Y := ((s : ℤ) : ℂ) * c * vermaCoeff C q μ ((j : ℤ) - 1))
    (Units.ne_zero _) (Units.ne_zero _)]
  · rcases n with _ | n
    · simp
    · rw [if_neg n.succ_ne_zero, if_neg n.succ_ne_zero, hpow, hpow]
      ring
  · intro m hm
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
    rw [if_neg hm, mul_inv_cancel_left₀ hm', vermaLog, hpow, hpow, hpow, hpow]
  all_goals
    apply mul_left_cancel₀ hv
    have h1 := vermaCoeff_mul (C := C) (q := q) (μ := μ) hv (j : ℤ)
    have h2 := vermaCoeff_mul (C := C) (q := q) (μ := μ) hv ((j : ℤ) - 1)
    rcases Int.units_eq_one_or s with rfl | rfl
    all_goals
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, zpow_one, zpow_neg,
        vermaWeight, vermaPoint, mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_zpow_eq_zpow_val] at h1 h2 ⊢
      rw [show (j : ℤ) - 1 = j + -1 by ring] at h2 ⊢
      rw [show -2 * ((j : ℤ) + -1) = -(j : ℤ) + -(j : ℤ) + 2 by ring,
        show -2 * (j : ℤ) = -(j : ℤ) + -(j : ℤ) by ring,
        show -2 * (-1 : ℤ) = 2 by ring]
      simp only [zpow_add₀ hne, zpow_neg, zpow_ofNat] at h1 h2 ⊢
      rw [show c = ((qPow C q 0 : ℂ) ^ 2 - 1) / (qPow C q 0 : ℂ) by
        simp only [c, Units.val_inv_eq_inv_val]; field_simp]
      field_simp at h1 h2 ⊢
      first
        | linear_combination h1 - (qPow C q 0 : ℂ) ^ 2 * h2
        | linear_combination h1 - h2
        | linear_combination h2 - h1
        | (apply mul_left_cancel₀ (pow_ne_zero 2 (zpow_ne_zero (j : ℤ) hne))
           linear_combination h2 - (qPow C q 0 : ℂ) ^ 2 * h1)


/-- The coefficient below the top vanishes. -/
theorem vermaCoeff_neg_one : vermaCoeff C q μ (-1) = 0 := by
  simp [vermaCoeff, qInt]

/-- The point moves by `v⁻²` with each step. -/
theorem vermaPoint_add_one (j : ℤ) :
    vermaPoint C q a (j + 1) = vermaPoint C q a j * qPow C q 0 ^ (-2 : ℤ) := by
  rw [vermaPoint, vermaPoint, mul_assoc, ← zpow_add]
  congr 2
  ring

/-- The weight moves by `v⁻²` with each step. -/
theorem vermaWeight_add_one (j : ℤ) :
    vermaWeight C q μ (j + 1) = vermaWeight C q μ j * qPow C q 0 ^ (-2 : ℤ) := by
  rw [vermaWeight, vermaWeight, mul_assoc, ← zpow_add]
  congr 2
  ring

/-- The eigenvalues of `h_r` at neighbours differ by a quantum integer. -/
theorem vermaLog_sub (r j : ℤ) :
    vermaLog C q μ a r j - vermaLog C q μ a r (j + 1) =
      ((vermaPoint C q a j ^ r : ℂˣ) : ℂ) *
        (((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)) * qInt (qPow C q 0) (r * 2)) := by
  have h1 : vermaPoint C q a (j - 1) ^ r = vermaPoint C q a j ^ r * qPow C q 0 ^ (r * 2) := by
    rw [vermaPoint, vermaPoint, mul_zpow, mul_zpow, mul_assoc, ← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 2
    ring
  rw [sub_inv_mul_qInt, vermaLog, vermaLog, add_sub_cancel_right, h1, vermaPoint_add_one]
  simp only [mul_zpow, ← zpow_mul, show (-2 : ℤ) * r = -(r * 2) by ring, Units.val_mul]
  ring

include hv in
/-- The Cartan–Drinfeld elements act by multiplication. -/
theorem verma_freePhi (s : ℤˣ) (n : ℤ) :
    FreeAlgebra.lift ℂ (vermaGen C q μ a) (freePhi C q s 0 n) =
      Algebra.lmul ℂ (ℕ → ℂ) fun j : ℕ => if (s : ℤ) * n < 0 then 0 else if n = 0 then
          ((vermaWeight C q μ j ^ (s : ℤ) : ℂˣ) : ℂ)
        else ((s : ℤ) : ℂ) * ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)) *
          (vermaCoeff C q μ j * ((vermaPoint C q a j ^ n : ℂˣ) : ℂ) -
            vermaCoeff C q μ ((j : ℤ) - 1) *
              ((vermaPoint C q a ((j : ℤ) - 1) ^ n : ℂˣ) : ℂ)) := by
  rcases lt_or_ge ((s : ℤ) * n) 0 with h | h
  · simp only [if_pos h]
    rw [freePhi, if_neg (not_le.2 h), map_zero]
    exact (map_zero (Algebra.lmul ℂ (ℕ → ℂ))).symm
  simp only [if_neg (not_lt.2 h)]
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h
  have hn : n = (s : ℤ) * N := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp at hN ⊢ <;> omega
  rw [freePhi, if_pos h, map_mul, map_expCoeff, hN, Int.toNat_natCast]
  set g : ℕ → ℕ → ℂ := fun m j => if m = 0 then 0 else
    (m : ℂ)⁻¹ * vermaLog C q μ a ((s : ℤ) * m) j
  have key : (fun m : ℕ => FreeAlgebra.lift ℂ (vermaGen C q μ a) (if hm : m = 0 then 0 else
      (((s : ℤ) : ℂ) * ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ))) •
        freeH 0 ⟨(s : ℤ) * m, mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hm)⟩)) =
      fun m => Algebra.lmul ℂ (ℕ → ℂ) (g m) := by
    funext m
    rcases eq_or_ne m 0 with rfl | hm
    · rw [dif_pos rfl, map_zero]
      exact (map_zero (Algebra.lmul ℂ (ℕ → ℂ))).symm
    · rw [dif_neg hm, map_smul, freeH, FreeAlgebra.lift_ι_apply, vermaGen, ← map_smul]
      congr 1
      funext j
      have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
      simp only [g, if_neg hm, Pi.smul_apply, smul_eq_mul]
      rw [show ∀ e c r L : ℂ, e * c * (r * c⁻¹ * L) = e * r * L * (c * c⁻¹) from
        fun _ _ _ _ => by ring, mul_inv_cancel₀ hv, mul_one]
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  rw [key, ← map_expCoeff, freeK, FreeAlgebra.lift_ι_apply, vermaGen, ← map_mul]
  congr 1
  funext j
  have hj : expCoeff g N j = expCoeff (fun m => g m j) N :=
    map_expCoeff (Pi.evalAlgHom ℂ (fun _ : ℕ => ℂ) j) g N
  rw [Pi.mul_apply, hj, verma_expCoeff hv, hn]
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · rw [if_neg hN0, if_neg (mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hN0))]

include hv in
/-- The values of the evaluation Verma module respect Drinfeld's relations. -/
theorem vermaGen_rel (u w : FreeAlgebra ℂ (Gen (Fin 1))) (h : Rel C q u w) :
    FreeAlgebra.lift ℂ (vermaGen C q μ a) u = FreeAlgebra.lift ℂ (vermaGen C q μ a) w := by
  have hc : C.cartan 0 0 = 2 := C.cartan_diag 0
  have hne := (qPow C q 0).ne_zero
  have hμ := μ.ne_zero
  have ha := a.ne_zero
  rcases h with ⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
  · simp [freeC, vermaGen]
  · simp [freeC, vermaGen]
  · simp only [Fin.eq_zero i, freeK, map_mul, map_one, FreeAlgebra.lift_ι_apply, vermaGen]
    rw [← map_mul, ← map_one (Algebra.lmul ℂ (ℕ → ℂ))]
    congr 1
    funext p
    rw [Pi.mul_apply, Pi.one_apply, Units.val_neg, zpow_neg, Units.mul_inv]
  · simp [Fin.eq_zero i, Fin.eq_zero j]
  · simp only [freeK, freeH]
    rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    exact ((Commute.all _ _).map (Algebra.lmul ℂ (ℕ → ℂ))).eq
  · simp only [Fin.eq_zero i, Fin.eq_zero j, hc, freeK, freeX, map_mul, map_smul,
      FreeAlgebra.lift_ι_apply, vermaGen]
    refine LinearMap.ext fun f => funext fun p => ?_
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [vermaRaise, vermaWeight_add_one, zpow_neg]
      field_simp
    · rcases p with _ | p
      · simp [vermaLower]
      · simp [vermaLower, vermaWeight_add_one, zpow_neg]
        field_simp
  · simp only [freeH, map_sub, map_mul, FreeAlgebra.lift_ι_apply, vermaGen]
    rw [((Commute.all _ _).map (Algebra.lmul ℂ (ℕ → ℂ))).eq, sub_self]
    split_ifs <;> simp [verma_freeCPow]
  · simp only [Fin.eq_zero i, Fin.eq_zero j, hc, freeH, freeX, map_sub, map_mul, map_smul,
      verma_freeCPow, one_mul, FreeAlgebra.lift_ι_apply, vermaGen]
    refine LinearMap.ext fun f => funext fun p => ?_
    rcases Int.units_eq_one_or s with rfl | rfl
    · have hlog := sub_eq_iff_eq_add.1 (vermaLog_sub (C := C) (q := q) (μ := μ) (a := a) (r : ℤ) (p : ℤ))
      have hr : ((r : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 r.2
      generalize hq : qInt (qPow C q 0) ((r : ℤ) * 2) = Q at hlog ⊢
      generalize hd : (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) = d at hlog hv ⊢
      simp [vermaRaise, hlog, zpow_add₀]
      field_simp
      ring
    · rcases p with _ | p
      · simp [vermaLower]
      · have hlog := sub_eq_iff_eq_add.1 (vermaLog_sub (C := C) (q := q) (μ := μ) (a := a) (r : ℤ) (p : ℤ))
        have hr : ((r : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 r.2
        generalize hq : qInt (qPow C q 0) ((r : ℤ) * 2) = Q at hlog ⊢
        generalize hd : (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) = d at hlog hv ⊢
        simp [vermaLower, hlog, zpow_add₀]
        field_simp
        ring
  · simp only [Fin.eq_zero i, Fin.eq_zero j, hc, freeX, map_sub, map_mul, map_smul,
      FreeAlgebra.lift_ι_apply, vermaGen]
    refine LinearMap.ext fun f => funext fun p => ?_
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [vermaRaise, vermaPoint_add_one, zpow_add₀, mul_zpow, zpow_neg]
      field_simp
    · rcases p with _ | _ | p
      · simp [vermaLower]
      · simp [vermaLower]
      · simp [vermaLower, vermaPoint_add_one, zpow_add₀, mul_zpow, zpow_neg]
        field_simp
  · rw [Fin.eq_zero i, map_smul, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul,
      verma_freeCPow, verma_freeCPow, one_mul, one_mul, verma_freePhi hv, verma_freePhi hv]
    simp only [freeX, FreeAlgebra.lift_ι_apply, vermaGen, if_neg (show (-1 : ℤˣ) ≠ 1 by decide),
      if_true]
    refine LinearMap.ext fun f => funext fun p => ?_
    rw [← map_sub, ← map_smul]
    have key : vermaRaise C q μ a r (vermaLower C q a l f) p -
        vermaLower C q a l (vermaRaise C q μ a r f) p =
        (vermaCoeff C q μ p * ((vermaPoint C q a p ^ (r + l) : ℂˣ) : ℂ) -
          vermaCoeff C q μ ((p : ℤ) - 1) *
            ((vermaPoint C q a ((p : ℤ) - 1) ^ (r + l) : ℂˣ) : ℂ)) * f p := by
      rcases p with _ | p
      · simp [vermaRaise, vermaLower, vermaCoeff_neg_one, zpow_add₀]
        ring
      · simp [vermaRaise, vermaLower, zpow_add₀]
        ring
    refine key.trans ?_
    rw [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', Pi.mul_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    congr 1
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
      zpow_one, zpow_neg_one, Left.neg_neg_iff]
    have hsub := vermaCoeff_sub (μ := μ) hv (p : ℤ)
    rcases lt_trichotomy (r + l) 0 with h0 | h0 | h0
    · rw [if_pos h0, if_neg (by omega : ¬ 0 < r + l), if_neg h0.ne]
      field_simp
      ring
    · rw [h0, if_neg (by omega : ¬ (0 : ℤ) < 0), if_pos rfl, zpow_zero, zpow_zero, Units.val_one,
        mul_one, mul_one, eq_inv_mul_iff_mul_eq₀ hv, hsub]
      simp
    · rw [if_pos h0, if_neg (by omega : ¬ r + l < 0), if_neg h0.ne']
      field_simp
      ring
  · exact absurd (Subsingleton.elim i j) hij
  · exact absurd (Subsingleton.elim i j) hij

variable (C q μ a) in
/-- The evaluation Verma module of quantum affine `sl(2)`, as an algebra map into operators. -/
noncomputable def vermaRep : QuantumAffine C q →ₐ[ℂ] Module.End ℂ (ℕ → ℂ) :=
  lift (vermaGen C q μ a) (vermaGen_rel hv)

end QuantumAffine

end QuantumGroup
