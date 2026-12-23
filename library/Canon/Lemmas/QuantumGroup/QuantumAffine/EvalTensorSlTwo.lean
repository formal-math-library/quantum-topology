/-
The tensor product of two evaluation modules of quantum affine sl(2).
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalSlTwo
import Canon.QuantumGroup.CartanSlTwo
import Mathlib.Algebra.Field.GeomSum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NoncommRing

/-!
# A tensor product of two evaluation modules of quantum affine `sl(2)`

At `q = 2` the product of the evaluation modules at `1` and at `1`, the first one rotated by `3`,
so that its currents have their pole at `3`.  With `h = diag(1, -1)` and `E`, `F` the matrix units,
`x^+_k` is `3^k E ⊗ 1 + diag(-1/4, 11/4) ⊗ E`, `x^-_k` is `1 ⊗ F + 3^k F ⊗ diag(11/4, -1/4)`, the
logarithmic generators are primitive and the `φ^±` group-like.
-/

noncomputable section

open scoped Kronecker

namespace QuantumGroup.QuantumAffine

/-- The exponential coefficients of a sum are the convolution of the two sequences of them. -/
theorem expCoeff_add (a b : ℕ → ℂ) (n : ℕ) :
    expCoeff (fun m => a m + b m) n =
      ∑ p ∈ Finset.range (n + 1), expCoeff a p * expCoeff b (n - p) := by
  have hd : ∀ f : ℕ → ℂ, PowerSeries.derivative ℂ (PowerSeries.mk (expCoeff f)) =
      PowerSeries.derivative ℂ (logSeries f) * PowerSeries.mk (expCoeff f) := fun f => by
    ext k
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, mul_comm, expCoeff_succ,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
    simp [logSeries, mul_comm (f (i + 1))]
  have hl : logSeries (fun m => a m + b m) = logSeries a + logSeries b := by
    ext m; by_cases hm : m = 0 <;> simp [logSeries, hm]
  have hP : PowerSeries.derivative ℂ
      (PowerSeries.mk (expCoeff a) * PowerSeries.mk (expCoeff b)) =
        PowerSeries.derivative ℂ (logSeries fun m => a m + b m) *
          (PowerSeries.mk (expCoeff a) * PowerSeries.mk (expCoeff b)) := by
    rw [Derivation.leibniz, hd, hd, hl, map_add, smul_eq_mul, smul_eq_mul]
    ring
  have main : ∀ k, expCoeff (fun m => a m + b m) k =
      PowerSeries.coeff k (PowerSeries.mk (expCoeff a) * PowerSeries.mk (expCoeff b)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | k
      · simp [expCoeff, PowerSeries.coeff_mul]
      · apply mul_right_cancel₀ (Nat.cast_add_one_ne_zero k : (k : ℂ) + 1 ≠ 0)
        have h1 := congrArg (PowerSeries.coeff k) hP
        rw [PowerSeries.coeff_derivative] at h1
        rw [h1, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_comm,
          expCoeff_succ]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [PowerSeries.coeff_derivative, ih (k - i) (by omega)]
        simp [logSeries, mul_comm (a (i + 1) + b (i + 1))]
  rw [main, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

namespace EvalTensor

open Matrix

/-- The parameter `q = 2`. -/
abbrev two : ℂˣ :=
  Units.mk0 2 two_ne_zero

/-- The moved pole `3` of the first factor. -/
abbrev three : ℂˣ :=
  Units.mk0 3 three_ne_zero

/-- `q_i = q`. -/
theorem qPow_two (i : Fin 1) : qPow CartanDatum.slTwo two i = two := by
  obtain rfl := Subsingleton.elim i 0
  exact pow_one _

/-- `q - q⁻¹ ≠ 0`. -/
theorem two_sub_inv : (qPow CartanDatum.slTwo two 0 : ℂ) -
    ((qPow CartanDatum.slTwo two 0)⁻¹ : ℂˣ) ≠ 0 := by
  rw [qPow_two]
  norm_num [Units.val_inv_eq_inv_val]

/-- The matrix of `x^+_k`, in `t = 3^k`. -/
def raising (t : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  t • (!![0, 1; 0, 0] ⊗ₖ 1) + !![-(1 / 4), 0; 0, 11 / 4] ⊗ₖ !![0, 1; 0, 0]

/-- The matrix of `x^-_k`, in `t = 3^k`. -/
def lowering (t : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  1 ⊗ₖ !![0, 0; 1, 0] + t • (!![0, 0; 1, 0] ⊗ₖ !![11 / 4, 0; 0, -(1 / 4)])

/-- The values on the generators. -/
def val : Gen (Fin 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | .inl (s, _, r) => if s = 1 then raising ((3 : ℂ) ^ r) else lowering ((3 : ℂ) ^ r)
  | .inr (.inl (i, r)) =>
      evalGen CartanDatum.slTwo two three (.inr (.inl (i, r))) ⊗ₖ 1 +
        1 ⊗ₖ evalGen CartanDatum.slTwo two 1 (.inr (.inl (i, r)))
  | .inr (.inr (.inl (s, i))) =>
      evalGen CartanDatum.slTwo two three (.inr (.inr (.inl (s, i)))) ⊗ₖ
        evalGen CartanDatum.slTwo two 1 (.inr (.inr (.inl (s, i))))
  | .inr (.inr (.inr _)) => 1

/-- The powers of the central generator act as `1`. -/
theorem lift_freeCPow (n : ℤ) : FreeAlgebra.lift ℂ val (freeCPow n) = 1 := by
  unfold freeCPow freeC
  split <;> simp [val]

/-- **The `φ^±` are group-like.** -/
theorem lift_freePhi_mul (s : ℤˣ) (m : ℕ) :
    FreeAlgebra.lift ℂ val (freePhi CartanDatum.slTwo two s 0 ((s : ℤ) * m)) =
      ∑ p ∈ Finset.range (m + 1),
        FreeAlgebra.lift ℂ (evalGen CartanDatum.slTwo two three)
            (freePhi CartanDatum.slTwo two s 0 ((s : ℤ) * p)) ⊗ₖ
          FreeAlgebra.lift ℂ (evalGen CartanDatum.slTwo two 1)
            (freePhi CartanDatum.slTwo two s 0 ((s : ℤ) * (m - p : ℕ))) := by
  have hss : ∀ k : ℕ, (s : ℤ) * ((s : ℤ) * k) = k := fun k => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  set f : ℂˣ → ℕ → Fin 2 → ℂ := fun a n => if hn : n = 0 then 0 else
    (((s : ℤ) : ℂ) * ((two : ℂ) - (two⁻¹ : ℂˣ)) *
      ((((s : ℤ) * n : ℤ) : ℂ)⁻¹ * qInt two ((s : ℤ) * n) * ((a ^ ((s : ℤ) * n) : ℂˣ) : ℂ))) •
      ![((two ^ (-((s : ℤ) * n)) : ℂˣ) : ℂ), -((two ^ ((s : ℤ) * n) : ℂˣ) : ℂ)] with hf
  have hone : ∀ (a : ℂˣ) (k : ℕ), FreeAlgebra.lift ℂ (evalGen CartanDatum.slTwo two a)
      (freePhi CartanDatum.slTwo two s 0 ((s : ℤ) * k)) =
        evalGen CartanDatum.slTwo two a (.inr (.inr (.inl (s, 0)))) *
          Matrix.diagonal (fun j => expCoeff (fun n => f a n j) k) := by
    intro a k
    rw [freePhi, if_pos (by rw [hss]; positivity), hss, Int.toNat_natCast, map_mul, map_expCoeff,
      freeK, FreeAlgebra.lift_ι_apply]
    congr 1
    have e : (fun n : ℕ => FreeAlgebra.lift ℂ (evalGen CartanDatum.slTwo two a)
        (if hn : n = 0 then 0 else (((s : ℤ) : ℂ) * ((qPow CartanDatum.slTwo two 0 : ℂ) -
          ((qPow CartanDatum.slTwo two 0)⁻¹ : ℂˣ))) •
            freeH 0 ⟨(s : ℤ) * n, mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hn)⟩)) =
        fun n => Matrix.diagonalAlgHom ℂ (f a n) := by
      funext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [hf]
      · rw [dif_neg hn]
        simp only [freeH, map_smul, FreeAlgebra.lift_ι_apply, evalGen, hf, dif_neg hn,
          qPow_two, Matrix.diagonalAlgHom_apply, ← Matrix.diagonal_smul, smul_smul]
    rw [e, ← map_expCoeff, Matrix.diagonalAlgHom_apply]
    exact congrArg _ (funext fun j => map_expCoeff (Pi.evalAlgHom ℂ (fun _ : Fin 2 => ℂ) j) _ k)
  simp only [hone, Matrix.mul_kronecker_mul, ← Finset.mul_sum, Matrix.diagonal_kronecker_diagonal]
  rw [freePhi, if_pos (by rw [hss]; positivity), hss, Int.toNat_natCast, map_mul, map_expCoeff,
    freeK, FreeAlgebra.lift_ι_apply]
  refine congrArg₂ (· * ·) rfl ?_
  have e : (fun n : ℕ => FreeAlgebra.lift ℂ val
      (if hn : n = 0 then 0 else (((s : ℤ) : ℂ) * ((qPow CartanDatum.slTwo two 0 : ℂ) -
        ((qPow CartanDatum.slTwo two 0)⁻¹ : ℂˣ))) •
          freeH 0 ⟨(s : ℤ) * n, mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hn)⟩)) =
      fun n => Matrix.diagonalAlgHom ℂ (fun j : Fin 2 × Fin 2 => f three n j.1 + f 1 n j.2) := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hf]
    · rw [dif_neg hn]
      simp only [freeH, map_smul, FreeAlgebra.lift_ι_apply, val, evalGen, qPow_two]
      simp only [← Matrix.diagonal_one, ← Matrix.diagonal_smul,
        Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_add, Matrix.diagonalAlgHom_apply]
      congr 1
      funext j
      obtain ⟨j₁, j₂⟩ := j
      fin_cases j₁ <;> fin_cases j₂ <;> simp [hf, hn] <;> ring
  rw [e, ← map_expCoeff, Matrix.diagonalAlgHom_apply]
  have d : ∀ (t : Finset ℕ) (g : ℕ → Fin 2 × Fin 2 → ℂ),
      ∑ p ∈ t, Matrix.diagonal (g p) = Matrix.diagonal (∑ p ∈ t, g p) := fun t g =>
    (map_sum (Matrix.diagonalAddMonoidHom (Fin 2 × Fin 2) ℂ) g t).symm
  rw [d]
  refine congrArg _ (funext fun j => ?_)
  rw [Finset.sum_apply, ← expCoeff_add]
  exact map_expCoeff (Pi.evalAlgHom ℂ (fun _ : Fin 2 × Fin 2 => ℂ) j) _ m

/-- The commutator of `x^+_r` and `x^-_l`, in `t = 3^r` and `u = 3^l`. -/
theorem raising_lowering (t u : ℂ) : raising t * lowering u - lowering u * raising t =
    (t * u) • (!![1, 0; 0, -1] ⊗ₖ !![11 / 4, 0; 0, -(1 / 4)]) +
      !![-(1 / 4), 0; 0, 11 / 4] ⊗ₖ !![1, 0; 0, -1] := by
  simp only [raising, lowering, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.mul_fin_two]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp <;> ring

/-- The exchange relations of two currents of one sign. -/
theorem exchange (t u : ℂ) :
    raising (3 * t) * raising u - (4 : ℂ) • (raising u * raising (3 * t)) =
        (4 : ℂ) • (raising t * raising (3 * u)) - raising (3 * u) * raising t ∧
      lowering (3 * t) * lowering u - (1 / 4 : ℂ) • (lowering u * lowering (3 * t)) =
        (1 / 4 : ℂ) • (lowering t * lowering (3 * u)) - lowering (3 * u) * lowering t := by
  constructor <;>
  · simp only [raising, lowering, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
      ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.mul_fin_two]
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp
    all_goals ring

/-- The diagonal matrix of `h_r` on one factor, in `R = 2^r`, `R' = 2^(-r)`. -/
abbrev weightMat (R R' : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![R', -R]

/-- The relations of a Cartan element with the currents, in `t = 3^r`, `u = 3^l`. -/
theorem weight_currents (R R' t u : ℂ) :
    (t • (weightMat R R' ⊗ₖ 1) + 1 ⊗ₖ weightMat R R') * raising u -
        raising u * (t • (weightMat R R' ⊗ₖ 1) + 1 ⊗ₖ weightMat R R') =
        (R + R') • raising (t * u) ∧
      (t • (weightMat R R' ⊗ₖ 1) + 1 ⊗ₖ weightMat R R') * lowering u -
        lowering u * (t • (weightMat R R' ⊗ₖ 1) + 1 ⊗ₖ weightMat R R') =
        -((R + R') • lowering (t * u)) := by
  constructor <;>
  · simp only [weightMat, raising, lowering, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
      ← Matrix.mul_kronecker_mul, mul_one, one_mul]
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [Matrix.vecMul_diagonal] <;> ring

/-- The difference `φ^+_n - φ^-_n`, divided by `q - q⁻¹`. -/
theorem phi_sub (n : ℤ) :
    (2 / 3 : ℂ) • (FreeAlgebra.lift ℂ val (freePhi CartanDatum.slTwo two 1 0 n) -
        FreeAlgebra.lift ℂ val (freePhi CartanDatum.slTwo two (-1) 0 n)) =
      (3 : ℂ) ^ n • (!![1, 0; 0, -1] ⊗ₖ !![11 / 4, 0; 0, -(1 / 4)]) +
        !![-(1 / 4), 0; 0, 11 / 4] ⊗ₖ !![1, 0; 0, -1] := by
  have hev : ∀ (a : ℂˣ) (s : ℤˣ) (k : ℕ), FreeAlgebra.lift ℂ (evalGen CartanDatum.slTwo two a)
      (freePhi CartanDatum.slTwo two s 0 ((s : ℤ) * k)) =
        if k = 0 then Matrix.diagonal ![((two ^ (s : ℤ) : ℂˣ) : ℂ), ((two ^ (-(s : ℤ)) : ℂˣ) : ℂ)]
        else (((s : ℤ) : ℂ) * (3 / 2) * ((a ^ ((s : ℤ) * k) : ℂˣ) : ℂ)) •
          Matrix.diagonal ![1, -1] := by
    intro a s k
    rw [eval_freePhi a, qPow_two,
      if_neg (by rcases Int.units_eq_one_or s with rfl | rfl <;> simp)]
    rcases k with _ | k
    · simp [evalGen, qPow_two]
    · rw [if_neg (mul_ne_zero s.ne_zero (by omega)), if_neg (by omega)]
      norm_num [Units.val_inv_eq_inv_val]
  have hneg : ∀ (s : ℤˣ) (k : ℤ), (s : ℤ) * k < 0 →
      FreeAlgebra.lift ℂ val (freePhi CartanDatum.slTwo two s 0 k) = 0 := fun s k h => by
    rw [freePhi, if_neg (not_le.2 h), map_zero]
  have hpos : ∀ (s : ℤˣ) (N : ℕ), FreeAlgebra.lift ℂ val
      (freePhi CartanDatum.slTwo two s 0 ((s : ℤ) * (N + 1 : ℕ))) =
        (((s : ℤ) : ℂ) * (3 / 2)) •
          (((three ^ ((s : ℤ) * (N + 1 : ℕ)) : ℂˣ) : ℂ) • (Matrix.diagonal ![1, -1] ⊗ₖ
              Matrix.diagonal ![((two ^ (s : ℤ) : ℂˣ) : ℂ), ((two ^ (-(s : ℤ)) : ℂˣ) : ℂ)]) +
            Matrix.diagonal ![((two ^ (s : ℤ) : ℂˣ) : ℂ), ((two ^ (-(s : ℤ)) : ℂˣ) : ℂ)] ⊗ₖ
              Matrix.diagonal ![1, -1]) +
        ((9 / 4 : ℂ) * ∑ k ∈ Finset.range N, ((three ^ (s : ℤ) : ℂˣ) : ℂ) ^ (k + 1)) •
          (Matrix.diagonal ![1, -1] ⊗ₖ Matrix.diagonal ![1, -1]) := by
    intro s N
    rw [lift_freePhi_mul, Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid : ∀ k ∈ Finset.range N,
        FreeAlgebra.lift ℂ (evalGen CartanDatum.slTwo two three)
            (freePhi CartanDatum.slTwo two s 0 ((s : ℤ) * (k + 1 : ℕ))) ⊗ₖ
          FreeAlgebra.lift ℂ (evalGen CartanDatum.slTwo two 1)
            (freePhi CartanDatum.slTwo two s 0 ((s : ℤ) * (N + 1 - (k + 1) : ℕ))) =
          ((9 / 4 : ℂ) * ((three ^ (s : ℤ) : ℂˣ) : ℂ) ^ (k + 1)) •
            (Matrix.diagonal ![1, -1] ⊗ₖ Matrix.diagonal ![1, -1]) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [hev, hev, if_neg (by omega), if_neg (by omega), Matrix.smul_kronecker,
        Matrix.kronecker_smul, smul_smul, one_zpow, Units.val_one, mul_one, zpow_mul,
        zpow_natCast, Units.val_pow_eq_pow_val]
      congr 1
      rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num <;> ring
    rw [Finset.sum_congr rfl hmid, hev, hev, hev, hev, Nat.sub_self]
    simp only [Nat.sub_zero, Nat.succ_ne_zero, if_false, if_true, one_zpow, Units.val_one, mul_one,
      Matrix.smul_kronecker, Matrix.kronecker_smul, ← Finset.sum_smul, ← Finset.mul_sum, smul_add,
      smul_smul]
    abel
  rcases lt_trichotomy n 0 with h | rfl | h
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = ((-1 : ℤˣ) : ℤ) * (N + 1 : ℕ) :=
      ⟨(-n - 1).toNat, by push_cast; omega⟩
    rw [hneg 1 _ (by simpa using h), hpos]
    simp only [pow_succ, ← Finset.sum_mul]
    rw [geom_sum_eq (by norm_num)]
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [Matrix.diagonal, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, zpow_sub₀,
        zpow_add₀]
    all_goals simp only [one_div, inv_pow]
    all_goals ring
  · have e : ∀ s : ℤˣ, FreeAlgebra.lift ℂ val (freePhi CartanDatum.slTwo two s 0 0) =
        Matrix.diagonal ![((two ^ (s : ℤ) : ℂˣ) : ℂ), ((two ^ (-(s : ℤ)) : ℂˣ) : ℂ)] ⊗ₖ
          Matrix.diagonal ![((two ^ (s : ℤ) : ℂˣ) : ℂ), ((two ^ (-(s : ℤ)) : ℂˣ) : ℂ)] := fun s => by
      have h := lift_freePhi_mul s 0
      simp only [zero_add, Finset.sum_range_one, Nat.sub_self, hev, if_true] at h
      simpa using h
    rw [e, e]
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [Matrix.diagonal, Units.val_inv_eq_inv_val]
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = ((1 : ℤˣ) : ℤ) * (N + 1 : ℕ) :=
      ⟨(n - 1).toNat, by push_cast; omega⟩
    rw [hneg (-1) _ (by rw [Units.val_neg, Units.val_one] at *; omega), hpos]
    simp only [pow_succ, ← Finset.sum_mul]
    rw [geom_sum_eq (by norm_num)]
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [Matrix.diagonal, zpow_natCast, zpow_add₀] <;> ring

/-- These values respect Drinfeld's relations. -/
theorem val_rel (u w : FreeAlgebra ℂ (Gen (Fin 1))) (h : Rel CartanDatum.slTwo two u w) :
    FreeAlgebra.lift ℂ val u = FreeAlgebra.lift ℂ val w := by
  have hc : CartanDatum.slTwo.cartan 0 0 = 2 := CartanDatum.slTwo.cartan_diag 0
  rcases h with ⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
  · simp [freeC, val]
  · simp [freeC, val]
  · simp only [Fin.eq_zero i, freeK, map_mul, map_one, FreeAlgebra.lift_ι_apply, val, evalGen,
      ← Matrix.mul_kronecker_mul, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.one_kronecker_one (α := ℂ) (m := Fin 2) (n := Fin 2)]
    congr 1 <;> rw [← Matrix.diagonal_one] <;> congr 1 <;> funext p <;>
      fin_cases p <;> simp [qPow_two, zpow_neg, zpow_ne_zero]
  · simp [Fin.eq_zero i, Fin.eq_zero j]
  · simp only [Fin.eq_zero i, Fin.eq_zero j, freeK, freeH, map_mul, FreeAlgebra.lift_ι_apply,
      val, evalGen, ← Matrix.diagonal_smul, ← Matrix.diagonal_one,
      Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_add, Matrix.diagonal_mul_diagonal]
    exact congrArg _ (funext fun p => mul_comm _ _)
  · simp only [Fin.eq_zero i, Fin.eq_zero j, hc, freeK, freeX, map_mul, map_smul,
      FreeAlgebra.lift_ι_apply, val, evalGen, qPow_two]
    rcases Int.units_eq_one_or s with rfl | rfl
    all_goals simp only [if_true, show (-1 : ℤˣ) ≠ 1 by decide, if_false, raising, lowering, mul_add,
      add_mul, smul_add, smul_mul_assoc, mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one,
      one_mul]
    all_goals ext ⟨a, b⟩ ⟨c, d⟩
    all_goals fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [Matrix.vecMul_diagonal, Units.val_inv_eq_inv_val] <;> ring
  · have hz : FreeAlgebra.lift ℂ val (freeH i r * freeH j t - freeH j t * freeH i r) = 0 := by
      simp only [Fin.eq_zero i, Fin.eq_zero j, freeH, map_sub, map_mul, FreeAlgebra.lift_ι_apply,
        val, evalGen, ← Matrix.diagonal_smul, ← Matrix.diagonal_one,
        Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_add, Matrix.diagonal_mul_diagonal]
      rw [sub_eq_zero]
      exact congrArg _ (funext fun p => mul_comm _ _)
    rw [hz]
    split <;> simp [lift_freeCPow]
  · have hq2 : qInt two ((r : ℤ) * 2) =
        qInt two r * (((two ^ (r : ℤ) : ℂˣ) : ℂ) + ((two ^ (-(r : ℤ)) : ℂˣ) : ℂ)) := by
      apply mul_left_cancel₀ (show (two : ℂ) - (two⁻¹ : ℂˣ) ≠ 0 by simpa [qPow_two] using two_sub_inv)
      rw [← mul_assoc, sub_inv_mul_qInt, sub_inv_mul_qInt, mul_two, zpow_add, neg_add, zpow_add]
      simp only [Units.val_mul]
      ring
    have hw := weight_currents ((two ^ (r : ℤ) : ℂˣ) : ℂ) ((two ^ (-(r : ℤ)) : ℂˣ) : ℂ)
      ((3 : ℂ) ^ (r : ℤ)) ((3 : ℂ) ^ l)
    have hH : FreeAlgebra.lift ℂ val (freeH 0 r) = (((r : ℤ) : ℂ)⁻¹ * qInt two r) •
        ((3 : ℂ) ^ (r : ℤ) • (weightMat ((two ^ (r : ℤ) : ℂˣ) : ℂ) ((two ^ (-(r : ℤ)) : ℂˣ) : ℂ)
            ⊗ₖ 1) +
          1 ⊗ₖ weightMat ((two ^ (r : ℤ) : ℂˣ) : ℂ) ((two ^ (-(r : ℤ)) : ℂˣ) : ℂ)) := by
      simp only [freeH, FreeAlgebra.lift_ι_apply, val, evalGen, qPow_two, Matrix.smul_kronecker,
        Matrix.kronecker_smul, smul_add, smul_smul, one_zpow, Units.val_one, mul_one,
        Units.val_zpow_eq_zpow_val, Units.val_mk0]
    simp only [Fin.eq_zero i, Fin.eq_zero j, hc, freeX, map_sub, map_mul, map_smul, lift_freeCPow,
      one_mul, hH, FreeAlgebra.lift_ι_apply, val, qPow_two, hq2, smul_mul_assoc, mul_smul_comm,
      ← smul_sub, zpow_add₀ (three_ne_zero : (3 : ℂ) ≠ 0)]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [if_true, hw.1, smul_smul]
      congr 1
      simp
      ring
    · simp only [show (-1 : ℤˣ) ≠ 1 by decide, if_false, hw.2, smul_smul, ← neg_smul]
      congr 1
      simp
      ring
  · rcases Int.units_eq_one_or s with rfl | rfl
    · simpa [Fin.eq_zero i, Fin.eq_zero j, hc, freeX, val, qPow_two, zpow_add₀,
        mul_comm _ (3 : ℂ), show (2 : ℂ) ^ 2 = 4 by norm_num]
        using (exchange ((3 : ℂ) ^ r) ((3 : ℂ) ^ l)).1
    · simpa [Fin.eq_zero i, Fin.eq_zero j, hc, freeX, val, qPow_two, zpow_add₀,
        mul_comm _ (3 : ℂ), show ((2 : ℂ) ^ 2)⁻¹ = 4⁻¹ by norm_num]
        using (exchange ((3 : ℂ) ^ r) ((3 : ℂ) ^ l)).2
  · rw [map_smul, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, lift_freeCPow,
      lift_freeCPow, one_mul, one_mul, Fin.eq_zero i, qPow_two]
    simp only [freeX, FreeAlgebra.lift_ι_apply, val, if_true, show (-1 : ℤˣ) ≠ 1 by decide,
      if_false, raising_lowering, ← zpow_add₀ (three_ne_zero : (3 : ℂ) ≠ 0)]
    rw [← phi_sub]
    norm_num [Units.val_inv_eq_inv_val]
  · exact absurd (Subsingleton.elim i j) hij
  · exact absurd (Subsingleton.elim i j) hij

/-- The tensor product as an algebra map into matrices. -/
def hom : QuantumAffine CartanDatum.slTwo two →ₐ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  lift val val_rel

end EvalTensor

end QuantumGroup.QuantumAffine

end
