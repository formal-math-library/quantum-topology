/-
Formal logarithmic derivatives of power series in several variables, graded by total degree.
-/
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Data.Finsupp.Weight

/-!
# Euler operator and logarithmic derivative

For formal power series in several variables, `QuiverSeries.euler` multiplies the coefficient at
`d` by the total degree of `d`, and `QuiverSeries.logDeriv F` is `euler F / F` for a series with
constant term one. The ideal `QuiverSeries.tail n` consists of the series without terms of degree
below `n`; it serves for inductions on the degree.
-/

noncomputable section

namespace QuiverSeries

open MvPowerSeries Finset

variable {σ A B : Type*} [CommRing A] [CommRing B]

/-- The series without terms of total degree below `n`. -/
def tail (n : ℕ) : Ideal (MvPowerSeries σ A) where
  carrier := {F | ∀ d : σ →₀ ℕ, d.degree < n → coeff d F = 0}
  add_mem' {F G} hF hG d hd := by simp [hF d hd, hG d hd]
  zero_mem' d _ := by simp
  smul_mem' G F hF d hd := by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' : x.1 + x.2 = d := mem_antidiagonal.mp hx
    have : x.2.degree < n := by
      have := congrArg Finsupp.degree hx'
      rw [map_add] at this
      omega
    rw [hF _ this, mul_zero]

/-- Every series lies in the zeroth tail ideal. -/
theorem mem_tail_zero (F : MvPowerSeries σ A) : F ∈ tail 0 := fun d hd => by simp at hd

/-- A series lying in all tail ideals vanishes. -/
theorem eq_of_forall_sub_mem_tail {F G : MvPowerSeries σ A} (h : ∀ n, F - G ∈ tail n) : F = G := by
  ext d
  have := h (d.degree + 1) d (by omega)
  rwa [map_sub, sub_eq_zero] at this

/-- The constant term vanishes exactly on the first tail ideal. -/
theorem mem_tail_one {F : MvPowerSeries σ A} : F ∈ tail 1 ↔ constantCoeff F = 0 := by
  constructor
  · intro h
    simpa using h 0 (by simp)
  · intro h d hd
    have : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    subst this
    simpa using h

/-- Tail degrees add under multiplication. -/
theorem mul_mem_tail {m n : ℕ} {F G : MvPowerSeries σ A} (hF : F ∈ tail m) (hG : G ∈ tail n) :
    F * G ∈ tail (m + n) := by
  classical
  intro d hd
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x.1 + x.2 = d := mem_antidiagonal.mp hx
  have hd' := congrArg Finsupp.degree hx'
  rw [map_add] at hd'
  rcases lt_or_ge x.1.degree m with h | h
  · rw [hF _ h, zero_mul]
  · rw [hG _ (by omega), mul_zero]

/-- A variable lies in the first tail ideal. -/
theorem X_mem_tail (i : σ) : (X i : MvPowerSeries σ A) ∈ tail 1 :=
  mem_tail_one.mpr (constantCoeff_X i)

/-- Powers of a series without constant term lie in high tail ideals. -/
theorem pow_mem_tail {F : MvPowerSeries σ A} (hF : constantCoeff F = 0) (n : ℕ) :
    F ^ n ∈ tail n := by
  induction n with
  | zero => exact mem_tail_zero _
  | succ n ih => rw [pow_succ]; exact mul_mem_tail ih (mem_tail_one.mpr hF)

/-- Rescaling preserves tail ideals. -/
theorem rescale_mem_tail (a : σ → A) {n : ℕ} {F : MvPowerSeries σ A} (hF : F ∈ tail n) :
    rescale a F ∈ tail n := fun d hd => by rw [coeff_rescale, hF d hd, mul_zero]

/-- The Euler operator: the coefficient at `d` times the total degree of `d`. -/
def euler : MvPowerSeries σ A →ₗ[A] MvPowerSeries σ A where
  toFun F := fun d => (d.degree : A) * coeff d F
  map_add' F G := funext fun d => by
    change (d.degree : A) * coeff d (F + G) = _
    rw [map_add, mul_add]; rfl
  map_smul' r F := funext fun d => by
    change (d.degree : A) * coeff d (r • F) = _
    rw [coeff_smul, mul_left_comm]; rfl

/-- Coefficients of the Euler operator. -/
@[simp] theorem coeff_euler (F : MvPowerSeries σ A) (d : σ →₀ ℕ) :
    coeff d (euler F) = (d.degree : A) * coeff d F := rfl

/-- Leibniz rule for the Euler operator. -/
theorem euler_mul (F G : MvPowerSeries σ A) : euler (F * G) = euler F * G + F * euler G := by
  classical
  ext d
  simp only [coeff_euler, map_add, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x.1 + x.2 = d := mem_antidiagonal.mp hx
  rw [← hx', map_add]
  push_cast
  ring

/-- Constants are killed by the Euler operator. -/
theorem euler_C (r : A) : euler (C r : MvPowerSeries σ A) = 0 := by
  classical
  ext d
  rw [coeff_euler, coeff_C]
  split_ifs with h <;> simp [h]

/-- The Euler operator kills one. -/
theorem euler_one : euler (1 : MvPowerSeries σ A) = 0 := by
  rw [← map_one (C (σ := σ) (R := A)), euler_C]

/-- The Euler operator has image without constant term. -/
theorem constantCoeff_euler (F : MvPowerSeries σ A) : constantCoeff (euler F) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_euler]; simp

/-- The Euler operator preserves tail ideals. -/
theorem euler_mem_tail {n : ℕ} {F : MvPowerSeries σ A} (hF : F ∈ tail n) : euler F ∈ tail n :=
  fun d hd => by rw [coeff_euler, hF d hd, mul_zero]

/-- Derivative of a power: the power rule. -/
theorem euler_pow (F : MvPowerSeries σ A) (n : ℕ) :
    euler (F ^ (n + 1)) = ((n + 1 : ℕ) : MvPowerSeries σ A) * (F ^ n * euler F) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ F (n + 1), euler_mul, ih]
    push_cast
    ring

/-- The Euler operator commutes with changing coefficients. -/
theorem euler_map (f : A →+* B) (F : MvPowerSeries σ A) :
    euler (map f F) = map f (euler F) := by
  ext d; simp

/-- The Euler operator commutes with rescaling of the variables. -/
theorem euler_rescale (a : σ → A) (F : MvPowerSeries σ A) :
    euler (rescale a F) = rescale a (euler F) := by
  ext d; simp [coeff_rescale]; ring

/-- The Euler operator picks up the exponent under expansion. -/
theorem euler_expand (k : ℕ) (hk : k ≠ 0) (F : MvPowerSeries σ A) :
    euler (expand k hk F) = (k : MvPowerSeries σ A) * expand k hk (euler F) := by
  classical
  ext d
  rw [← map_natCast (C (σ := σ) (R := A)), coeff_euler, coeff_C_mul]
  by_cases h : ∀ i, k ∣ d i
  · obtain ⟨m, rfl⟩ : ∃ m, k • m = d := ⟨d.mapRange (fun a => a / k) (by simp),
      by ext i; simp [Nat.mul_div_cancel' (h i)]⟩
    rw [coeff_expand_smul, coeff_expand_smul, coeff_euler, map_nsmul]
    simp [mul_assoc]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [coeff_expand_of_not_dvd _ _ _ hi, coeff_expand_of_not_dvd _ _ _ hi]
    simp

/-- The inverse of a series with constant term one. -/
def inv1 (F : MvPowerSeries σ A) : MvPowerSeries σ A := invOfUnit F 1

/-- A series with constant term one times its inverse. -/
theorem mul_inv1 {F : MvPowerSeries σ A} (hF : constantCoeff F = 1) : F * inv1 F = 1 :=
  mul_invOfUnit F 1 (by simpa using hF)

/-- The logarithmic derivative `euler F / F` of a series with constant term one. -/
def logDeriv (F : MvPowerSeries σ A) : MvPowerSeries σ A := euler F * inv1 F

/-- The defining equation of the logarithmic derivative. -/
theorem logDeriv_mul_self {F : MvPowerSeries σ A} (hF : constantCoeff F = 1) :
    logDeriv F * F = euler F := by
  rw [logDeriv, mul_assoc, mul_comm (inv1 F), mul_inv1 hF, mul_one]

/-- Uniqueness of the logarithmic derivative. -/
theorem logDeriv_eq_of_mul {F G : MvPowerSeries σ A} (hF : constantCoeff F = 1)
    (h : G * F = euler F) : logDeriv F = G := by
  rw [logDeriv, ← h, mul_assoc, mul_inv1 hF, mul_one]

/-- The logarithmic derivative of one vanishes. -/
theorem logDeriv_one : logDeriv (1 : MvPowerSeries σ A) = 0 := by simp [logDeriv, euler_one]

/-- The logarithmic derivative turns products into sums. -/
theorem logDeriv_mul {F G : MvPowerSeries σ A} (hF : constantCoeff F = 1)
    (hG : constantCoeff G = 1) : logDeriv (F * G) = logDeriv F + logDeriv G := by
  refine logDeriv_eq_of_mul (by simp [hF, hG]) ?_
  rw [euler_mul, ← logDeriv_mul_self hF, ← logDeriv_mul_self hG]
  ring

/-- The logarithmic derivative of a power. -/
theorem logDeriv_pow {F : MvPowerSeries σ A} (hF : constantCoeff F = 1) (n : ℕ) :
    logDeriv (F ^ n) = n • logDeriv F := by
  induction n with
  | zero => simp [logDeriv_one]
  | succ n ih => rw [pow_succ, logDeriv_mul (by simp [hF]) hF, ih, succ_nsmul]

/-- The logarithmic derivative commutes with changing coefficients. -/
theorem logDeriv_map (f : A →+* B) {F : MvPowerSeries σ A} (hF : constantCoeff F = 1) :
    logDeriv (map f F) = map f (logDeriv F) :=
  logDeriv_eq_of_mul (by simp [hF]) (by rw [← map_mul, logDeriv_mul_self hF, euler_map])

/-- The constant term is unchanged by rescaling. -/
theorem constantCoeff_rescale (a : σ → A) (F : MvPowerSeries σ A) :
    constantCoeff (rescale a F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp

/-- The logarithmic derivative commutes with rescaling. -/
theorem logDeriv_rescale (a : σ → A) {F : MvPowerSeries σ A} (hF : constantCoeff F = 1) :
    logDeriv (rescale a F) = rescale a (logDeriv F) :=
  logDeriv_eq_of_mul (by rw [constantCoeff_rescale, hF])
    (by rw [← map_mul, logDeriv_mul_self hF, euler_rescale])

/-- The logarithmic derivative picks up the exponent under expansion. -/
theorem logDeriv_expand (k : ℕ) (hk : k ≠ 0) {F : MvPowerSeries σ A} (hF : constantCoeff F = 1) :
    logDeriv (expand k hk F) = (k : MvPowerSeries σ A) * expand k hk (logDeriv F) :=
  logDeriv_eq_of_mul (by simp [hF])
    (by rw [mul_assoc, ← map_mul, logDeriv_mul_self hF, euler_expand])

end QuiverSeries
