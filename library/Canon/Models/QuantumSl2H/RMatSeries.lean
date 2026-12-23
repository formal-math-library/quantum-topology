import Canon.Models.QuantumSl2H.Completed
import Canon.Models.QuantumSl2H.Deform
import Canon.Models.QuantumSl2H.RTrunc


noncomputable section

open PowerSeries

namespace UhSl2

namespace RMatTwo


theorem expQ_eq (c : ℚ) : expQ c = rescale c (exp ℚ) := by
  ext n
  simp [expQ, coeff_rescale, coeff_exp, div_eq_mul_inv]

theorem expQ_mul_expQ (a b : ℚ) : expQ a * expQ b = expQ (a + b) := by
  rw [expQ_eq, expQ_eq, expQ_eq, exp_mul_exp_eq_exp_add]

theorem expQ_zero : expQ 0 = 1 := by
  ext n
  rcases n with _ | n <;> simp [expQ, coeff_one]

theorem coeff_zero_expQ (c : ℚ) : coeff 0 (expQ c) = 1 := by simp [expQ]

theorem coeff_one_expQ (c : ℚ) : coeff 1 (expQ c) = c := by simp [expQ]

theorem expQ_pow (c : ℚ) (n : ℕ) : expQ c ^ n = expQ (n * c) := by
  induction n with
  | zero => simp [expQ_zero]
  | succ n ih => rw [pow_succ, ih, expQ_mul_expQ]; push_cast; ring_nf

theorem vDiff_ne_zero : vDiff ≠ 0 := by
  intro h
  have := congrArg (coeff 1) h
  simp [vDiff, coeff_one_expQ] at this
  norm_num at this

theorem constantCoeff_divX_vDiff : constantCoeff (divX vDiff) ≠ 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Deform.coeff_zero_divX_vDiff]
  norm_num

theorem qInt_mul_vDiff (n : ℤ) : qInt n * vDiff = expQ (n / 8) - expQ (-n / 8) := by
  have hv := Deform.X_mul_divX vDiff Deform.coeff_zero_vDiff
  have hA : coeff 0 (expQ ((n : ℚ) / 8) - expQ (-(n : ℚ) / 8)) = 0 := by
    rw [map_sub, coeff_zero_expQ, coeff_zero_expQ, sub_self]
  rw [qInt]
  calc divX (expQ ((n : ℚ) / 8) - expQ (-(n : ℚ) / 8)) * (divX vDiff)⁻¹ * vDiff
      = divX (expQ ((n : ℚ) / 8) - expQ (-(n : ℚ) / 8)) * (divX vDiff)⁻¹ * (X * divX vDiff) := by
        rw [hv]
    _ = X * divX (expQ ((n : ℚ) / 8) - expQ (-(n : ℚ) / 8)) *
        ((divX vDiff)⁻¹ * divX vDiff) := by ring
    _ = _ := by
      rw [PowerSeries.inv_mul_cancel _ constantCoeff_divX_vDiff, mul_one, Deform.X_mul_divX _ hA]

theorem qInt_zero : qInt 0 = 0 := by
  have := qInt_mul_vDiff 0
  simp only [Int.cast_zero, zero_div, neg_zero, sub_self] at this
  exact (mul_eq_zero.1 this).resolve_right vDiff_ne_zero

theorem qInt_add (i j : ℕ) :
    qInt ((i + j : ℕ) : ℤ) = expQ (i / 8) * qInt j + expQ (-j / 8) * qInt i := by
  refine mul_right_cancel₀ vDiff_ne_zero ?_
  rw [add_mul, mul_assoc, mul_assoc, qInt_mul_vDiff, qInt_mul_vDiff, qInt_mul_vDiff, mul_sub,
    mul_sub, expQ_mul_expQ, expQ_mul_expQ, expQ_mul_expQ, expQ_mul_expQ]
  push_cast
  ring_nf

theorem constantCoeff_qInt (n : ℤ) : constantCoeff (qInt n) = n := by
  have h1 : constantCoeff (divX (expQ (n / 8) - expQ (-n / 8))) = n / 4 := by
    rw [← coeff_zero_eq_constantCoeff_apply, divX, coeff_mk, map_sub, coeff_one_expQ,
      coeff_one_expQ]
    ring
  rw [qInt, map_mul, h1, constantCoeff_inv, ← coeff_zero_eq_constantCoeff_apply,
    Deform.coeff_zero_divX_vDiff]
  ring

theorem qInt_inv_mul (n : ℕ) : (qInt ((n + 1 : ℕ) : ℤ))⁻¹ * qInt ((n + 1 : ℕ) : ℤ) = 1 :=
  PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_qInt]; positivity)

theorem thetaCoeff_zero : thetaCoeff 0 = 1 := by
  simp [thetaCoeff, qFact, expQ_zero]

theorem thetaCoeff_succ (n : ℕ) :
    thetaCoeff (n + 1) * qInt ((n + 1 : ℕ) : ℤ) = expQ (n / 8) * vDiff * thetaCoeff n := by
  have hc : ((n + 1).choose 2 : ℚ) / 8 = (n.choose 2 : ℚ) / 8 + n / 8 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    ring
  have hq : qFact (n + 1) = qFact n * qInt ((n + 1 : ℕ) : ℤ) := by
    rw [qFact, Finset.prod_range_succ]
    push_cast
    rfl
  rw [thetaCoeff, thetaCoeff, hc, ← expQ_mul_expQ, hq, PowerSeries.mul_inv_rev, pow_succ]
  calc _ = expQ (n.choose 2 / 8) * expQ (n / 8) * (vDiff ^ n * vDiff) * (qFact n)⁻¹ *
        ((qInt ((n + 1 : ℕ) : ℤ))⁻¹ * qInt ((n + 1 : ℕ) : ℤ)) := by ring
    _ = _ := by rw [qInt_inv_mul, mul_one]; ring


variable {B : Type*} [Ring B] [Algebra ℚ B]

abbrev sc : ℚ⟦X⟧ →+* B⟦X⟧ := PowerSeries.map (algebraMap ℚ B)

theorem sc_comm (c : ℚ⟦X⟧) (z : B⟦X⟧) : sc c * z = z * sc c :=
  (Completed.map_algebraMap_commute c z).eq

def Cong (N : ℕ) (x y : B⟦X⟧) : Prop := ∀ k < N, coeff k x = coeff k y

theorem Cong.refl (N : ℕ) (x : B⟦X⟧) : Cong N x x := fun _ _ => rfl

theorem Cong.symm {N : ℕ} {x y : B⟦X⟧} (h : Cong N x y) : Cong N y x :=
  fun k hk => (h k hk).symm

theorem Cong.trans {N : ℕ} {x y z : B⟦X⟧} (h : Cong N x y) (h' : Cong N y z) : Cong N x z :=
  fun k hk => (h k hk).trans (h' k hk)

theorem Cong.mul {N : ℕ} {x x' y y' : B⟦X⟧} (hx : Cong N x x') (hy : Cong N y y') :
    Cong N (x * y) (x' * y') := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [hx p.1 (by omega), hy p.2 (by omega)]

theorem Cong.of_eq {N : ℕ} {x y : B⟦X⟧} (h : x = y) : Cong N x y := h ▸ Cong.refl N x

theorem Cong.mono {N M : ℕ} {x y : B⟦X⟧} (h : Cong N x y) (hM : M ≤ N) : Cong M x y :=
  fun k hk => h k (by omega)

theorem eq_of_cong {x y : B⟦X⟧} (h : ∀ N, Cong (N + 1) x y) : x = y :=
  ext fun k => h k k (Nat.lt_succ_self k)

def lowZero (n : ℕ) : AddSubgroup B⟦X⟧ where
  carrier := {z | ∀ k < n, coeff k z = 0}
  add_mem' ha hb k hk := by rw [map_add, ha k hk, hb k hk, add_zero]
  zero_mem' k _ := by rw [map_zero]
  neg_mem' ha k hk := by rw [map_neg, ha k hk, neg_zero]

theorem cong_of_sub_mem {n : ℕ} {x y : B⟦X⟧} (h : x - y ∈ lowZero n) : Cong n x y :=
  fun k hk => sub_eq_zero.1 (by rw [← map_sub]; exact h k hk)

theorem sc_mul_mem {c : ℚ⟦X⟧} {n : ℕ} (hc : (X : ℚ⟦X⟧) ^ n ∣ c) (z : B⟦X⟧) :
    sc c * z ∈ lowZero (B := B) n := by
  obtain ⟨d, rfl⟩ := hc
  intro k hk
  have e : (sc (X ^ n * d) : B⟦X⟧) = X ^ n * sc d := by simp
  rw [e, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]


def trunc (γ : ℕ → ℚ⟦X⟧) (w : B⟦X⟧) (N : ℕ) : B⟦X⟧ :=
  ∑ m ∈ Finset.range (N + 1), sc (γ m) * w ^ m

def gsum (γ : ℕ → ℚ⟦X⟧) (w : B⟦X⟧) : B⟦X⟧ := mk fun n => coeff n (trunc γ w n)

variable {γ : ℕ → ℚ⟦X⟧}

theorem coeff_trunc_le (hγ : ∀ m, (X : ℚ⟦X⟧) ^ m ∣ γ m) (w : B⟦X⟧) {k N N' : ℕ}
    (hk : k ≤ N) (hN : N ≤ N') : coeff k (trunc γ w N') = coeff k (trunc γ w N) := by
  rw [trunc, trunc, ← Finset.sum_range_add_sum_Ico _ (by omega : N + 1 ≤ N' + 1), map_add,
    add_eq_left, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_Ico] at hm
  exact sc_mul_mem (hγ m) _ k (by omega)

theorem gsum_cong (hγ : ∀ m, (X : ℚ⟦X⟧) ^ m ∣ γ m) (w : B⟦X⟧) (N : ℕ) :
    Cong (N + 1) (gsum γ w) (trunc γ w N) := fun k hk => by
  rw [gsum, coeff_mk, coeff_trunc_le hγ w le_rfl (by omega : k ≤ N)]

theorem gsum_eq_of (hγ : ∀ m, (X : ℚ⟦X⟧) ^ m ∣ γ m) {w z : B⟦X⟧}
    (h : ∀ N, Cong (N + 1) (trunc γ w N) z) : gsum γ w = z :=
  eq_of_cong fun N => (gsum_cong hγ w N).trans (h N)

theorem pow_mul_of_mul {w w' Z : B⟦X⟧} (h : w * Z = Z * w') (m : ℕ) :
    w ^ m * Z = Z * w' ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ]

theorem trunc_mul_of_mul {w w' Z : B⟦X⟧} (h : w * Z = Z * w') (N : ℕ) :
    trunc γ w N * Z = Z * trunc γ w' N := by
  rw [trunc, trunc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_assoc, pow_mul_of_mul h, ← mul_assoc, sc_comm, mul_assoc]

theorem gsum_mul_of_mul (hγ : ∀ m, (X : ℚ⟦X⟧) ^ m ∣ γ m) {w w' Z : B⟦X⟧}
    (h : w * Z = Z * w') : gsum γ w * Z = Z * gsum γ w' :=
  eq_of_cong fun N => (((gsum_cong hγ w N).mul (Cong.refl _ Z)).trans
    (Cong.of_eq (trunc_mul_of_mul h N))).trans ((Cong.refl _ Z).mul (gsum_cong hγ w' N).symm)

theorem map_gsum {B' : Type*} [Ring B'] [Algebra ℚ B'] (f : B →ₐ[ℚ] B') (w : B⟦X⟧) :
    PowerSeries.map f.toRingHom (gsum γ w) = gsum γ (PowerSeries.map f.toRingHom w) := by
  have hs : ∀ c : ℚ⟦X⟧, PowerSeries.map f.toRingHom (sc c) = sc c := fun c => by
    ext n; simp
  ext n
  rw [coeff_map, gsum, gsum, coeff_mk, coeff_mk, ← coeff_map, trunc, trunc, map_sum]
  simp only [map_mul, map_pow, hs]

theorem gsum_add (hγ : ∀ m, (X : ℚ⟦X⟧) ^ m ∣ γ m) (a b : B⟦X⟧)
    (hab : ∀ m, sc (γ m) * (a + b) ^ m = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      sc (γ p.1 * γ p.2) * (a ^ p.1 * b ^ p.2)) :
    gsum γ (a + b) = gsum γ a * gsum γ b := by
  refine eq_of_cong fun N => ((gsum_cong hγ _ N).trans ?_).trans
    ((gsum_cong hγ a N).mul (gsum_cong hγ b N)).symm
  have e1 : trunc γ a N * trunc γ b N = ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      sc (γ i * γ j) * (a ^ i * b ^ j) := by
    rw [trunc, trunc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_assoc, ← mul_assoc (a ^ i), ← sc_comm, mul_assoc, mul_assoc]
  have e2 : trunc γ (a + b) N =
      ∑ m ∈ Finset.range (N + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      sc (γ p.1 * γ p.2) * (a ^ p.1 * b ^ p.2) := by
    rw [trunc]
    exact Finset.sum_congr rfl fun m _ => hab m
  rw [e1, e2]
  refine (cong_of_sub_mem (Completed.sum_sq_sub_sum_antidiagonal_mem (lowZero (N + 1))
    (fun i j => sc (γ i * γ j) * (a ^ i * b ^ j)) (N + 1) fun i j hij => ?_)).symm
  refine sc_mul_mem ((pow_dvd_pow X hij).trans ?_) _
  rw [pow_add]
  exact mul_dvd_mul (hγ i) (hγ j)


def expCoeff (s : ℚ) (m : ℕ) : ℚ⟦X⟧ := X ^ m * C (s ^ m / m.factorial)

theorem X_pow_dvd_expCoeff (s : ℚ) (m : ℕ) : (X : ℚ⟦X⟧) ^ m ∣ expCoeff s m :=
  dvd_mul_right _ _

theorem gsum_exp_add (s : ℚ) {a b : B⟦X⟧} (hab : Commute a b) :
    gsum (expCoeff s) (a + b) = gsum (expCoeff s) a * gsum (expCoeff s) b := by
  refine gsum_add (X_pow_dvd_expCoeff s) a b fun m => ?_
  rw [hab.add_pow', Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast sc, ← map_mul]
  congr 2
  rw [expCoeff, expCoeff, expCoeff, ← hp, pow_add]
  have h1 : (p.1.factorial : ℚ) ≠ 0 := by positivity
  have h2 : (p.2.factorial : ℚ) ≠ 0 := by positivity
  have hc0 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p.1 p.2)
  rw [Nat.add_sub_cancel_left] at hc0
  have hc : ((p.1 + p.2).choose p.1 : ℚ) * p.1.factorial * p.2.factorial =
      (p.1 + p.2).factorial := by exact_mod_cast hc0
  have h3 : ((p.1 + p.2).choose p.1 : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right p.1 p.2)).ne'
  have hs : (s ^ (p.1 + p.2) / (p.1 + p.2).factorial : ℚ) * ((p.1 + p.2).choose p.1 : ℚ) =
      s ^ p.1 / p.1.factorial * (s ^ p.2 / p.2.factorial) := by
    rw [← hc, pow_add]
    field_simp
  rw [← map_natCast (C (R := ℚ)), mul_comm (X ^ p.1 * X ^ p.2 * _), mul_comm, mul_assoc,
    ← map_mul, hs, map_mul]
  ring

theorem gsum_exp_smul (s r : ℚ) (z : B⟦X⟧) :
    gsum (expCoeff s) (sc (C r) * z) = gsum (expCoeff (s * r)) z := by
  have ht : ∀ N, trunc (expCoeff s) (sc (C r) * z) N = trunc (expCoeff (s * r)) z N := by
    intro N
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [(show Commute (sc (C r)) z from sc_comm _ _).mul_pow, ← mul_assoc, ← map_pow,
      ← map_mul, expCoeff, expCoeff, ← map_pow, mul_assoc, ← map_mul, mul_pow]
    congr 4
    ring
  simp only [gsum, ht]


abbrev qexp (w : B⟦X⟧) : B⟦X⟧ := gsum thetaCoeff w

theorem pow_mul_of_qcomm {a b : B⟦X⟧} (h : b * a = sc (expQ (-1 / 4)) * (a * b)) (l : ℕ) :
    b ^ l * a = sc (expQ (-l / 4)) * (a * b ^ l) := by
  induction l with
  | zero => simp [expQ_zero]
  | succ l ih =>
    calc b ^ (l + 1) * a = sc (expQ (-1 / 4)) * ((b ^ l * a) * b) := by
          rw [pow_succ, mul_assoc, h, ← mul_assoc, ← sc_comm, mul_assoc, ← mul_assoc (b ^ l)]
      _ = _ := by
          rw [ih, mul_assoc (sc _), ← mul_assoc, ← map_mul, expQ_mul_expQ, mul_assoc a,
            ← pow_succ]
          congr 3
          push_cast
          ring

theorem sc_cancel (n : ℕ) {x y : B⟦X⟧} (h : sc (qInt ((n + 1 : ℕ) : ℤ)) * x =
    sc (qInt ((n + 1 : ℕ) : ℤ)) * y) : x = y := by
  have := congrArg (sc (qInt ((n + 1 : ℕ) : ℤ))⁻¹ * ·) h
  simpa only [← mul_assoc, ← map_mul, qInt_inv_mul, map_one, one_mul] using this

theorem theta_binom {a b : B⟦X⟧} (h : b * a = sc (expQ (-1 / 4)) * (a * b)) (n : ℕ) :
    sc (thetaCoeff n) * (a + b) ^ n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      sc (thetaCoeff p.1 * thetaCoeff p.2) * (a ^ p.1 * b ^ p.2) := by
  induction n with
  | zero => simp [thetaCoeff_zero]
  | succ n ih =>
    refine sc_cancel n ?_
    have hL : sc (qInt ((n + 1 : ℕ) : ℤ)) * (sc (thetaCoeff (n + 1)) * (a + b) ^ (n + 1)) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          sc (expQ (n / 8) * vDiff * (thetaCoeff p.1 * thetaCoeff p.2)) *
            (a ^ p.1 * b ^ (p.2 + 1)) +
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          sc (expQ (n / 8) * vDiff * (thetaCoeff p.1 * thetaCoeff p.2) * expQ (-p.2 / 4)) *
            (a ^ (p.1 + 1) * b ^ p.2) := by
      rw [← mul_assoc, ← map_mul, mul_comm (qInt _), thetaCoeff_succ, map_mul, mul_assoc,
        pow_succ, ← mul_assoc (sc (thetaCoeff n)), ih, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hb := pow_mul_of_qcomm h p.2
      have hc : a ^ p.1 * (sc (expQ (-(p.2 : ℚ) / 4)) * (a * b ^ p.2)) =
          sc (expQ (-(p.2 : ℚ) / 4)) * (a ^ p.1 * (a * b ^ p.2)) := by
        rw [← mul_assoc, ← sc_comm, mul_assoc]
      simp only [map_mul, pow_succ, mul_add, mul_assoc, hb, hc]
      rw [add_comm]
    have hs : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        sc (qInt ((n + 1 : ℕ) : ℤ)) * (sc (thetaCoeff p.1 * thetaCoeff p.2) *
          (a ^ p.1 * b ^ p.2)) =
        sc (expQ (p.1 / 8) * qInt (p.2 : ℤ) * (thetaCoeff p.1 * thetaCoeff p.2)) *
          (a ^ p.1 * b ^ p.2) +
        sc (expQ (-p.2 / 8) * qInt (p.1 : ℤ) * (thetaCoeff p.1 * thetaCoeff p.2)) *
          (a ^ p.1 * b ^ p.2) := by
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [← hp, qInt_add, ← mul_assoc, ← map_mul, ← add_mul, ← map_add, add_mul]
    rw [hL, Finset.mul_sum, Finset.sum_congr rfl hs, Finset.sum_add_distrib,
      Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_zero, qInt_zero, mul_zero, zero_mul, map_zero, zero_add]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      congr 2
      have e := thetaCoeff_succ p.2
      have e2 : expQ ((n : ℚ) / 8) = expQ ((p.1 : ℚ) / 8) * expQ ((p.2 : ℚ) / 8) := by
        rw [expQ_mul_expQ, ← hp]; push_cast; ring_nf
      rw [e2]
      linear_combination (-(expQ ((p.1 : ℚ) / 8) * thetaCoeff p.1)) * e
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      congr 2
      have e := thetaCoeff_succ p.1
      have e2 : expQ ((n : ℚ) / 8) * expQ (-(p.2 : ℚ) / 4) =
          expQ (-(p.2 : ℚ) / 8) * expQ ((p.1 : ℚ) / 8) := by
        rw [expQ_mul_expQ, expQ_mul_expQ, ← hp]; push_cast; ring_nf
      linear_combination (vDiff * thetaCoeff p.1 * thetaCoeff p.2) * e2 -
        (expQ (-(p.2 : ℚ) / 8) * thetaCoeff p.2) * e

theorem qexp_add {a b : B⟦X⟧} (h : b * a = sc (expQ (-1 / 4)) * (a * b)) :
    qexp (a + b) = qexp a * qexp b :=
  gsum_add X_pow_dvd_thetaCoeff a b (theta_binom h)

theorem gsum_exp_one (t : ℚ) : gsum (expCoeff t) (1 : B⟦X⟧) = sc (expQ t) := by
  ext n
  rw [gsum, coeff_mk, trunc, map_sum, Finset.sum_eq_single n]
  · rw [one_pow, mul_one, expCoeff, coeff_map, coeff_map, coeff_X_pow_mul', if_pos le_rfl,
      Nat.sub_self, coeff_zero_C, expQ, coeff_mk]
  · intro m _ hmn
    rw [one_pow, mul_one, expCoeff, coeff_map, coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_C, if_neg (by omega), map_zero]
    · exact map_zero _
  · simp

theorem map_commute {C₁ C₂ : Type*} [Ring C₁] [Ring C₂] (f : C₁ →+* B) (g : C₂ →+* B)
    (h : ∀ a b, Commute (f a) (g b)) (x : C₁⟦X⟧) (y : C₂⟦X⟧) :
    Commute (PowerSeries.map f x) (PowerSeries.map g y) := by
  change _ = _
  ext n
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [coeff_map, Prod.fst_swap, Prod.snd_swap]
  exact (h _ _).eq

end RMatTwo

end UhSl2
