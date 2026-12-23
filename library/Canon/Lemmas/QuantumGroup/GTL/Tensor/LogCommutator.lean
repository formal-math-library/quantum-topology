/-
The commutators of the logarithm of an exchanging series with a current.
-/
import Canon.Lemmas.QuantumGroup.GTL.LogCoeff
import Canon.Lemmas.QuantumGroup.GTL.Representation
import Canon.QuantumGroup.Yangian.CommutativeRMatrix
import Canon.Lemmas.QuantumGroup.GTL.Sequence
import Mathlib.Algebra.Ring.GeomSum

/-!
# The logarithm of `1 + ħ ∑ ξ_r u^(-r-1)` and the currents

If the sequence `ξ` exchanges with the sequence `x` with shift `a`, the coefficient of `u^(-p-1)`
in `log (1 + ħ ∑ ξ_r u^(-r-1))` acts on the values `x(f)` by multiplication of `f` with
`((X + a)^(p+1) - (X - a)^(p+1)) / (p+1)`.  For the Yangian these coefficients are the operators
`Yangian.xiLogOp`.
-/

noncomputable section

open Polynomial Finset

namespace QuantumGroup.GTL

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The coefficients of the series `1 + ħ ∑ ξ_r t^(r+1)`. -/
def unitSeries (ħ : ℂ) (ξ : ℕ → A) (n : ℕ) : A :=
  if n = 0 then 1 else ħ • ξ (n - 1)

/-- The constant term of the series. -/
@[simp]
theorem unitSeries_zero (ħ : ℂ) (ξ : ℕ → A) : unitSeries ħ ξ 0 = 1 :=
  if_pos rfl

/-- The other terms of the series. -/
@[simp]
theorem unitSeries_succ (ħ : ℂ) (ξ : ℕ → A) (r : ℕ) : unitSeries ħ ξ (r + 1) = ħ • ξ r :=
  if_neg r.succ_ne_zero

/-- The polynomial `((X + a)^(p+1) - (X - a)^(p+1)) / (p+1)` of the action of the logarithm. -/
def cPoly (a : ℂ) (p : ℕ) : ℂ[X] :=
  ((p : ℂ) + 1)⁻¹ • ((X + C a) ^ (p + 1) - (X - C a) ^ (p + 1))

/-- The factor by which a term of the series moves past a current. -/
private def moveFactor (a : ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | i + 1 => C (2 * a) * (X + C a) ^ i

private theorem sum_moveFactor (a : ℂ) (j : ℕ) :
    ∑ i ∈ range (j + 1), moveFactor a i * ((X + C a) ^ (j - i) - (X - C a) ^ (j - i)) =
      (j : ℂ) • moveFactor a j := by
  cases j with
  | zero => simp
  | succ n =>
    have hu : (X + C a) - (X - C a) = C (2 * a) := by rw [two_mul, C_add]; ring
    rw [sum_range_succ']
    simp only [moveFactor, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, one_mul, mul_sub,
      sum_sub_distrib, mul_assoc, ← mul_sum]
    rw [sum_congr rfl fun i hi => by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.1 hi))],
      sum_const, card_range, ← geom_sum₂_mul (X + C a) (X - C a) (n + 1), hu, nsmul_eq_mul,
      smul_eq_C_mul, map_natCast, Nat.add_sub_cancel]
    ring

variable {ξ x : ℕ → A} {ħ a : ℂ}

section Exchange

variable (h0 : ∀ s, ħ • (ξ 0 * x s - x s * ξ 0) = (2 * a) • x s)
  (h : ∀ r s, ξ (r + 1) * x s - ξ r * x (s + 1) - a • (ξ r * x s) =
    x s * ξ (r + 1) - x (s + 1) * ξ r + a • (x s * ξ r))

include h0 h

/-- The exchange relation for the whole series and the values of polynomials. -/
theorem unitSeries_mul_evalSeq (n : ℕ) (f : ℂ[X]) :
    unitSeries ħ ξ (n + 1) * evalSeq x f = unitSeries ħ ξ n * evalSeq x ((X + C a) * f) +
      evalSeq x f * unitSeries ħ ξ (n + 1) - evalSeq x ((X - C a) * f) * unitSeries ħ ξ n := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    simp only [mul_add, add_mul, map_add, h₁, h₂]
    abel
  | monomial s b =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul]
    simp only [mul_smul_comm, map_smul, smul_mul_assoc, add_mul, sub_mul, ← pow_succ',
      ← smul_eq_C_mul, map_add, map_sub, evalSeq_X_pow, unitSeries_succ]
    cases n with
    | zero =>
      have := h0 s
      rw [smul_sub] at this
      simp only [unitSeries_zero, one_mul, mul_one]
      linear_combination (norm := skip) b • this
      module
    | succ r =>
      simp only [unitSeries_succ]
      linear_combination (norm := skip) b • ħ • h r s
      simp only [smul_mul_assoc, mul_smul_comm, mul_add]
      module

private theorem unitSeries_mul_eq_sum (n : ℕ) (f : ℂ[X]) :
    unitSeries ħ ξ n * evalSeq x f =
      ∑ i ∈ range (n + 1), evalSeq x (moveFactor a i * f) * unitSeries ħ ξ (n - i) := by
  induction n generalizing f with
  | zero => simp [moveFactor]
  | succ n ih =>
    rw [unitSeries_mul_evalSeq h0 h, ih, sum_range_succ' _ (n + 1), sum_range_succ' _ n,
      sum_range_succ' _ n]
    have hu : (X + C a : ℂ[X]) = X - C a + C (2 * a) := by rw [two_mul, C_add]; ring
    simp only [moveFactor, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, one_mul, pow_zero, mul_one,
      pow_succ, ← mul_assoc]
    conv_lhs => enter [1, 1, 2]; rw [hu, add_mul, map_add, add_mul]
    abel

/-- **The logarithm of the series acts on the values of a current by multiplication.** -/
theorem logCoeff_unitSeries_commutator (p : ℕ) (f : ℂ[X]) :
    logCoeff (unitSeries ħ ξ) (p + 1) * evalSeq x f -
        evalSeq x f * logCoeff (unitSeries ħ ξ) (p + 1) = evalSeq x (cPoly a p * f) := by
  set S := unitSeries ħ ξ
  set L := logCoeff S
  set e : ℕ → ℂ[X] := fun m => (X + C a) ^ m - (X - C a) ^ m
  set D : ℕ → ℂ[X] → A := fun m g => (m : ℂ) • (L m * evalSeq x g - evalSeq x g * L m)
  have hL : ∀ n : ℕ, (n : ℂ) • S n = ∑ m ∈ range (n + 1), (m : ℂ) • (L m * S (n - m)) :=
    fun n => logCoeff_spec (unitSeries_zero ħ ξ) n
  have hexp : ∀ n g, S n * evalSeq x g =
      ∑ i ∈ range (n + 1), evalSeq x (moveFactor a i * g) * S (n - i) :=
    fun n g => unitSeries_mul_eq_sum h0 h n g
  suffices key : ∀ n g, D n g = evalSeq x (e n * g) by
    have hp : ((p : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero p
    have hk := congrArg (((p : ℂ) + 1)⁻¹ • ·) (key (p + 1) f)
    simp only [D, e, Nat.cast_succ, inv_smul_smul₀ hp] at hk
    rw [hk, cPoly, smul_mul_assoc, map_smul]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g
    have h1 : ∑ i ∈ range (n + 1), ∑ m ∈ range (n - i + 1),
        D m (moveFactor a i * g) * S (n - i - m) =
        ∑ i ∈ range (n + 1), (i : ℂ) • (evalSeq x (moveFactor a i * g) * S (n - i)) := by
      have h2 := congrArg (· * evalSeq x g) (hL n)
      simp only [smul_mul_assoc, hexp, sum_mul, smul_sum, mul_assoc, mul_sum] at h2
      rw [sum_comm' (t' := range (n + 1)) (s' := fun i => range (n - i + 1))
        (fun m i => by simp only [mem_range]; omega)] at h2
      have h3 : ∀ i ∈ range (n + 1),
          (i : ℂ) • (evalSeq x (moveFactor a i * g) * S (n - i)) =
            (n : ℂ) • (evalSeq x (moveFactor a i * g) * S (n - i)) -
              ∑ m ∈ range (n - i + 1),
                (m : ℂ) • (evalSeq x (moveFactor a i * g) * (L m * S (n - i - m))) := by
        intro i hi
        have := congrArg (evalSeq x (moveFactor a i * g) * ·) (hL (n - i))
        simp only [mul_smul_comm, mul_sum] at this
        rw [← this, ← sub_smul, Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 hi)), sub_sub_cancel]
      rw [sum_congr rfl h3, sum_sub_distrib, h2, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun m _ => ?_
      simp only [D, smul_mul_assoc, sub_mul, smul_sub, mul_assoc]
      rw [show n - i - m = n - m - i by omega]
    have h2 : ∑ i ∈ range (n + 1), ∑ m ∈ range (n - i + 1),
        evalSeq x (e m * (moveFactor a i * g)) * S (n - i - m) =
        ∑ i ∈ range (n + 1), (i : ℂ) • (evalSeq x (moveFactor a i * g) * S (n - i)) := by
      rw [← (sum_range_diag_flip (n + 1)
        (fun i m => evalSeq x (e m * (moveFactor a i * g)) * S (n - i - m))).trans
          (sum_congr rfl fun i hi => by
            rw [show n + 1 - i = n - i + 1 by rw [mem_range] at hi; omega])]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_congr rfl fun i hi => by
        rw [show n - i - (j - i) = n - j by rw [mem_range] at hi; omega], ← sum_mul, ← map_sum,
        ← smul_mul_assoc, ← map_smul]
      congr 2
      rw [← smul_mul_assoc, ← sum_moveFactor, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    rw [← h2, ← sub_eq_zero, ← sum_sub_distrib] at h1
    rw [sum_eq_single 0, ← sum_sub_distrib, sum_eq_single n] at h1
    · simpa [moveFactor, S, sub_eq_zero] using h1
    · intro m hm hmn
      rw [Nat.sub_zero, mem_range] at hm
      rw [ih m (by omega), sub_self]
    · simp
    · intro i hi hi0
      rw [← sum_sub_distrib]
      refine sum_eq_zero fun m hm => ?_
      rw [mem_range] at hm hi
      rw [ih m (by omega), sub_self]
    · simp

end Exchange

/-- The series of a node acts on the currents of every node. -/
theorem logCoeff_xiSeq_commutator {I : Type*} {C : CartanDatum I} (ρ : Yangian C ħ →ₐ[ℂ] A)
    (ε : Bool) (i j : I) (p : ℕ) (f : ℂ[X]) :
    logCoeff (unitSeries ħ (xiSeq ρ i)) (p + 1) * evalSeq (xSeq ρ ε j) f -
        evalSeq (xSeq ρ ε j) f * logCoeff (unitSeries ħ (xiSeq ρ i)) (p + 1) =
      evalSeq (xSeq ρ ε j) (cPoly (Yangian.sgn ε * shift C ħ i j) p * f) :=
  logCoeff_unitSeries_commutator (fun r => by
    rw [xiSeq_zero_mul_xSeq, add_sub_cancel_left, smul_smul, shift]
    congr 1
    ring) (fun r s => xiSeq_exchange ρ ε i j r s) p f

/-- An algebra map commutes with the logarithm. -/
theorem map_logCoeff {B : Type*} [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (S : ℕ → A) (n : ℕ) :
    φ (logCoeff S n) = logCoeff (fun m => φ (S m)) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [logCoeff]
    | succ n =>
      rw [logCoeff, logCoeff]
      simp only [map_sub, map_smul, map_sum, map_mul, ih _ (Fin.is_lt _)]

/-- An algebra map commutes with the series. -/
theorem map_unitSeries {B : Type*} [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (ħ : ℂ) (ξ : ℕ → A)
    (n : ℕ) : φ (unitSeries ħ ξ n) = unitSeries ħ (fun r => φ (ξ r)) n := by
  cases n <;> simp

/-- The logarithm as a sum of powers. -/
theorem sum_pow_eq_logCoeff {R : Type*} [CommRing R] [Algebra ℂ R] {S : ℕ → R} (h0 : S 0 = 1)
    (p : ℕ) :
    ∑ k ∈ range (p + 1), ((-1 : ℂ) ^ k / (k + 1)) • PowerSeries.coeff (p + 1)
        ((PowerSeries.mk fun m => if m = 0 then 0 else S m) ^ (k + 1)) =
      logCoeff S (p + 1) := by
  set F : PowerSeries R := PowerSeries.mk fun m => if m = 0 then 0 else S m with hF
  set T : ℕ → R := fun n =>
    ∑ k ∈ range n, ((-1 : ℂ) ^ k / (k + 1)) • PowerSeries.coeff n (F ^ (k + 1))
  have hlow : ∀ n l, n < l → PowerSeries.coeff n (F ^ l) = 0 := fun n l h =>
    PowerSeries.X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd
      (PowerSeries.X_dvd_iff.2 (by simp [hF])) l) n h
  suffices key : ∀ n : ℕ, (n : ℂ) • S n = ∑ m ∈ range (n + 1), (m : ℂ) • (T m * S (n - m)) by
    have : ∀ n, T n = logCoeff S n := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        cases n with
        | zero => simp [T, logCoeff]
        | succ n =>
          have h := (key (n + 1)).symm.trans (logCoeff_spec h0 (n + 1))
          simp only [sum_range_succ _ (n + 1), Nat.sub_self, h0, mul_one] at h
          rw [sum_congr rfl fun m hm => by rw [ih m (mem_range.1 hm)]] at h
          exact smul_right_injective R (Nat.cast_ne_zero.2 n.succ_ne_zero) (add_left_cancel h)
    exact this (p + 1)
  intro n
  cases n with
  | zero => simp [T]
  | succ n =>
    set G : PowerSeries R :=
      ∑ k ∈ range (n + 1), ((-1 : ℂ) ^ k / (k + 1)) • F ^ (k + 1) with hG
    have hder : PowerSeries.derivative R G * (1 + F) =
        PowerSeries.derivative R F * (1 - (-F) ^ (n + 1)) := by
      rw [← mul_neg_geom_sum, hG, map_sum, sum_mul, mul_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have hk : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
      rw [Algebra.smul_def, Derivation.leibniz, PowerSeries.derivative_pow, Nat.add_sub_cancel,
        PowerSeries.algebraMap_apply,
        PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul, sub_neg_eq_add, neg_pow,
        show ((k + 1 : ℕ) : PowerSeries R) = PowerSeries.C (algebraMap ℂ R ((k : ℂ) + 1)) by simp,
        ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, div_mul_cancel₀ _ hk]
      simp
      ring
    have hc := congrArg (PowerSeries.coeff n) hder
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul _ _ ((-F) ^ (n + 1)),
      sum_eq_zero (s := antidiagonal n) fun x hx => by
        have : x.2 < n + 1 := by have := mem_antidiagonal.1 hx; omega
        rw [neg_pow, show ((-1 : PowerSeries R) ^ (n + 1)) = PowerSeries.C ((-1 : R) ^ (n + 1)) by
          simp, PowerSeries.coeff_C_mul, hlow _ _ this, mul_zero, mul_zero],
      sub_zero, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    rw [sum_range_succ' _ (n + 1), Nat.cast_zero, zero_smul, add_zero]
    have hS : ∀ j, PowerSeries.coeff j (1 + F) = S j := by
      intro j
      rcases j with _ | j <;> simp [hF, h0]
    simp only [PowerSeries.coeff_derivative, hS] at hc
    rw [show PowerSeries.coeff (n + 1) F = S (n + 1) by simp [hF]] at hc
    have hc' := hc.symm
    have cast : ∀ j : ℕ, (j : R) + 1 = algebraMap ℂ R ((j + 1 : ℕ) : ℂ) := fun j => by simp
    rw [cast, ← Algebra.commutes, ← Algebra.smul_def] at hc'
    rw [hc']
    refine sum_congr rfl fun m hm => ?_
    rw [cast, ← Algebra.commutes, ← Algebra.smul_def, smul_mul_assoc, Nat.succ_sub_succ_eq_sub]
    congr 2
    simp only [hG, map_sum, PowerSeries.coeff_smul, T]
    refine (sum_subset (range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.1 hm))))
      fun k _ hk => ?_).symm
    rw [hlow _ _ (by simp only [mem_range] at hk; omega), smul_zero]

/-- **The operators of the logarithm of `ξ_i(u)`.** -/
theorem xiLogOp_eq {I : Type*} (C : CartanDatum I) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] (i : I) (p : ℕ) :
    Yangian.xiLogOp C ħ V i p =
      logCoeff (unitSeries ħ (xiSeq (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) i)) (p + 1) := by
  set ξ := xiSeq (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) i
  set B := Algebra.adjoin ℂ (Set.range ξ)
  have hcomm : IsMulCommutative B := Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩
    exact xiSeq_commute _ i i r r')
  let : CommRing B := { (inferInstance : Ring B) with mul_comm := hcomm.is_comm.comm }
  set η : ℕ → B := fun r => ⟨ξ r, Algebra.subset_adjoin ⟨r, rfl⟩⟩
  have h := congrArg B.val (sum_pow_eq_logCoeff (unitSeries_zero ħ η) p)
  rw [map_logCoeff] at h
  simp only [map_unitSeries, map_sum, map_smul] at h
  rw [show (fun r => B.val (η r)) = ξ from rfl] at h
  rw [show logCoeff (unitSeries ħ ξ) (p + 1) = logCoeff (fun m => unitSeries ħ ξ m) (p + 1) from rfl,
    ← h, Yangian.xiLogOp]
  refine sum_congr rfl fun k _ => congrArg _ ?_
  erw [← PowerSeries.coeff_map (B.val : B →+* Module.End ℂ V)]
  rw [map_pow (PowerSeries.map (B.val : B →+* Module.End ℂ V))]
  congr 2
  refine PowerSeries.ext fun m => ?_
  rcases m with _ | m <;> simp [ξ, η, xiSeq, Yangian.xiOp]

end QuantumGroup.GTL
