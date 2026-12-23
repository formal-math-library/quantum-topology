import Canon.NumberTheory.PAdicHodge.CrystallinePeriodRing.Frobenius
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Identities

universe u

open WittVector

noncomputable section

namespace NT.Witnesses.NumberTheory.PAdicHodge.CrystallinePeriodRing.Frobenius

section Witt

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

/-- `W(R)` has no `p`-torsion for `R` perfect of characteristic `p`. -/
theorem witt_natCast_mul_cancel {a b : WittVector p R}
    (h : (p : WittVector p R) * a = p * b) : a = b := by
  have hV : ∀ z : WittVector p R, verschiebung z = 0 → z = 0 := fun z hz => by
    ext n
    have := congrArg (fun w => w.coeff (n + 1)) hz
    simpa [verschiebung_coeff_succ] using this
  have h1 : verschiebung (frobenius (a - b)) = 0 := by
    rw [verschiebung_frobenius, sub_mul, mul_comm a, mul_comm b, h, sub_self]
  have h2 := hV _ h1
  exact sub_eq_zero.mp ((frobenius_bijective p R).injective (h2.trans (map_zero _).symm))

/-- `φ(w) ≡ w^p mod p` in `W(R)`. -/
theorem witt_exists_frobenius_eq (w : WittVector p R) :
    ∃ d : WittVector p R, frobenius w = w ^ p + p * d := by
  set z := frobenius w - w ^ p with hz
  have h0 : z.coeff 0 = 0 := by
    have := congrArg (fun f => f z) (rfl : (constantCoeff : WittVector p R →+* R) = constantCoeff)
    change constantCoeff z = 0
    rw [hz, map_sub, map_pow]
    simp [constantCoeff, coeff_frobenius_charP]
  have hs : verschiebung (z.shift 1) = z := by
    have := verschiebung_shift z 0 (fun i hi => by rwa [Nat.lt_one_iff.mp hi])
    rw [this]
    ext n
    simp [shift_coeff]
  obtain ⟨y, hy⟩ := (frobenius_bijective p R).surjective (z.shift 1)
  refine ⟨y, ?_⟩
  have : z = y * p := by rw [← hs, ← hy, verschiebung_frobenius]
  rw [mul_comm (p : WittVector p R), ← this, hz, add_sub_cancel]

end Witt

section Coeff

variable (p : ℕ) [hp : Fact p.Prime]

/-- The prime-to-`p` part `u_n = n!/p^{v_p(n!)}` is a unit of `ℤ_p`. -/
theorem isUnit_factorial_ordCompl (n : ℕ) :
    IsUnit ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : ℤ_[p]) := by
  by_contra h
  rw [PadicInt.not_isUnit_iff, ← Int.cast_natCast, PadicInt.norm_int_lt_one_iff_dvd] at h
  rw [← Nat.factorization_def _ hp.out] at h
  exact Nat.not_dvd_ordCompl hp.out (Nat.factorial_ne_zero n) (Int.natCast_dvd_natCast.mp h)

/-- `c_n = p^n/n! ∈ ℤ_p`, written `p^{n - v_p(n!)} u_n⁻¹`. -/
def coeffDiv (n : ℕ) : ℤ_[p] :=
  (p : ℤ_[p]) ^ (n - padicValNat p n.factorial) *
    Ring.inverse ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : ℤ_[p])

theorem ordCompl_mul_pow (n : ℕ) :
    ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : ℤ_[p]) *
      (p : ℤ_[p]) ^ padicValNat p n.factorial = n.factorial := by
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.div_mul_cancel pow_padicValNat_dvd]

theorem padicValNat_factorial_le (n : ℕ) : padicValNat p n.factorial ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (padicValNat_factorial_lt_of_ne_zero p hn.ne').le

/-- `u_n c_n = p^{n - v_p(n!)}`. -/
theorem ordCompl_mul_coeffDiv (n : ℕ) :
    ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : ℤ_[p]) * coeffDiv p n =
      (p : ℤ_[p]) ^ (n - padicValNat p n.factorial) := by
  rw [coeffDiv, mul_left_comm, Ring.mul_inverse_cancel _ (isUnit_factorial_ordCompl p n),
    mul_one]

/-- `c_n n! = p^n`. -/
theorem coeffDiv_mul_factorial (n : ℕ) : coeffDiv p n * n.factorial = (p : ℤ_[p]) ^ n := by
  rw [← ordCompl_mul_pow, ← mul_assoc, mul_comm (coeffDiv p n), ordCompl_mul_coeffDiv, ← pow_add,
    Nat.sub_add_cancel (padicValNat_factorial_le p n)]

theorem coeffDiv_zero : coeffDiv p 0 = 1 := by
  have := coeffDiv_mul_factorial p 0
  simpa using this

theorem coeffDiv_one : coeffDiv p 1 = p := by
  have := coeffDiv_mul_factorial p 1
  simpa using this

/-- `c_m c_n = C(m+n, m) c_{m+n}`. -/
theorem coeffDiv_mul (m n : ℕ) :
    coeffDiv p m * coeffDiv p n = ((m + n).choose m : ℤ_[p]) * coeffDiv p (m + n) := by
  have hne : ((m.factorial * n.factorial : ℕ) : ℤ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero n))
  refine mul_right_cancel₀ hne ?_
  have e := Nat.add_choose_mul_factorial_mul_factorial m n
  calc coeffDiv p m * coeffDiv p n * ((m.factorial * n.factorial : ℕ) : ℤ_[p])
      = (coeffDiv p m * m.factorial) * (coeffDiv p n * n.factorial) := by push_cast; ring
    _ = (p : ℤ_[p]) ^ (m + n) := by rw [coeffDiv_mul_factorial, coeffDiv_mul_factorial, pow_add]
    _ = coeffDiv p (m + n) * ((m + n).factorial : ℕ) := (coeffDiv_mul_factorial p _).symm
    _ = ((m + n).choose m : ℤ_[p]) * coeffDiv p (m + n) *
          ((m.factorial * n.factorial : ℕ) : ℤ_[p]) := by
          rw [← e, Nat.choose_symm_add]; push_cast; ring

end Coeff

section PrimePow

variable (p : ℕ) [hp : Fact p.Prime]

open Finset

/-- The integer `k_{ij} = (p-1)!/(i! j!)`, which is `C(p,i)/p` for `0 < i < p` and `0`
at the ends. -/
def kCoeff (ij : ℕ × ℕ) : ℕ := (p - 1).factorial / (ij.1.factorial * ij.2.factorial)

theorem kCoeff_spec {i j : ℕ} (h : i + j = p) (hi : i ≠ 0) (hj : j ≠ 0) :
    kCoeff p (i, j) * (i.factorial * j.factorial) = (p - 1).factorial ∧
      p * kCoeff p (i, j) = p.choose i := by
  have hip : i < p := by omega
  obtain ⟨q, hq⟩ := Nat.Prime.dvd_choose_self hp.out hi hip
  have e1 : p.choose i * (i.factorial * j.factorial) = p.factorial := by
    rw [← mul_assoc, ← h, Nat.choose_symm_add, Nat.add_choose_mul_factorial_mul_factorial]
  have e2 : p * (p - 1).factorial = p.factorial := Nat.mul_factorial_pred hp.out.ne_zero
  have e3 : q * (i.factorial * j.factorial) = (p - 1).factorial := by
    rw [hq, mul_assoc, ← e2] at e1
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos e1
  have e4 : kCoeff p (i, j) = q := by
    rw [kCoeff, ← e3, Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos _)
      (Nat.factorial_pos _))]
  exact ⟨e4 ▸ e3, e4 ▸ hq.symm⟩

theorem kCoeff_zero_left : kCoeff p (0, p) = 0 := by
  rw [kCoeff, Nat.factorial_zero, one_mul]
  refine Nat.div_eq_of_lt ?_
  have e2 : p * (p - 1).factorial = p.factorial := Nat.mul_factorial_pred hp.out.ne_zero
  have := Nat.factorial_pos (p - 1)
  have := hp.out.two_le
  nlinarith

theorem kCoeff_zero_right : kCoeff p (p, 0) = 0 := by
  rw [kCoeff, Nat.factorial_zero, mul_one, ← Nat.factorial_zero, ← one_mul (Nat.factorial 0),
    Nat.factorial_zero, one_mul]
  exact (by simpa [kCoeff] using kCoeff_zero_left p)

/-- `(a + b)^p = a^p + b^p + p Σ k_{ij} a^i b^j`. -/
theorem add_pow_prime {T : Type*} [CommRing T] (a b : T) :
    (a + b) ^ p = a ^ p + b ^ p +
      p * ∑ ij ∈ antidiagonal p, (kCoeff p ij : T) * a ^ ij.1 * b ^ ij.2 := by
  rw [(Commute.all a b).add_pow', mul_sum]
  have hterm : ∀ ij ∈ antidiagonal p, p.choose ij.1 • (a ^ ij.1 * b ^ ij.2) =
      (if ij = (p, 0) then a ^ p else 0) + (if ij = (0, p) then b ^ p else 0) +
        (p : T) * ((kCoeff p ij : T) * a ^ ij.1 * b ^ ij.2) := by
    rintro ⟨i, j⟩ hij
    rw [mem_antidiagonal] at hij
    rw [nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have hj : j = p := by omega
      rw [hj]
      have : ((0 : ℕ), p) ≠ (p, 0) := by simp [hp.out.ne_zero.symm]
      simp [this, kCoeff_zero_left]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hi' : i = p := by omega
      rw [hi']
      have : (p, (0 : ℕ)) ≠ (0, p) := by simp [hp.out.ne_zero]
      simp [this, kCoeff_zero_right]
    have h1 : ((i, j) : ℕ × ℕ) ≠ (p, 0) := by simp [hj.ne']
    have h2 : ((i, j) : ℕ × ℕ) ≠ (0, p) := by simp [hi.ne']
    rw [if_neg h1, if_neg h2, ← (kCoeff_spec p hij hi.ne' hj.ne').2]
    push_cast; ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp only [mem_antidiagonal, add_zero, zero_add, if_true]

end PrimePow

section Envelope

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

local notation "𝕎R" => WittVector p (PreTilt O p)
local notation "𝒦" => RingHom.ker (fontaineTheta O p)
local notation "𝒟" => DividedPowerEnvelope (RingHom.ker (fontaineTheta O p))

open Finset DividedPowerEnvelope

/-- `δ(w)` with `φ(w) = w^p + p δ(w)` in `W(R)`. -/
def delta (w : 𝕎R) : 𝕎R := (witt_exists_frobenius_eq w).choose

theorem frobenius_eq_delta (w : 𝕎R) : frobenius w = w ^ p + p * delta O p w :=
  (witt_exists_frobenius_eq w).choose_spec

theorem delta_eq {w d : 𝕎R} (h : frobenius w = w ^ p + p * d) : delta O p w = d :=
  witt_natCast_mul_cancel (by linear_combination h - frobenius_eq_delta O p w)

theorem algebraMap_eq_dpow_one (x : 𝒦) : algebraMap 𝕎R 𝒟 x = dpow 1 x := by
  rw [dpow, ← Ideal.Quotient.mk_algebraMap, eq_comm, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨x, rfl⟩

theorem algebraMap_pow (x : 𝒦) (n : ℕ) :
    algebraMap 𝕎R 𝒟 x ^ n = (n.factorial : 𝒟) * dpow n x := by
  rw [algebraMap_eq_dpow_one, dpow, dpow, ← map_pow,
    ← DividedPowerAlgebra.natFactorial_mul_dp_eq, map_mul, map_natCast]

theorem dpow_zero' (x : 𝒦) : dpow 0 x = (1 : 𝒟) := by
  rw [dpow, DividedPowerAlgebra.dp_zero, map_one]

theorem dpow_add' (n : ℕ) (x x' : 𝒦) :
    dpow n (x + x') = ∑ k ∈ antidiagonal n, dpow k.1 x * (dpow k.2 x' : 𝒟) := by
  simp only [dpow, DividedPowerAlgebra.dp_add, map_sum, map_mul]

theorem dpow_smul' (n : ℕ) (r : 𝕎R) (x : 𝒦) :
    dpow n (r • x) = algebraMap 𝕎R 𝒟 r ^ n * (dpow n x : 𝒟) := by
  rw [dpow, DividedPowerAlgebra.dp_smul, Algebra.smul_def, map_mul, ← map_pow,
    Ideal.Quotient.mk_algebraMap]
  rfl

theorem dpow_mul' (m n : ℕ) (x : 𝒦) :
    dpow m x * dpow n x = ((m + n).choose m : 𝒟) * (dpow (m + n) x : 𝒟) := by
  rw [dpow, dpow, dpow, ← map_mul, DividedPowerAlgebra.dp_mul, nsmul_eq_mul, map_mul,
    map_natCast]

/-- `y(x) = (p-1)! γ_p(x) + δ(x) ∈ D`, so that `φ(x) = p y(x)`. -/
def yElt (x : 𝒦) : 𝒟 := ((p - 1).factorial : 𝒟) * dpow p x + algebraMap 𝕎R 𝒟 (delta O p x)

theorem natCast_mul_yElt (x : 𝒦) :
    (p : 𝒟) * yElt O p x = algebraMap 𝕎R 𝒟 (frobenius (x : 𝕎R)) := by
  have e1 := algebraMap_pow O p x p
  have e3 : ((p.factorial : ℕ) : 𝒟) = (p : 𝒟) * ((p - 1).factorial : ℕ) := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred (Fact.out : p.Prime).ne_zero]
  rw [frobenius_eq_delta O p, map_add, map_mul, map_pow, map_natCast, yElt]
  linear_combination -e1 - dpow p x * e3

theorem yElt_add (x x' : 𝒦) : yElt O p (x + x') = yElt O p x + yElt O p x' := by
  set S : 𝕎R := ∑ ij ∈ antidiagonal p, (kCoeff p ij : 𝕎R) * (x : 𝕎R) ^ ij.1 * (x' : 𝕎R) ^ ij.2
  have hδ : delta O p ((x + x' : 𝒦) : 𝕎R) = delta O p x + delta O p x' - S := by
    refine delta_eq O p ?_
    rw [Submodule.coe_add, map_add, frobenius_eq_delta O p x, frobenius_eq_delta O p x',
      add_pow_prime p]
    ring
  have hD : ((p - 1).factorial : 𝒟) * dpow p (x + x') =
      ((p - 1).factorial : 𝒟) * dpow p x + ((p - 1).factorial : 𝒟) * dpow p x' +
        algebraMap 𝕎R 𝒟 S := by
    simp only [S, map_sum, map_mul, map_pow, map_natCast]
    rw [dpow_add', mul_sum]
    have hterm : ∀ ij ∈ antidiagonal p, ((p - 1).factorial : 𝒟) * (dpow ij.1 x * dpow ij.2 x') =
        (if ij = (p, 0) then ((p - 1).factorial : 𝒟) * dpow p x else 0) +
        (if ij = (0, p) then ((p - 1).factorial : 𝒟) * dpow p x' else 0) +
          (kCoeff p ij : 𝒟) * algebraMap 𝕎R 𝒟 x ^ ij.1 * algebraMap 𝕎R 𝒟 x' ^ ij.2 := by
      rintro ⟨i, j⟩ hij
      rw [mem_antidiagonal] at hij
      rw [algebraMap_pow, algebraMap_pow]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have hj : j = p := by omega
        rw [hj]
        have : ((0 : ℕ), p) ≠ (p, 0) := by simp [(Fact.out : p.Prime).ne_zero.symm]
        simp [this, kCoeff_zero_left, dpow_zero']
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · have hi' : i = p := by omega
        rw [hi']
        have : (p, (0 : ℕ)) ≠ (0, p) := by simp [(Fact.out : p.Prime).ne_zero]
        simp [this, kCoeff_zero_right, dpow_zero']
      have h1 : ((i, j) : ℕ × ℕ) ≠ (p, 0) := by simp [hj.ne']
      have h2 : ((i, j) : ℕ × ℕ) ≠ (0, p) := by simp [hi.ne']
      rw [if_neg h1, if_neg h2, ← (kCoeff_spec p hij hi.ne' hj.ne').1]
      push_cast; ring
    rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
    simp only [mem_antidiagonal, add_zero, zero_add, if_true]
  rw [yElt, yElt, yElt, hδ, hD, map_sub, map_add]
  ring

theorem yElt_smul (r : 𝕎R) (x : 𝒦) :
    yElt O p (r • x) = algebraMap 𝕎R 𝒟 (frobenius r) * yElt O p x := by
  have hδ : delta O p ((r • x : 𝒦) : 𝕎R) =
      delta O p r * (x : 𝕎R) ^ p + frobenius r * delta O p x := by
    refine delta_eq O p ?_
    rw [Submodule.coe_smul, smul_eq_mul, map_mul, frobenius_eq_delta O p x]
    linear_combination (x : 𝕎R) ^ p * frobenius_eq_delta O p r
  have e1 := algebraMap_pow O p x p
  have e2 : algebraMap 𝕎R 𝒟 (frobenius r) =
      algebraMap 𝕎R 𝒟 r ^ p + p * algebraMap 𝕎R 𝒟 (delta O p r) := by
    rw [frobenius_eq_delta O p r, map_add, map_mul, map_pow, map_natCast]
  have e3 : ((p.factorial : ℕ) : 𝒟) = (p : 𝒟) * ((p - 1).factorial : ℕ) := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred (Fact.out : p.Prime).ne_zero]
  rw [yElt, yElt, hδ, dpow_smul', map_add, map_mul, map_mul, map_pow, e2, e1]
  linear_combination algebraMap 𝕎R 𝒟 (delta O p r) * dpow p x * e3

end Envelope

section Lift

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

local notation "𝕎R" => WittVector p (PreTilt O p)
local notation "𝒦" => RingHom.ker (fontaineTheta O p)
local notation "𝒟" => DividedPowerEnvelope (RingHom.ker (fontaineTheta O p))

open Finset DividedPowerEnvelope

/-- `W(R) → A_cris` twisted by the Witt vector Frobenius. -/
def frobAlgebraMap : 𝕎R →+* ACrys O p := (algebraMap 𝕎R (ACrys O p)).comp frobenius

theorem frobAlgebraMap_apply (w : 𝕎R) :
    frobAlgebraMap O p w = algebraMap 𝒟 (ACrys O p) (algebraMap 𝕎R 𝒟 (frobenius w)) :=
  IsScalarTower.algebraMap_apply 𝕎R 𝒟 (ACrys O p) _

/-- The value `(p^n/n!) y(x)^n` of `φ(γ_n(x))`. -/
def dpowImage (n : ℕ) (x : 𝒦) : ACrys O p :=
  algebraMap ℤ_[p] (ACrys O p) (coeffDiv p n) * algebraMap 𝒟 (ACrys O p) (yElt O p x) ^ n

theorem dpowImage_zero (x : 𝒦) : dpowImage O p 0 x = 1 := by
  simp [dpowImage, coeffDiv_zero]

theorem dpowImage_smul (n : ℕ) (r : 𝕎R) (x : 𝒦) :
    dpowImage O p n (r • x) = frobAlgebraMap O p r ^ n * dpowImage O p n x := by
  rw [dpowImage, dpowImage, yElt_smul, map_mul, frobAlgebraMap_apply]
  ring

theorem dpowImage_mul (m n : ℕ) (x : 𝒦) :
    dpowImage O p m x * dpowImage O p n x =
      ((m + n).choose m : ACrys O p) * dpowImage O p (m + n) x := by
  have h := congrArg (algebraMap ℤ_[p] (ACrys O p)) (coeffDiv_mul p m n)
  rw [map_mul, map_mul, map_natCast] at h
  rw [dpowImage, dpowImage, dpowImage]
  linear_combination algebraMap 𝒟 (ACrys O p) (yElt O p x) ^ (m + n) * h

theorem dpowImage_add (n : ℕ) (x x' : 𝒦) :
    dpowImage O p n (x + x') =
      ∑ kl ∈ antidiagonal n, dpowImage O p kl.1 x * dpowImage O p kl.2 x' := by
  rw [dpowImage, yElt_add, map_add, (Commute.all _ _).add_pow', mul_sum]
  refine sum_congr rfl fun kl hkl => ?_
  rw [mem_antidiagonal] at hkl
  have h := congrArg (algebraMap ℤ_[p] (ACrys O p)) (coeffDiv_mul p kl.1 kl.2)
  rw [map_mul, map_mul, map_natCast, hkl] at h
  rw [dpowImage, dpowImage, nsmul_eq_mul]
  linear_combination -(algebraMap 𝒟 (ACrys O p) (yElt O p x) ^ kl.1 *
    algebraMap 𝒟 (ACrys O p) (yElt O p x') ^ kl.2) * h

/-- `Γ_{W(R)}(ker θ) → A_cris`, `γ_n(x) ↦ (p^n/n!) y(x)^n`, `φ`-semilinear over `W(R)`. -/
def phiGamma : DividedPowerAlgebra 𝕎R 𝒦 →+* ACrys O p :=
  let _ : Algebra 𝕎R (ACrys O p) := (frobAlgebraMap O p).toAlgebra
  (DividedPowerAlgebra.lift' (A := ACrys O p) (f := fun nm : ℕ × 𝒦 => dpowImage O p nm.1 nm.2)
    (fun x => dpowImage_zero O p x)
    (fun n r x => by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_pow]
      exact dpowImage_smul O p n r x)
    (fun m n x => by rw [nsmul_eq_mul]; exact dpowImage_mul O p m n x)
    (fun n x x' => dpowImage_add O p n x x')).toRingHom

theorem phiGamma_dp (n : ℕ) (x : 𝒦) :
    phiGamma O p (DividedPowerAlgebra.dp 𝕎R n x) = dpowImage O p n x := by
  let _ : Algebra 𝕎R (ACrys O p) := (frobAlgebraMap O p).toAlgebra
  exact DividedPowerAlgebra.lift'_apply_dp _ _ _ _ n x

theorem phiGamma_algebraMap (w : 𝕎R) :
    phiGamma O p (algebraMap 𝕎R (DividedPowerAlgebra 𝕎R 𝒦) w) = frobAlgebraMap O p w := by
  let _ : Algebra 𝕎R (ACrys O p) := (frobAlgebraMap O p).toAlgebra
  exact (DividedPowerAlgebra.lift' (A := ACrys O p)
    (f := fun nm : ℕ × 𝒦 => dpowImage O p nm.1 nm.2)
    (fun x => dpowImage_zero O p x)
    (fun n r x => by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_pow]
      exact dpowImage_smul O p n r x)
    (fun m n x => by rw [nsmul_eq_mul]; exact dpowImage_mul O p m n x)
    (fun n x x' => dpowImage_add O p n x x')).commutes w

/-- `D = Γ_{W(R)}(ker θ)/(γ_1(x) - x) → A_cris`. -/
def phiD : 𝒟 →+* ACrys O p :=
  Ideal.Quotient.lift _ (phiGamma O p) fun a ha => by
    refine (Ideal.span_le (I := RingHom.ker (phiGamma O p)).mpr ?_) ha
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, phiGamma_dp, phiGamma_algebraMap, dpowImage,
      coeffDiv_one, pow_one, map_natCast, frobAlgebraMap_apply, ← map_natCast
        (algebraMap 𝒟 (ACrys O p)), ← map_mul, natCast_mul_yElt, sub_self]

theorem phiD_dpow (n : ℕ) (x : 𝒦) : phiD O p (dpow n x) = dpowImage O p n x :=
  phiGamma_dp O p n x

theorem phiD_algebraMap (w : 𝕎R) :
    phiD O p (algebraMap 𝕎R 𝒟 w) = frobAlgebraMap O p w := by
  rw [← Ideal.Quotient.mk_algebraMap]
  exact phiGamma_algebraMap O p w

end Lift

section Completion

open AdicCompletion

/-- The levels of an adic completion are compatible. -/
theorem factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (hle : m ≤ n)
    (z : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (evalₐ I n z) = evalₐ I m z := by
  obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective I R z
  rw [evalₐ_mk, evalₐ_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  have := AdicCauchySequence.mk_eq_mk hle x
  rw [Submodule.Quotient.eq] at this
  simpa using this

section General

variable {R : Type*} [CommRing R] (a : R)
  (g : R →+* AdicCompletion (Ideal.span {a}) R)
  (hg : g a = algebraMap R (AdicCompletion (Ideal.span {a}) R) a)

theorem evalₐ_pow_mul (n : ℕ) (z : AdicCompletion (Ideal.span {a}) R) :
    evalₐ (Ideal.span {a}) n (algebraMap R _ a ^ n * z) = 0 := by
  rw [map_mul, map_pow, AlgHom.commutes, ← map_pow, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self a) n),
    zero_mul]

/-- `R/aⁿ → R/aⁿ` induced by `g`. -/
def extPsi (n : ℕ) : R ⧸ Ideal.span {a} ^ n →+* R ⧸ Ideal.span {a} ^ n :=
  Ideal.Quotient.lift _ ((evalₐ (Ideal.span {a}) n).toRingHom.comp g) fun x hx => by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
    obtain ⟨b, rfl⟩ := hx
    rw [RingHom.comp_apply, map_mul, map_pow, hg]
    exact evalₐ_pow_mul a n _

/-- The compatible family of the extension of `g`. -/
def extFamily (n : ℕ) : AdicCompletion (Ideal.span {a}) R →+* R ⧸ Ideal.span {a} ^ n :=
  (extPsi a g hg n).comp (evalₐ (Ideal.span {a}) n).toRingHom

theorem extFamily_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {a}) hle).comp (extFamily a g hg n) =
      extFamily a g hg m := by
  ext z
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (evalₐ (Ideal.span {a}) n z)
  have hm : evalₐ (Ideal.span {a}) m z = Ideal.Quotient.mk _ x := by
    rw [← factorPow_evalₐ _ hle, ← hx, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  change Ideal.Quotient.factorPow (Ideal.span {a}) hle
    (extPsi a g hg n (evalₐ (Ideal.span {a}) n z)) = extPsi a g hg m (evalₐ _ m z)
  rw [← hx, hm, extPsi, extPsi, Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk,
    RingHom.comp_apply, RingHom.comp_apply]
  exact factorPow_evalₐ _ hle _

/-- The extension of `g : R → R^` with `g(a) = a` to `R^ → R^`. -/
def extend : AdicCompletion (Ideal.span {a}) R →+* AdicCompletion (Ideal.span {a}) R :=
  AdicCompletion.liftRingHom _ (extFamily a g hg) (extFamily_compat a g hg)

theorem extend_algebraMap (d : R) : extend a g hg (algebraMap R _ d) = g d := by
  refine ext_evalₐ fun n => ?_
  rw [extend, evalₐ_liftRingHom, extFamily, RingHom.comp_apply]
  change extPsi a g hg n (evalₐ _ n (of _ R d)) = _
  rw [evalₐ_of, extPsi, Ideal.Quotient.lift_mk, RingHom.comp_apply]
  rfl

end General

/-- Ring maps `ℤ_p → R^` (`p`-adic completion) are unique. -/
theorem padicInt_ringHom_ext {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    (g₁ g₂ : ℤ_[p] →+* AdicCompletion (Ideal.span {(p : R)}) R) : g₁ = g₂ := by
  refine RingHom.ext fun z => ?_
  refine ext_evalₐ fun n => ?_
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec (p := p) n z)
  have hz : z = (z.appr n : ℤ_[p]) + (p : ℤ_[p]) ^ n * w := by
    rw [mul_comm, hw]; ring
  have hp : ((p : AdicCompletion (Ideal.span {(p : R)}) R)) =
      algebraMap R (AdicCompletion (Ideal.span {(p : R)}) R) p := (map_natCast _ p).symm
  have key : ∀ g : ℤ_[p] →+* AdicCompletion (Ideal.span {(p : R)}) R,
      evalₐ _ n (g z) = ((z.appr n : ℕ) : R ⧸ Ideal.span {(p : R)} ^ n) := fun g => by
    have h := congrArg (fun t => evalₐ (Ideal.span {(p : R)}) n (g t)) hz
    rw [h, map_add, map_mul, map_pow, map_natCast, map_natCast, hp, map_add, evalₐ_pow_mul,
      add_zero, map_natCast]
  rw [key, key]

end Completion

section Frob

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

local notation "𝕎R" => WittVector p (PreTilt O p)
local notation "𝒟" => DividedPowerEnvelope (RingHom.ker (fontaineTheta O p))

theorem phiD_natCast : phiD O p (p : 𝒟) = algebraMap 𝒟 (ACrys O p) (p : 𝒟) := by
  rw [map_natCast, map_natCast]

/-- The ring endomorphism `φ` of `A_cris`. -/
def phi : ACrys O p →+* ACrys O p := extend _ (phiD O p) (phiD_natCast O p)

theorem phi_algebraMap (d : 𝒟) : phi O p (algebraMap 𝒟 (ACrys O p) d) = phiD O p d := by
  rw [phi, extend_algebraMap]

theorem phi_comp_algebraMap :
    (phi O p).comp (algebraMap ℤ_[p] (ACrys O p)) = algebraMap ℤ_[p] (ACrys O p) :=
  padicInt_ringHom_ext p _ _

/-- `φ` as a `ℤ_p`-algebra endomorphism. -/
def phiAlgHom : ACrys O p →ₐ[ℤ_[p]] ACrys O p :=
  { phi O p with commutes' := fun z => RingHom.congr_fun (phi_comp_algebraMap O p) z }

/-- Fontaine's crystalline Frobenius `φ` of `A_cris = A_cris(O)`, for every `O`: the `p`-adic
extension of `γ_m(x) ↦ (p^m/m!)((p-1)!γ_p(x) + δ(x))^m`, `w ↦ φ_W(w)` on `D_{W(R)}(ker θ)`.
See more: fontaine-ouyang, §6.1.1, p. 116, prose (heading 'The Frobenius map ϕ on B_cris'). -/
def frobeniusACrys : ACrys.Frobenius O p where
  toAlgHom := phiAlgHom O p
  map_witt w := by
    change phi O p _ = _
    rw [IsScalarTower.algebraMap_apply 𝕎R 𝒟 (ACrys O p), phi_algebraMap, phiD_algebraMap,
      frobAlgebraMap_apply, ← IsScalarTower.algebraMap_apply]
  map_dpow x d hd m := by
    have hδ : delta O p x = d := delta_eq O p hd
    change _ * phi O p _ = _
    rw [phi_algebraMap, phiD_dpow, dpowImage, yElt, hδ, ← mul_assoc,
      ← map_natCast (algebraMap ℤ_[p] (ACrys O p)) (m.factorial / p ^ padicValNat p m.factorial),
      ← map_mul, ordCompl_mul_coeffDiv, map_pow, map_natCast, map_add, map_mul, map_natCast,
      ← IsScalarTower.algebraMap_apply]

end Frob

section Model

variable (p : ℕ) [Fact p.Prime]

/-- `p = 0` is not a unit of `𝔽_p`. -/
instance instFactNotIsUnitZMod : Fact (¬IsUnit ((p : ℕ) : ZMod p)) :=
  ⟨by rw [ZMod.natCast_self]; exact not_isUnit_zero⟩

/-- `𝔽_p` is `p`-adically complete (`p = 0`). -/
instance instIsAdicCompleteZMod : IsAdicComplete (Ideal.span {((p : ℕ) : ZMod p)}) (ZMod p) := by
  rw [ZMod.natCast_self, Ideal.span_singleton_eq_bot.mpr rfl]
  infer_instance

/-- Fontaine's Frobenius on `A_cris(𝔽_p)`: `θ : W(𝔽_p♭) → 𝔽_p` has kernel `p W(𝔽_p♭) ≠ 0`, and
`φ(γ_m(p)) = (p^m/m!)((p-1)!γ_p(p) + δ(p))^m` on its divided powers.
See more: fontaine-ouyang, §6.1.1, p. 116, prose (heading 'The Frobenius map ϕ on B_cris'). -/
def frobeniusZMod : ACrys.Frobenius (ZMod p) p := frobeniusACrys (ZMod p) p

/-- Fontaine's Frobenius on `A_cris(𝔽_2)`, every parameter concrete (`O = 𝔽_2`, `p = 2`).
See more: fontaine-ouyang, §6.1.1, p. 116, prose (heading 'The Frobenius map ϕ on B_cris'). -/
def frobeniusZModTwo : ACrys.Frobenius (ZMod 2) 2 := frobeniusZMod 2

end Model

end NT.Witnesses.NumberTheory.PAdicHodge.CrystallinePeriodRing.Frobenius
