/-
Sequences continued through a rational function on the framed curve.
-/
import Canon.Lemmas.TopologicalVertex.Continuation.PowerOneSub
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Continuation between two punctures

For a framing `β` put `β' = -β / (1 + β)`.  A rational function `R` of `y` gives at `y = 0` the
numbers `[y^n] (1 - y)^(-β n) R` and at `y = ∞`, with `w = 1 / y`, the numbers
`[w^n] (1 - w)^(-β' n) R`.  A pair of sequences over the positive integers is continued along `β`
if one rational function gives both.  Such pairs form a module that is stable under multiplying
the two sequences by `β n` and `β' n`: by parts, a factor `n` is the derivative `y d/dy` of the
quotient by the kernel `1 - β y / (1 - y)`.  If `β` is not rational the first sequence determines
the second, as only the kernel itself gives the zero sequence at `0`.

## Main results

* `TopologicalVertex.Continuation.IsContinued.mul_polynomial`: stability.
* `TopologicalVertex.Continuation.IsContinued.eq_zero`: uniqueness.
-/

noncomputable section

open Finset

namespace TopologicalVertex.Continuation

variable {K : Type*} [Field K]

/-- Power series as Laurent series. -/
abbrev toLaurent : PowerSeries K →+* LaurentSeries K :=
  HahnSeries.ofPowerSeries ℤ K

/-- A power series has no negative powers. -/
theorem coeff_toLaurent_of_neg (P : PowerSeries K) {n : ℤ} (hn : n < 0) :
    (toLaurent P).coeff n = 0 :=
  (PowerSeries.coeff_coe P n).trans (if_pos hn)

/-- The constant term of a power series. -/
theorem coeff_zero_toLaurent (P : PowerSeries K) :
    (toLaurent P).coeff 0 = PowerSeries.constantCoeff P := by
  rw [show (toLaurent P).coeff 0 = _ from PowerSeries.coeff_coe P 0, if_neg (by omega)]
  simp

/-- The expansion at `y = 0`. -/
def expandZero : RatFunc K →+* LaurentSeries K :=
  RatFunc.liftRingHom (toLaurent.comp Polynomial.coeToPowerSeries.ringHom) fun p hp =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => nonZeroDivisors.ne_zero hp
      (Polynomial.coe_eq_zero_iff.1 (HahnSeries.ofPowerSeries_injective (Γ := ℤ)
        ((RingHom.comp_apply _ _ _ ▸ h0 : toLaurent (Polynomial.coeToPowerSeries.ringHom p) = 0).trans
          (map_zero _).symm)))

/-- A polynomial in `1 / y` as a Laurent series in `y`. -/
def polyInfty : Polynomial K →+* LaurentSeries K :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : K))

/-- The coefficients of a polynomial in `1 / y`. -/
theorem coeff_polyInfty (p : Polynomial K) (n : ℕ) :
    (polyInfty p).coeff (-(n : ℤ)) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m a =>
    rw [polyInfty, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, HahnSeries.single_pow,
      one_pow, HahnSeries.C_apply, HahnSeries.single_mul_single, mul_one, HahnSeries.coeff_single,
      Polynomial.coeff_monomial]
    by_cases h : m = n
    · subst h; simp
    · rw [if_neg (by simp; omega), if_neg h]

/-- The expansion at `y = ∞` in the variable `1 / y`. -/
def expandInfty : RatFunc K →+* LaurentSeries K :=
  RatFunc.liftRingHom polyInfty fun p hp => mem_nonZeroDivisors_of_ne_zero fun h0 =>
    nonZeroDivisors.ne_zero hp (Polynomial.ext fun n => by
      rw [← coeff_polyInfty, h0, HahnSeries.coeff_zero, Polynomial.coeff_zero])

/-- The expansion at `0` of a polynomial. -/
theorem expandZero_algebraMap (p : Polynomial K) :
    expandZero (algebraMap (Polynomial K) (RatFunc K) p) = toLaurent (p : PowerSeries K) := by
  exact RatFunc.liftRingHom_algebraMap _ _ p

/-- The expansion at `∞` of a polynomial. -/
theorem expandInfty_algebraMap (p : Polynomial K) :
    expandInfty (algebraMap (Polynomial K) (RatFunc K) p) = polyInfty p := by
  exact RatFunc.liftRingHom_algebraMap _ _ p

/-- The expansion at `0` of a constant. -/
theorem expandZero_C (c : K) : expandZero (RatFunc.C c) = HahnSeries.C c := by
  rw [← RatFunc.algebraMap_C, expandZero_algebraMap, Polynomial.coe_C, toLaurent,
    HahnSeries.ofPowerSeries_C]

/-- The expansion at `∞` of a constant. -/
theorem expandInfty_C (c : K) : expandInfty (RatFunc.C c) = HahnSeries.C c := by
  rw [← RatFunc.algebraMap_C, expandInfty_algebraMap, polyInfty, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C]

/-- The expansion at `0` of the variable. -/
theorem expandZero_X : expandZero (RatFunc.X : RatFunc K) = HahnSeries.single 1 1 := by
  rw [← RatFunc.algebraMap_X, expandZero_algebraMap, Polynomial.coe_X, toLaurent,
    HahnSeries.ofPowerSeries_X]

/-- The expansion at `∞` of the variable. -/
theorem expandInfty_X : expandInfty (RatFunc.X : RatFunc K) = HahnSeries.single (-1) 1 := by
  rw [← RatFunc.algebraMap_X, expandInfty_algebraMap, polyInfty, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X]

/-- The series `y / (1 - y)` as a quotient. -/
theorem toLaurent_geomTail : toLaurent geomTail =
    HahnSeries.single (1 : ℤ) (1 : K) / (1 - HahnSeries.single 1 1) := by
  rw [eq_div_iff, mul_comm]
  · have h := congrArg toLaurent (one_sub_X_mul_geomTail (R := K))
    simpa [toLaurent] using h
  · intro h
    have := congrArg (fun F : LaurentSeries K => F.coeff 0) h
    simp [HahnSeries.coeff_single_of_ne (show (0 : ℤ) ≠ 1 by omega)] at this

/-- The kernel `1 - β y / (1 - y)` as a series. -/
def kernelSer (β : K) : PowerSeries K :=
  1 - PowerSeries.C β * geomTail

/-- The constant term of the kernel is `1`. -/
theorem constantCoeff_kernelSer (β : K) : PowerSeries.constantCoeff (kernelSer β) = 1 := by
  simp [kernelSer, geomTail]

/-- The kernel series is not zero. -/
theorem toLaurent_kernelSer_ne_zero (β : K) : toLaurent (kernelSer β) ≠ 0 := fun h => by
  have := congrArg (fun F : LaurentSeries K => F.coeff 0) h
  rw [coeff_zero_toLaurent, constantCoeff_kernelSer] at this
  simp at this

/-- The kernel `1 - β y / (1 - y)`, the ratio of `dζ / ζ` to `dy / y` for `ζ = y (1 - y)^β`. -/
def kernelRat (β : K) : RatFunc K :=
  1 - RatFunc.C β * (RatFunc.X / (1 - RatFunc.X))

/-- The expansion at `0` of the kernel. -/
theorem expandZero_kernelRat (β : K) : expandZero (kernelRat β) = toLaurent (kernelSer β) := by
  rw [kernelRat, kernelSer, map_sub, map_mul, map_one expandZero, map_div₀, map_sub,
    map_one expandZero, expandZero_X, expandZero_C, map_sub, map_mul, map_one toLaurent,
    toLaurent_geomTail, toLaurent,
    HahnSeries.ofPowerSeries_C]

/-- The kernel is not zero. -/
theorem kernelRat_ne_zero (β : K) : kernelRat β ≠ 0 := fun h =>
  toLaurent_kernelSer_ne_zero β (by rw [← expandZero_kernelRat, h, map_zero])

/-- The framing of the second puncture. -/
def nextFraming (β : K) : K :=
  -β / (1 + β)

/-- The expansion at `∞` of the kernel is the multiple `1 + β` of the other kernel. -/
theorem expandInfty_kernelRat (β : K) (hβ : 1 + β ≠ 0) : expandInfty (kernelRat β) =
    HahnSeries.C (1 + β) * toLaurent (kernelSer (nextFraming β)) := by
  have hinv : HahnSeries.single (-1 : ℤ) (1 : K) = (HahnSeries.single (1 : ℤ) (1 : K))⁻¹ := by
    rw [HahnSeries.inv_single, inv_one]
  have hx : HahnSeries.single (1 : ℤ) (1 : K) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have h1 : (1 : LaurentSeries K) - HahnSeries.single 1 1 ≠ 0 := fun h => by
    have := congrArg (fun F : LaurentSeries K => F.coeff 0) h
    simp [HahnSeries.coeff_single_of_ne (show (0 : ℤ) ≠ 1 by omega)] at this
  have h2 : HahnSeries.single (1 : ℤ) (1 : K) - 1 ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 h1).symm
  rw [kernelRat, kernelSer, map_sub, map_mul, map_one expandInfty, map_div₀, map_sub,
    map_one expandInfty, expandInfty_X, expandInfty_C, map_sub toLaurent, map_mul toLaurent,
    map_one toLaurent, toLaurent_geomTail, toLaurent,
    HahnSeries.ofPowerSeries_C, mul_sub, ← mul_assoc, ← map_mul, nextFraming,
    mul_div_cancel₀ _ hβ, map_add, map_one (HahnSeries.C (Γ := ℤ) (R := K)), map_neg, hinv]
  field_simp
  ring

variable [Algebra ℚ K]

/-- The number `[y^n] (1 - y)^(-β n) F`. -/
def framedCoeff (β : K) (n : ℤ) : LaurentSeries K →ₗ[K] K where
  toFun F := (F * toLaurent (powOneSub (-(β * n)))).coeff n
  map_add' F G := by rw [add_mul, HahnSeries.coeff_add]
  map_smul' c F := by
    rw [RingHom.id_apply, ← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul]

/-- The value of `framedCoeff`. -/
theorem framedCoeff_apply (β : K) (n : ℤ) (F : LaurentSeries K) :
    framedCoeff β n F = (F * toLaurent (powOneSub (-(β * n)))).coeff n :=
  rfl

/-- A constant factor leaves `framedCoeff`. -/
theorem framedCoeff_C_mul (β : K) (n : ℤ) (c : K) (F : LaurentSeries K) :
    framedCoeff β n (HahnSeries.C c * F) = c * framedCoeff β n F := by
  rw [HahnSeries.C_mul_eq_smul, map_smul, smul_eq_mul]

/-- The derivative of a power of `1 - y`. -/
theorem theta_powOneSub (a : K) : theta (toLaurent (powOneSub a)) =
    HahnSeries.C (-a) * toLaurent geomTail * toLaurent (powOneSub a) := by
  have h : theta (toLaurent (powOneSub a)) =
      toLaurent (PowerSeries.X * PowerSeries.derivative K (powOneSub a)) := by
    ext n
    rw [coeff_theta, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    rcases lt_or_ge n 0 with hn | hn
    · rw [if_pos hn, if_pos hn, mul_zero]
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [if_neg (by omega), if_neg (by omega), Int.natAbs_natCast, Int.cast_natCast]
      rcases k with _ | k
      · simp
      · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        push_cast
        ring
  rw [h, derivative_powOneSub, ← HahnSeries.ofPowerSeries_C, ← map_mul, ← map_mul]
  congr 1
  rw [show powOneSub a = powOneSub 1 * powOneSub (a - 1) by rw [← powOneSub_add, add_sub_cancel],
    powOneSub_one, mul_assoc (PowerSeries.C (-a)),
    ← mul_assoc geomTail, mul_comm geomTail, one_sub_X_mul_geomTail, mul_left_comm]

/-- **Integration by parts**: the kernel turns the derivative into multiplication by `n`. -/
theorem mul_framedCoeff_kernelSer (β : K) (n : ℤ) (G : LaurentSeries K) :
    (n : K) * framedCoeff β n (toLaurent (kernelSer β) * G) = framedCoeff β n (theta G) := by
  set P := toLaurent (powOneSub (-(β * n))) with hP
  have h := coeff_theta (G * P) n
  rw [theta_mul, theta_powOneSub, neg_neg, HahnSeries.coeff_add, map_mul HahnSeries.C,
    show G * (HahnSeries.C β * HahnSeries.C (n : K) * toLaurent geomTail * P) =
      HahnSeries.C (n : K) * ((HahnSeries.C β * toLaurent geomTail * G) * P) by ring,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul] at h
  simp only [framedCoeff_apply, ← hP, kernelSer, map_sub, map_mul, map_one,
    show toLaurent (PowerSeries.C β) = HahnSeries.C β from HahnSeries.ofPowerSeries_C _, sub_mul,
    one_mul] at h ⊢
  linear_combination -h

/-- The kernel alone gives nothing at a non-zero index. -/
theorem framedCoeff_kernelSer_of_ne [CharZero K] (β : K) {n : ℤ} (hn : n ≠ 0) :
    framedCoeff β n (toLaurent (kernelSer β)) = 0 := by
  have h := mul_framedCoeff_kernelSer β n 1
  rw [mul_one, ← map_one (HahnSeries.C (Γ := ℤ) (R := K)), theta_C, map_zero,
    mul_eq_zero, or_iff_right (Int.cast_ne_zero.2 hn)] at h
  exact h

omit [Algebra ℚ K] in
/-- The derivation `y d/dy` on rational functions, compatible with both expansions. -/
theorem exists_derivative_expand (R : RatFunc K) : ∃ R' : RatFunc K,
    theta (expandZero R) = expandZero R' ∧ theta (expandInfty R) = -expandInfty R' := by
  have hpoly0 : ∀ p : Polynomial K, theta (expandZero (algebraMap _ (RatFunc K) p)) =
      expandZero (algebraMap _ (RatFunc K) (Polynomial.X * Polynomial.derivative p)) := fun p => by
    ext n
    rw [coeff_theta, expandZero_algebraMap, expandZero_algebraMap, PowerSeries.coeff_coe,
      PowerSeries.coeff_coe]
    rcases lt_or_ge n 0 with hn | hn
    · rw [if_pos hn, if_pos hn, mul_zero]
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [if_neg (by omega), if_neg (by omega), Int.natAbs_natCast, Polynomial.coeff_coe,
        Polynomial.coeff_coe, Int.cast_natCast]
      rcases k with _ | k
      · simp
      · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
        push_cast
        ring
  have hpoly1 : ∀ p : Polynomial K, theta (expandInfty (algebraMap _ (RatFunc K) p)) =
      -expandInfty (algebraMap _ (RatFunc K) (Polynomial.X * Polynomial.derivative p)) := fun p => by
    rw [expandInfty_algebraMap, expandInfty_algebraMap]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, mul_add, hp, hq, neg_add]
    | monomial m a =>
      rw [Polynomial.derivative_monomial, Polynomial.X_mul_monomial]
      simp only [polyInfty, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
        HahnSeries.single_pow, one_pow, HahnSeries.C_apply, HahnSeries.single_mul_single, mul_one,
        zero_add]
      ext n
      rw [coeff_theta, HahnSeries.coeff_neg, HahnSeries.coeff_single, HahnSeries.coeff_single]
      rcases m with _ | m
      · simp only [Nat.cast_zero, mul_zero, ite_self, neg_zero]
        split_ifs with h
        · simp [h]
        · simp
      · rw [Nat.add_sub_cancel]
        split_ifs with h
        · rw [h]
          push_cast
          simp
          ring
        · simp
  set N := R.num
  set D := R.denom
  have hD : algebraMap (Polynomial K) (RatFunc K) D ≠ 0 := RatFunc.algebraMap_ne_zero R.denom_ne_zero
  have hR : R * algebraMap _ _ D = algebraMap _ _ N := by
    conv_lhs => rw [← RatFunc.num_div_denom R]
    rw [div_mul_cancel₀ _ hD]
  refine ⟨(algebraMap _ _ (Polynomial.X * Polynomial.derivative N) -
    R * algebraMap _ _ (Polynomial.X * Polynomial.derivative D)) / algebraMap _ _ D, ?_, ?_⟩
  · have e := congrArg (fun r => theta (expandZero r)) hR
    simp only [map_mul expandZero, theta_mul, hpoly0] at e
    rw [map_div₀, map_sub, map_mul expandZero, eq_div_iff ((map_ne_zero expandZero).2 hD)]
    linear_combination e
  · have e := congrArg (fun r => theta (expandInfty r)) hR
    simp only [map_mul expandInfty, theta_mul, hpoly1] at e
    rw [map_div₀, map_sub, map_mul expandInfty, ← neg_div,
      eq_div_iff ((map_ne_zero expandInfty).2 hD)]
    linear_combination e

/-- Two sequences are continued into each other along `β` if one rational function gives both. -/
def IsContinued (β : K) (φ ψ : ℕ → K) : Prop :=
  ∃ R : RatFunc K, ∀ n : ℕ, 0 < n → φ n = framedCoeff β n (expandZero R) ∧
    ψ n = framedCoeff (nextFraming β) n (expandInfty R)

variable {β : K} {φ ψ φ' ψ' : ℕ → K}

/-- The sum of continued pairs. -/
theorem IsContinued.add (h : IsContinued β φ ψ) (h' : IsContinued β φ' ψ') :
    IsContinued β (fun n => φ n + φ' n) fun n => ψ n + ψ' n := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨R', hR'⟩ := h'
  exact ⟨R + R', fun n hn => by
    simp only [map_add, (hR n hn).1, (hR n hn).2, (hR' n hn).1, (hR' n hn).2, and_self]⟩

/-- Pairs that agree on the positive integers are continued together. -/
theorem IsContinued.congr (h : IsContinued β φ ψ) (hφ : ∀ n, 0 < n → φ' n = φ n)
    (hψ : ∀ n, 0 < n → ψ' n = ψ n) : IsContinued β φ' ψ' := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R, fun n hn => ⟨(hφ n hn).trans (hR n hn).1, (hψ n hn).trans (hR n hn).2⟩⟩

/-- The zero pair. -/
theorem IsContinued.zero : IsContinued β (fun _ => 0) fun _ => 0 :=
  ⟨0, fun n _ => by simp only [map_zero, and_self]⟩

/-- A multiple of a continued pair. -/
theorem IsContinued.const_mul (c : K) (h : IsContinued β φ ψ) :
    IsContinued β (fun n => c * φ n) fun n => c * ψ n := by
  obtain ⟨R, hR⟩ := h
  exact ⟨RatFunc.C c * R, fun n hn => by
    simp only [map_mul, expandZero_C, expandInfty_C, framedCoeff_C_mul, (hR n hn).1, (hR n hn).2,
      and_self]⟩

/-- A finite sum of continued pairs. -/
theorem IsContinued.sum {ι : Type*} (s : Finset ι) {f g : ι → ℕ → K}
    (h : ∀ i ∈ s, IsContinued β (f i) (g i)) :
    IsContinued β (fun n => ∑ i ∈ s, f i n) fun n => ∑ i ∈ s, g i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsContinued.zero
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- **Multiplication by the linear form** `β n`, resp. `β' n`, keeps pairs continued. -/
theorem IsContinued.mul_framing (hβ : 1 + β ≠ 0) (h : IsContinued β φ ψ) :
    IsContinued β (fun n => β * n * φ n) fun n => nextFraming β * n * ψ n := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨R', h0, h1⟩ := exists_derivative_expand (R / kernelRat β)
  refine ⟨RatFunc.C β * R', fun n hn => ?_⟩
  have hmul : R = kernelRat β * (R / kernelRat β) := (mul_div_cancel₀ R (kernelRat_ne_zero β)).symm
  constructor
  · show β * (n : K) * φ n = _
    rw [(hR n hn).1, map_mul, expandZero_C, framedCoeff_C_mul, ← h0, ← mul_framedCoeff_kernelSer,
      ← expandZero_kernelRat, ← map_mul, ← hmul, Int.cast_natCast, mul_assoc]
  · show nextFraming β * (n : K) * ψ n = _
    rw [(hR n hn).2, map_mul, expandInfty_C, framedCoeff_C_mul,
      show expandInfty R' = -theta (expandInfty (R / kernelRat β)) by rw [h1, neg_neg],
      map_neg, ← mul_framedCoeff_kernelSer, Int.cast_natCast]
    conv_lhs => rw [hmul, map_mul, expandInfty_kernelRat β hβ, mul_assoc (HahnSeries.C (1 + β)),
      framedCoeff_C_mul]
    rw [nextFraming]
    field_simp

/-- Continued pairs are stable under polynomials in the linear form. -/
theorem IsContinued.mul_polynomial (hβ : 1 + β ≠ 0) (p : Polynomial K) (h : IsContinued β φ ψ) :
    IsContinued β (fun n => p.eval (β * n) * φ n)
      fun n => p.eval (nextFraming β * n) * ψ n := by
  induction p using Polynomial.induction_on generalizing φ ψ with
  | C a => simpa using h.const_mul a
  | add p q hp hq =>
    simp only [Polynomial.eval_add, add_mul]
    exact (hp h).add (hq h)
  | monomial k a ih =>
    refine (ih (h.mul_framing hβ)).congr (fun n _ => ?_) fun n _ => ?_ <;>
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
        pow_succ] <;> ring

/-- The series `κ y^j (1 - y)^(β j)`. -/
def kernelPower (β : K) (j : ℤ) : LaurentSeries K :=
  toLaurent (kernelSer β) * (HahnSeries.single j 1 * toLaurent (powOneSub (β * (j : K))))

/-- These series are dual to the functionals. -/
theorem framedCoeff_kernelPower [CharZero K] (β : K) (j n : ℤ) :
    framedCoeff β n (kernelPower β j) = if n = j then 1 else 0 := by
  have e : framedCoeff β n (kernelPower β j) = framedCoeff β (n - j) (toLaurent (kernelSer β)) := by
    rw [framedCoeff_apply, framedCoeff_apply, kernelPower,
      show toLaurent (kernelSer β) * (HahnSeries.single j 1 * toLaurent (powOneSub (β * (j : K)))) *
          toLaurent (powOneSub (-(β * n))) = HahnSeries.single j 1 * (toLaurent (kernelSer β) *
          (toLaurent (powOneSub (β * (j : K))) * toLaurent (powOneSub (-(β * n))))) by ring,
      ← map_mul toLaurent (powOneSub _), ← powOneSub_add,
      show β * (j : K) + -(β * n) = -(β * ((n - j : ℤ) : K)) by push_cast; ring]
    conv_lhs => rw [show n = (n - j) + j by ring, HahnSeries.coeff_single_mul_add, one_mul]
    simp
  rw [e]
  rcases eq_or_ne n j with rfl | hne
  · rw [if_pos rfl, sub_self, framedCoeff_apply, Int.cast_zero, mul_zero, neg_zero, powOneSub_zero,
      map_one, mul_one, coeff_zero_toLaurent, constantCoeff_kernelSer]
  · rw [if_neg hne, framedCoeff_kernelSer_of_ne β (sub_ne_zero.2 hne)]

/-- A series killed at all positive indices is a combination of these series. -/
theorem exists_eq_sum_kernelPower [CharZero K] (β : K) (F : LaurentSeries K)
    (h : ∀ n : ℕ, 0 < n → framedCoeff β n F = 0) :
    ∃ N : ℕ, F = ∑ j ∈ Finset.Icc (-(N : ℤ)) 0, HahnSeries.C (framedCoeff β j F) * kernelPower β j := by
  set N := (-F.order).toNat with hN
  refine ⟨N, sub_eq_zero.1 ?_⟩
  set F' := F - ∑ j ∈ Finset.Icc (-(N : ℤ)) 0, HahnSeries.C (framedCoeff β j F) * kernelPower β j
    with hF'
  have hzero : ∀ n : ℤ, -(N : ℤ) ≤ n → framedCoeff β n F' = 0 := fun n hn => by
    simp only [hF', map_sub, map_sum, framedCoeff_C_mul, framedCoeff_kernelPower, mul_ite,
      mul_one, mul_zero, sum_ite_eq, Finset.mem_Icc]
    rcases lt_or_ge 0 n with hp | hp
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
      rw [if_neg (by omega), sub_zero, h m (by omega)]
    · rw [if_pos ⟨hn, hp⟩, sub_self]
  have hlow : ∀ n : ℤ, n < -(N : ℤ) → F'.coeff n = 0 := fun n hn => by
    rw [hF', HahnSeries.coeff_sub, HahnSeries.coeff_sum,
      HahnSeries.coeff_eq_zero_of_lt_order (show n < F.order by omega),
      sum_eq_zero fun j hj => ?_, sub_zero]
    rw [Finset.mem_Icc] at hj
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, kernelPower, mul_left_comm, ← map_mul,
      show n = (n - j) + j by ring, HahnSeries.coeff_single_mul_add, one_mul,
      coeff_toLaurent_of_neg _ (by omega), smul_zero]
  by_contra hne
  have hc : F'.coeff F'.order ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.2 hne
  have ho : -(N : ℤ) ≤ F'.order := by
    by_contra hlt
    exact hc (hlow _ (not_le.1 hlt))
  have h0 := hzero _ ho
  rw [framedCoeff_apply, HahnSeries.coeff_mul, sum_eq_single_of_mem (F'.order, 0)] at h0
  · rw [coeff_zero_toLaurent, constantCoeff_powOneSub, mul_one] at h0
    exact hc h0
  · rw [Finset.mem_antidiagonal]
    exact ⟨hc, by rw [HahnSeries.mem_support, coeff_zero_toLaurent, constantCoeff_powOneSub]
                  exact one_ne_zero, add_zero _⟩
  · rintro ⟨a, b⟩ hab hne'
    obtain ⟨ha, hb, hsum⟩ := Finset.mem_antidiagonal.1 hab
    have h1 : F'.order ≤ a := HahnSeries.order_le_of_coeff_ne_zero ha
    have h2 : (0 : ℤ) ≤ b := by
      by_contra hb'
      exact hb (coeff_toLaurent_of_neg _ (not_le.1 hb'))
    exact absurd (Prod.ext (by simp only at hsum ⊢; omega) (by simp only at hsum ⊢; omega)) hne'

/-- A rational function that is a combination of `y^i (1 - y)^(β (i - N))` has only the term
`i = N`. -/
theorem eq_zero_of_expandZero_eq_sum [CharZero K] (hβ : ∀ r : ℚ, β ≠ r) (S : RatFunc K) (N : ℕ)
    (c : ℕ → K) (h : expandZero S = ∑ i ∈ Finset.range (N + 1), HahnSeries.C (c i) *
      (HahnSeries.single (i : ℤ) 1 * toLaurent (powOneSub (β * ((i : K) - N))))) :
    ∀ i < N, c i = 0 := by
  set P := S.num
  set Q := S.denom
  have hQ : algebraMap (Polynomial K) (RatFunc K) Q ≠ 0 :=
    RatFunc.algebraMap_ne_zero S.denom_ne_zero
  have hS : toLaurent (P : PowerSeries K) = expandZero S * toLaurent (Q : PowerSeries K) := by
    rw [← expandZero_algebraMap, ← expandZero_algebraMap, ← map_mul]
    conv_rhs => rw [← RatFunc.num_div_denom S, div_mul_cancel₀ _ hQ]
  set p : ℕ → Polynomial K := fun i =>
    (if i = N then -P else 0) + Q * Polynomial.C (c i) * Polynomial.X ^ i with hp
  have hsum : ∑ i ∈ Finset.range (N + 1), (p i : PowerSeries K) *
      powOneSub (β * ((i : K) - N)) = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    have e : ∀ i, (p i : PowerSeries K) * powOneSub (β * ((i : K) - N)) =
        (if i = N then -(P : PowerSeries K) else 0) +
          (Q : PowerSeries K) * PowerSeries.C (c i) * PowerSeries.X ^ i *
            powOneSub (β * ((i : K) - N)) := fun i => by
      rw [hp]
      simp only [Polynomial.coe_add, add_mul, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X]
      rcases eq_or_ne i N with rfl | hi
      · simp
      · simp [hi]
    rw [sum_congr rfl fun i _ => e i, sum_add_distrib, sum_ite_eq' , if_pos (by simp), map_add,
      map_neg, map_zero, map_sum]
    change -toLaurent (P : PowerSeries K) + _ = 0
    rw [hS, h, sum_mul, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    simp only [map_mul, map_pow, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X,
      HahnSeries.single_pow, one_pow, nsmul_one]
    ring
  intro i hi
  have hpi := eq_zero_of_sum_mul_powOneSub (Finset.range (N + 1)) p (fun i => β * ((i : K) - N))
    (fun s _ t _ hst z hz => by
      refine hβ ((z : ℚ) / ((s : ℚ) - t)) ?_
      have hst' : (s : K) - t ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hst)
      push_cast
      rw [eq_div_iff hst']
      linear_combination hz) hsum i (Finset.mem_range.2 (by omega))
  rw [hp] at hpi
  simpa [hi.ne, RatFunc.denom_ne_zero, Q] using hpi

/-- **The first sequence determines the second** if `β` is not rational. -/
theorem IsContinued.eq_zero (hβ : ∀ r : ℚ, β ≠ r) (h : IsContinued β φ ψ)
    (h0 : ∀ n, 0 < n → φ n = 0) : ∀ n, 0 < n → ψ n = 0 := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  obtain ⟨R, hR⟩ := h
  set F := expandZero R with hF
  obtain ⟨N, hN⟩ := exists_eq_sum_kernelPower β F fun n hn => by rw [← (hR n hn).1, h0 n hn]
  set c : ℕ → K := fun i => framedCoeff β ((i : ℤ) - N) F with hc
  have hreindex : F = ∑ i ∈ Finset.range (N + 1),
      HahnSeries.C (c i) * kernelPower β ((i : ℤ) - N) := by
    conv_lhs => rw [hN]
    refine sum_bij' (fun j _ => (j + N).toNat) (fun i _ => (i : ℤ) - N) (fun j hj => ?_)
      (fun i hi => ?_) (fun j hj => ?_) (fun i hi => ?_) fun j hj => ?_ <;>
      simp only [Finset.mem_Icc, Finset.mem_range] at * <;> try omega
    simp only [hc, show (((j + N).toNat : ℕ) : ℤ) - N = j by omega]
  have hS : expandZero (RatFunc.X ^ N * R / kernelRat β) = ∑ i ∈ Finset.range (N + 1),
      HahnSeries.C (c i) *
        (HahnSeries.single (i : ℤ) 1 * toLaurent (powOneSub (β * ((i : K) - N)))) := by
    rw [map_div₀, map_mul, map_pow, expandZero_X, expandZero_kernelRat, ← hF, hreindex,
      HahnSeries.single_pow, one_pow, nsmul_one, mul_sum, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [kernelPower, ← div_eq_mul_inv, div_eq_iff (toLaurent_kernelSer_ne_zero β)]
    rw [show HahnSeries.single ((i : ℤ)) (1 : K) =
      HahnSeries.single (N : ℤ) 1 * HahnSeries.single ((i : ℤ) - N) 1 by
        rw [HahnSeries.single_mul_single, mul_one]; congr 1; ring_nf]
    push_cast
    ring
  have hzero := eq_zero_of_expandZero_eq_sum hβ _ N c hS
  have hRc : R = RatFunc.C (c N) * kernelRat β := expandZero.injective (by
    rw [← hF, hreindex, map_mul, expandZero_kernelRat, expandZero_C,
      sum_eq_single_of_mem N (by simp) fun i hi hne => by
        rw [hzero i (by simp only [Finset.mem_range] at hi; omega), map_zero, zero_mul]]
    simp [kernelPower])
  have hβ1 : 1 + β ≠ 0 := fun hb => hβ (-1) (by push_cast; linear_combination hb)
  intro n hn
  rw [(hR n hn).2, hRc, map_mul, expandInfty_kernelRat β hβ1, expandInfty_C, framedCoeff_C_mul,
    framedCoeff_C_mul, framedCoeff_kernelSer_of_ne _ (Int.natCast_ne_zero.2 hn.ne'), mul_zero,
    mul_zero]

end TopologicalVertex.Continuation
