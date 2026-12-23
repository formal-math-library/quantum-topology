import Canon.Lemmas.StateIntegral.CoefficientField
import Canon.Lemmas.StateIntegral.Growth
import Canon.Lemmas.StateIntegral.PhiContinuation

/-!
# Residue terms of a state integral as exponentials of Rogers dilogarithms

At a root of `g(z) = 1` the exponential of the closed exponent of the integrand is an element of
the coefficient field times the exponential of a rational multiple of the Rogers dilogarithm of an
algebraic number off the rays `(-∞, 0]` and `[1, ∞)`.

## Main results

* `StateIntegral.exists_rogersTerm_right`, `StateIntegral.exists_rogersTerm_left`
* `StateIntegral.summand_mem`, `StateIntegral.stateSum_mem`
* `StateIntegral.exists_evaluation_form`
-/

noncomputable section

open Complex Finset
open scoped Real

namespace StateIntegral

variable {A B M N : ℕ}

/-- A number which is a coefficient times the exponential of a rational multiple of a Rogers
dilogarithm of an algebraic number off the two rays. -/
def IsRogersTerm (A B M N : ℕ) (t : ℂ) : Prop :=
  ∃ (c z : ℂ) (r : ℚ), c ∈ coefficientField A B M N ∧ IsAlgebraic ℚ z ∧ z ∈ slitPlane ∧
    1 - z ∈ slitPlane ∧
      t = c * exp (I / (2 * π * M * N) * ((r : ℂ) * (rogersDilogAt z (log z) + (π : ℂ) ^ 2 / 6)))

/-- A multiple of a Rogers term by an element of the coefficient field is a Rogers term. -/
theorem IsRogersTerm.mul_left {t a : ℂ} (h : IsRogersTerm A B M N t)
    (ha : a ∈ coefficientField A B M N) : IsRogersTerm A B M N (a * t) := by
  obtain ⟨c, z, r, hc, hz, hs, hs', rfl⟩ := h
  exact ⟨a * c, z, r, mul_mem ha hc, hz, hs, hs', (mul_assoc _ _ _).symm⟩

/-- Up to a coefficient the closed exponent is its dilogarithmic part. -/
theorem exists_exp_closedExponent_eq_mul (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hA : 0 < A) (hB : 0 < B) {z x : ℂ} (hz : gluingFunction A B z = 1)
    (hv : dualVar M N x = z ∨ dualVar M N x = z⁻¹) :
    ∃ c : ℂ, c ∈ coefficientField A B M N ∧ exp (closedExponent M N x) = c *
      exp (I / (2 * π * M * N) *
        (x ^ 2 / 2 + x * log (1 - dualVar M N x) - dilog (dualVar M N x))) := by
  set v := dualVar M N x with hvdef
  have hz0 := ne_zero_of_gluingFunction_eq_one hA hz
  have hz1 := ne_one_of_gluingFunction_eq_one hB hz
  obtain ⟨rz, rz'⟩ := hasCoefficientRoot_of_gluing (A := A) (B := B) hM hN hz
  have hroot : HasCoefficientRoot A B M N (1 - v) ∧ 1 - v ≠ 0 := by
    rcases hv with h | h <;> rw [h]
    · exact ⟨rz', sub_ne_zero.2 hz1.symm⟩
    · refine ⟨?_, sub_ne_zero.2 fun h1 => hz1 (by rw [← inv_inv z, ← h1, inv_one])⟩
      have := ((hasCoefficientRoot_neg_one (A := A) (B := B) hM hN).mul rz').mul rz.inv
      convert this using 1
      field_simp
      ring
  refine ⟨exp (π * I * ((M : ℂ) ^ 2 + (N : ℂ) ^ 2) / (12 * M * N)) *
    exp (log (1 - v) * (((M : ℂ) + N) / (2 * M * N) - 1)) *
    exp (∑ j ∈ Ico 1 M, log (1 - rootOfUnity N M ^ j * rootVar M N x) * ((j : ℂ) / M)) *
    exp (∑ j ∈ Ico 1 N, log (1 - rootOfUnity M N ^ j * rootVar N M x) * ((j : ℂ) / N)), ?_, ?_⟩
  · refine mul_mem (mul_mem (mul_mem ?_ ?_) ?_) ?_
    · refine exp_mem_of_eq
        (exp_rat_pi_I_mem (((M : ℚ) ^ 2 + (N : ℚ) ^ 2) / (12 * M * N))) ?_
      push_cast
      ring
    · refine exp_mem_of_eq (hroot.1.exp_mem hroot.2 hM hN (exp_log hroot.2)
        (2 * M + 2 * N - 4 * M * N)) ?_
      have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
      have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      push_cast
      field_simp
      ring
    · exact exp_rootSum_mem hM hN hB (Or.inr rfl) hM rfl hMN.symm hz hz0
        (by rwa [rootVar_pow N hM])
    · refine exp_rootSum_mem hM hN hB (Or.inl rfl) hN (mul_comm N M) hMN hz hz0 ?_
      rw [rootVar_pow M hN, dualVar, add_comm N M]
      exact hv
  · simp only [← exp_add, closedExponent, hvdef]
    congr 1
    ring

/-- A number `v` of modulus at most `1` with `(1 - v) ^ B = ± v ^ α` is off the two rays. -/
theorem mem_slitPlane_of_relation (hB : 0 < B) {α : ℕ} {v : ℂ} (hv0 : v ≠ 0) (hv : ‖v‖ ≤ 1)
    (h : ((1 - v) ^ B) ^ 2 = (v ^ α) ^ 2) : v ∈ slitPlane ∧ 1 - v ∈ slitPlane := by
  constructor
  · by_contra hneg
    simp only [mem_slitPlane_iff, not_or, not_lt, not_not] at hneg
    obtain ⟨hre, him⟩ := hneg
    have hre' : v.re < 0 := lt_of_le_of_ne hre fun h0 => hv0 (Complex.ext h0 him)
    have h1 : 1 < ‖1 - v‖ :=
      lt_of_lt_of_le (by simp; linarith) (re_le_norm (1 - v))
    have h3 := congrArg norm h
    simp only [norm_pow] at h3
    exact absurd h3 (ne_of_gt
      ((pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg v) hv)).trans_lt
        (one_lt_pow₀ (one_lt_pow₀ h1 hB.ne') two_ne_zero)))
  · rw [mem_slitPlane_iff]
    by_contra hneg
    simp only [not_or, not_lt, not_not, sub_re, one_re, sub_im, one_im, zero_sub, neg_eq_zero,
      sub_nonpos] at hneg
    have h1 : v.re = 1 := le_antisymm ((re_le_norm v).trans hv) hneg.1
    have h2 : v = 1 := Complex.ext (by simpa using h1) (by simpa using hneg.2)
    simp [h2, zero_pow hB.ne'] at h

/-- The dilogarithmic part of a term, up to a coefficient. -/
theorem exists_mul_exp_rogers (hM : 0 < M) (hN : 0 < N) {α : ℕ} {v y : ℂ}
    (hva : HasCoefficientRoot A B M N v) (hv0 : v ≠ 0) (hv1 : 1 - v ≠ 0) (hy : exp (-y) ^ 2 = v ^ 2)
    (h : ((1 - v) ^ B) ^ 2 = (v ^ α) ^ 2) (σ : ℤ) :
    ∃ c : ℂ, c ∈ coefficientField A B M N ∧
      exp (I / (2 * π * M * N) *
          (σ * ((α : ℂ) / 2 * y ^ 2 + B * y * log (1 - v) - B * dilog v))) =
        c * exp (I / (2 * π * M * N) *
          ((-(σ * B) : ℚ) * (rogersDilogAt v (log v) + (π : ℂ) ^ 2 / 6))) := by
  set l : ℂ := log v with hl
  set l₁ : ℂ := log (1 - v) with hl₁
  obtain ⟨m, hm⟩ : ∃ m : ℤ, y = -l + m * (π * I) := by
    have e : exp (2 * (-y - l)) = 1 := by
      rw [mul_sub, exp_sub, show (2 : ℂ) * -y = ((2 : ℕ) : ℂ) * -y by norm_num, exp_nat_mul, hy,
        show (2 : ℂ) * l = ((2 : ℕ) : ℂ) * l by norm_num, exp_nat_mul, hl, exp_log hv0,
        div_self (pow_ne_zero 2 hv0)]
    obtain ⟨m, hm⟩ := exp_eq_one_iff.1 e
    exact ⟨-m, by push_cast; linear_combination -hm / 2⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (B : ℂ) * l₁ = α * l + k * (π * I) := by
    have e : exp (2 * ((B : ℂ) * l₁ - α * l)) = 1 := by
      rw [show (2 : ℂ) * ((B : ℂ) * l₁ - α * l) =
        ((2 : ℕ) : ℂ) * ((B : ℂ) * l₁) - ((2 : ℕ) : ℂ) * ((α : ℂ) * l) by push_cast; ring, exp_sub]
      simp only [exp_nat_mul, hl, hl₁, exp_log hv0, exp_log hv1]
      rw [h, div_self (pow_ne_zero 2 (pow_ne_zero α hv0))]
    obtain ⟨k, hk⟩ := exp_eq_one_iff.1 e
    exact ⟨k, by linear_combination hk / 2⟩
  have key : (α : ℂ) / 2 * y ^ 2 + B * y * l₁ - B * dilog v =
      -(B : ℂ) * (rogersDilogAt v (log v) + (π : ℂ) ^ 2 / 6) - k * (π * I) / 2 * l +
        (π : ℂ) ^ 2 * (-(α : ℂ) * m ^ 2 / 2 - m * k) := by
    rw [rogersDilogAt, ← hl, ← hl₁, hm]
    linear_combination (-l + m * (π * I) + l / 2) * hk +
      ((α : ℂ) * m ^ 2 / 2 + m * k) * π ^ 2 * I_sq
  refine ⟨exp (((σ * k / (4 * M * N) : ℚ) : ℂ) * l) *
    exp (((σ * (-(α : ℚ) * m ^ 2 / 2 - m * k) / (2 * M * N) : ℚ) : ℂ) * (π * I)),
    mul_mem (exp_mem_of_eq (hva.exp_mem hv0 hM hN (exp_log hv0) (σ * k)) (by push_cast; ring))
      (exp_rat_pi_I_mem _), ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [key, ← exp_add, ← exp_add]
  congr 1
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- The term of a root on the right: there the quantum dilogarithm is the exponential of the
closed exponent. -/
theorem exists_rogersTerm_right (hA : 0 < A) (hAB : A < B) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) {x : ℂ} (hre : 0 ≤ x.re)
    (hg : gluingFunction A B ((-1) ^ (M + N) * exp x) = 1) :
    IsRogersTerm A B M N
      (exp (B * closedExponent M N x - I * A * x ^ 2 / (4 * π * M * N))) := by
  have hB : 0 < B := hA.trans hAB
  set z₀ : ℂ := (-1) ^ (M + N) * exp x with hz₀
  set v := dualVar M N x with hv
  have hvz : v * z₀ = 1 := by
    rw [hv, dualVar, hz₀, mul_mul_mul_comm, ← pow_add, ← exp_add, neg_add_cancel, exp_zero]
    simp [← two_mul, pow_mul]
  have hv0 : v ≠ 0 := left_ne_zero_of_mul_eq_one hvz
  have hvn : ‖v‖ ≤ 1 := by
    rw [hv, norm_dualVar]; exact Real.exp_le_one_iff.2 (by linarith)
  have hinv : v = z₀⁻¹ := eq_inv_of_mul_eq_one_left hvz
  have hrel := pow_eq_of_gluingFunction_eq_one hB hg
  have hv1 : v ≠ 1 := fun h0 => ne_one_of_gluingFunction_eq_one hB hg (by
    rwa [h0, one_mul] at hvz)
  have hsq2 : ((1 - v) ^ B) ^ 2 = (v ^ (B - A)) ^ 2 := by
    have e1 : 1 - v = -v * (1 - z₀) := by linear_combination -hvz
    have e2 : v ^ B = v ^ (B - A) * v ^ A := by rw [← pow_add, Nat.sub_add_cancel hAB.le]
    rw [e1, mul_pow, ← hrel, neg_pow v B, e2]
    calc ((-1) ^ B * (v ^ (B - A) * v ^ A) * (-z₀) ^ A) ^ 2
        = (((-1 : ℂ) ^ B) ^ 2 * ((-1 : ℂ) ^ A) ^ 2) *
            ((v ^ (B - A)) ^ 2 * ((v * z₀) ^ A) ^ 2) := by
          rw [neg_pow z₀ A, mul_pow v z₀]; ring
      _ = (v ^ (B - A)) ^ 2 := by
          rcases neg_one_pow_eq_or ℂ B with h | h <;>
            rcases neg_one_pow_eq_or ℂ A with h' | h' <;>
              simp [hvz, h, h']
  have hy : exp (-x) ^ 2 = v ^ 2 := by
    rw [hv, dualVar, mul_pow, ← pow_mul, mul_comm (M + N), pow_mul, neg_one_sq, one_pow, one_mul]
  obtain ⟨c₁, hc₁, e₁⟩ :=
    exists_exp_closedExponent_eq_mul hM hN hMN hA hB hg (x := x) (Or.inr hinv)
  obtain ⟨c₂, hc₂, e₂⟩ := exists_mul_exp_rogers (A := A) (B := B) hM hN
    (hinv ▸ (hasCoefficientRoot_of_gluing hM hN hg).1.inv) hv0 (sub_ne_zero.2 hv1.symm) hy hsq2 1
  obtain ⟨s1, s2⟩ := mem_slitPlane_of_relation hB hv0 hvn hsq2
  refine ⟨c₁ ^ B * c₂, v, -(((1 : ℤ) : ℚ) * B), mul_mem (pow_mem hc₁ B) hc₂,
    hinv ▸ (isAlgebraic_of_gluingFunction_eq_one hA hB hg).inv, s1, s2, ?_⟩
  rw [sub_eq_add_neg, exp_add, exp_nat_mul, e₁, mul_pow, ← exp_nat_mul, mul_assoc (c₁ ^ B),
    mul_assoc (c₁ ^ B) c₂, ← exp_add, ← hv, ← e₂]
  congr 2
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [Nat.cast_sub hAB.le]
  push_cast
  field_simp
  ring

/-- The term of a root on the left: there the inversion formula gives the exponent. -/
theorem exists_rogersTerm_left (hA : 0 < A) (hAB : A < B) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) {x : ℂ} (hre : x.re ≤ 0)
    (hg : gluingFunction A B ((-1) ^ (M + N) * exp x) = 1) :
    IsRogersTerm A B M N
      (exp (B * (π * I * ((M : ℂ) ^ 2 + (N : ℂ) ^ 2) / (12 * M * N) +
          I * x ^ 2 / (4 * π * M * N) - closedExponent M N (-x)) -
        I * A * x ^ 2 / (4 * π * M * N))) := by
  have hB : 0 < B := hA.trans hAB
  set y : ℂ := -x with hy'
  set z₀ : ℂ := (-1) ^ (M + N) * exp x with hz₀
  set v := dualVar M N y with hv
  have hvz : v = z₀ := by rw [hv, dualVar, hy', neg_neg, hz₀]
  have hv0 : v ≠ 0 := hvz ▸ ne_zero_of_gluingFunction_eq_one hA hg
  have hvn : ‖v‖ ≤ 1 := by
    rw [hv, norm_dualVar, hy']; exact Real.exp_le_one_iff.2 (by simpa using hre)
  have hv1 : v ≠ 1 := hvz ▸ ne_one_of_gluingFunction_eq_one hB hg
  have hsq2 : ((1 - v) ^ B) ^ 2 = (v ^ A) ^ 2 := by
    rw [hvz, ← pow_eq_of_gluingFunction_eq_one hB hg, ← pow_mul, mul_comm, pow_mul, neg_sq,
      ← pow_mul, mul_comm, pow_mul]
  have hy : exp (-y) ^ 2 = v ^ 2 := by
    rw [hv, dualVar, mul_pow, ← pow_mul, mul_comm (M + N), pow_mul, neg_one_sq, one_pow, one_mul]
  obtain ⟨c₁, hc₁, e₁⟩ :=
    exists_exp_closedExponent_eq_mul hM hN hMN hA hB hg (x := y) (Or.inl hvz)
  obtain ⟨c₂, hc₂, e₂⟩ := exists_mul_exp_rogers (A := A) (B := B) hM hN
    (hvz ▸ (hasCoefficientRoot_of_gluing hM hN hg).1) hv0 (sub_ne_zero.2 hv1.symm) hy hsq2 (-1)
  obtain ⟨s1, s2⟩ := mem_slitPlane_of_relation hB hv0 hvn hsq2
  set κ : ℂ := π * I * ((M : ℂ) ^ 2 + (N : ℂ) ^ 2) / (12 * M * N) with hκdef
  have hκ : exp κ ∈ coefficientField A B M N := by
    refine exp_mem_of_eq (exp_rat_pi_I_mem (((M : ℚ) ^ 2 + (N : ℚ) ^ 2) / (12 * M * N))) ?_
    rw [hκdef]
    push_cast
    ring
  refine ⟨exp κ ^ B * (c₁⁻¹) ^ B * c₂, v, -(((-1 : ℤ) : ℚ) * B),
    mul_mem (mul_mem (pow_mem hκ B) (pow_mem (inv_mem hc₁) B)) hc₂,
    hvz ▸ isAlgebraic_of_gluingFunction_eq_one hA hB hg, s1, s2, ?_⟩
  rw [mul_assoc (exp κ ^ B * (c₁⁻¹) ^ B), ← e₂]
  have hsplit : ∀ p q r : ℂ, exp (B * (κ + p - q) - r) =
      exp κ ^ B * (exp q)⁻¹ ^ B * exp (B * p - r) := fun p q r => by
    rw [← exp_neg, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
    ring_nf
  rw [hsplit, e₁, mul_inv, mul_pow, ← hv]
  have hcomb : ∀ p r u k d : ℂ, exp (-((B : ℂ) * p) + r) = exp u →
      k * (d * (exp p)⁻¹ ^ B) * exp r = k * d * exp u := fun p r u k d h => by
    rw [← h, exp_add, ← exp_neg, ← exp_nat_mul, mul_neg]; ring
  apply hcomb
  congr 1
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [hy']
  push_cast
  field_simp
  ring

/-- A summand at an argument whose `n`th power is a root of `g = 1` lies in the field. -/
theorem summand_mem {n : ℕ} (hn : n = N ∨ n = M) {x q : ℂ} (hx : gluingFunction A B (x ^ n) = 1)
    (hq : q ∈ coefficientField A B M N) (k : ℤ) :
    summand A B x q k ∈ coefficientField A B M N := by
  have hx' := self_mem_coefficientField hn hx
  have hg : ∀ u ∈ coefficientField A B M N, gluingFunction A B u ∈ coefficientField A B M N :=
    fun u hu => div_mem (pow_mem (neg_mem hu) A) (pow_mem (sub_mem (one_mem _) hu) B)
  rcases k with k | k
  · exact prod_mem fun j _ => hg _ (mul_mem hx' (zpow_mem hq _))
  · exact inv_mem (prod_mem fun j _ => hg _ (mul_mem hx' (zpow_mem hq _)))

/-- The state sum at the roots of a root of `g = 1` lies in the field. -/
theorem stateSum_mem {P Q : ℤ} {x y : ℂ} (hx : gluingFunction A B (x ^ N) = 1)
    (hy : gluingFunction A B (y ^ M) = 1) :
    stateSum A B M N P Q x y ∈ coefficientField A B M N :=
  sum_mem fun _ _ => mul_mem (summand_mem (Or.inl rfl) hx (rootOfUnity_mem M N) _)
    (summand_mem (Or.inr rfl) hy (rootOfUnity_mem N M) _)

/-- An integral which is a finite sum of Rogers terms has the form of the evaluation
statement. -/
theorem exists_evaluation_form {ι : Type*} (hA : 0 < A) (hAB : A < B) (hM : 0 < M) (hN : 0 < N)
    (T : Finset ι) (t : ι → ℂ) (ht : ∀ i ∈ T, IsRogersTerm A B M N (t i))
    (hval : ∀ ε : ℝ, 0 < ε → ε < (√((M : ℝ) / N) + (√((M : ℝ) / N))⁻¹) / 2 →
      value A B √((M : ℝ) / N) ε = ∑ i ∈ T, t i) :
    let b : ℝ := √((M : ℝ) / N)
    ∃ (m n : ℕ) (c : Fin m → ℂ) (z : Fin m → Fin n → ℂ) (r : Fin m → Fin n → ℚ),
      (∀ j, IsAlgebraic ℚ (c j) ∧ c j ∈ coefficientField A B M N) ∧
      (∀ j l, IsAlgebraic ℚ (z j l) ∧ z j l ∈ slitPlane ∧ 1 - z j l ∈ slitPlane) ∧
      ∀ ε : ℝ, 0 < ε → ε < (b + b⁻¹) / 2 →
        MeasureTheory.Integrable (integrand A B b ε) ∧
          value A B b ε = ∑ j, c j *
            exp (I / (2 * π * M * N) * ∑ l, (r j l : ℂ) *
              (rogersDilogAt (z j l) (log (z j l)) + (π : ℂ) ^ 2 / 6)) := by
  intro b
  choose! c z r hc hz hs hs' he using ht
  let e := T.equivFin.symm
  refine ⟨T.card, 1, fun j => c (e j), fun j _ => z (e j), fun j _ => r (e j),
    fun j => ⟨isAlgebraic_of_mem_coefficientField hA (hA.trans hAB) hM hN (hc _ (e j).2),
      hc _ (e j).2⟩,
    fun j _ => ⟨hz _ (e j).2, hs _ (e j).2, hs' _ (e j).2⟩, fun ε h1 h2 => ?_⟩
  have hb : 0 < b := by positivity
  refine ⟨integrable_integrand hA hAB hb h1 h2, ?_⟩
  rw [hval ε h1 h2, ← sum_coe_sort T, ← e.sum_comp]
  refine sum_congr rfl fun j _ => ?_
  rw [he _ (e j).2]
  simp

end StateIntegral
