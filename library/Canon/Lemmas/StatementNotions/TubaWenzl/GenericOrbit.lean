/-
The eigenvalues of a braiding with unexceptional parameters from monoidal invariants.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.EigenvalueOrbit

/-!
# Monoidal invariants for unexceptional parameters

* `StatementNotions.SameOrbit`: two triples agree up to a common sign and a common inversion.
* `StatementNotions.IsUnexceptional`: the parameter `r` is none of eight small powers of `q` up to
  sign.
* `StatementNotions.sameOrbit_of_invariantEquations`: then the three monoidal invariants determine the
  eigenvalues up to a common sign and a common inversion.
-/

namespace StatementNotions

open TubaWenzl

/-- The second triple is the first up to a common sign and a common inversion. -/
def SameOrbit (a b c a' b' c' : ℂ) : Prop :=
  a' = a ∧ b' = b ∧ c' = c ∨ a' = a⁻¹ ∧ b' = b⁻¹ ∧ c' = c⁻¹ ∨
    a' = -a ∧ b' = -b ∧ c' = -c ∨ a' = -a⁻¹ ∧ b' = -b⁻¹ ∧ c' = -c⁻¹

/-- The first two scalars may change places in both triples. -/
theorem SameOrbit.swap {a b c a' b' c' : ℂ} (h : SameOrbit a b c a' b' c') :
    SameOrbit b a c b' a' c' :=
  h.imp and_left_comm.1 (.imp and_left_comm.1 (.imp and_left_comm.1 and_left_comm.1))

/-- The second triple may be multiplied by a sign. -/
theorem SameOrbit.sign_mul {a b c a' b' c' s : ℂ} (hs : s = 1 ∨ s = -1)
    (h : SameOrbit a b c a' b' c') : SameOrbit a b c (s * a') (s * b') (s * c') := by
  rcases hs with rfl | rfl
  · simpa only [one_mul] using h
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp only [SameOrbit, neg_one_mul, neg_neg, and_self, true_or, or_true]

/-- The number `r` is up to sign none of `1`, `q` and `q⁻¹`, and it is neither `-q ^ 3` nor the
inverse of `q ^ 3`. -/
structure IsUnexceptional (q r : ℂ) : Prop where
  /-- The number `r` is no sign. -/
  sq_ne_one : r ^ 2 ≠ 1
  /-- It is not `q` up to sign. -/
  sq_ne_sq : r ^ 2 ≠ q ^ 2
  /-- It is not the inverse of `q` up to sign. -/
  sq_mul_sq_ne_one : r ^ 2 * q ^ 2 ≠ 1
  /-- It is not `-q ^ 3`. -/
  ne_neg_pow_three : r ≠ -q ^ 3
  /-- It is not the inverse of `q ^ 3`. -/
  mul_pow_three_ne_one : r * q ^ 3 ≠ 1

/-- A number that is no power of `q` up to sign is unexceptional. -/
theorem isUnexceptional_of_forall_ne {q r : ℂ} (hr : ∀ n : ℤ, r ≠ q ^ n ∧ r ≠ -q ^ n) :
    IsUnexceptional q r := by
  have h : ∀ n : ℤ, r ^ 2 ≠ (q ^ n) ^ 2 := fun n e =>
    (sq_eq_sq_iff_eq_or_eq_neg.1 e).elim (hr n).1 (hr n).2
  refine ⟨by simpa using h 0, by simpa using h 1, fun e => h (-1) ?_, (hr 3).2, fun e =>
    (hr (-3)).1 ?_⟩
  · rw [zpow_neg_one, inv_pow]
    exact eq_inv_of_mul_eq_one_left e
  · rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left e

/-- **The monoidal invariants determine the eigenvalues up to sign and inversion**, when `r` is
unexceptional. -/
theorem sameOrbit_of_invariantEquations {q r γ q' r' γ' d G H : ℂ}
    (h : InvariantEquations q r γ d G H) (h' : InvariantEquations q' r' γ' d G H)
    (hr : IsUnexceptional q r) :
    SameOrbit (γ * q) (-γ * q⁻¹) (γ * r⁻¹) (γ' * q') (-γ' * q'⁻¹) (γ' * r'⁻¹) := by
  have hq0 := h.q_ne
  have hr0 := h.r_ne
  have hq'0 := h'.q_ne
  have hl := h.loop
  have hl' := h'.loop
  have hL0 : γ ^ 2 * d - 1 ≠ 0 := fun e => by
    rw [e, zero_mul, eq_comm, sub_eq_zero] at hl
    exact hr.sq_ne_one (by rw [sq]; nth_rw 2 [hl]; exact mul_inv_cancel₀ hr0)
  have hL : (γ ^ 2 * d - 1) ^ 2 ≠ 1 := fun e => by
    have e2 : (q - q⁻¹) ^ 2 = (r - r⁻¹) ^ 2 := by rw [← hl, mul_pow, e, one_mul]
    have : (r ^ 2 - q ^ 2) * (r ^ 2 * q ^ 2 - 1) = 0 := by
      field_simp at e2
      linear_combination -e2
    exact (mul_eq_zero.1 this).elim (fun e => hr.sq_ne_sq (sub_eq_zero.1 e))
      fun e => hr.sq_mul_sq_ne_one (sub_eq_zero.1 e)
  -- the squares of `γ` and `γ'` agree
  have hγ : γ' ^ 2 = γ ^ 2 := by
    have hg : (γ' ^ 2 - γ ^ 2) * (γ' ^ 2 + γ ^ 2) = 0 := by
      linear_combination h'.gamma_pow - h.gamma_pow
    refine (mul_eq_zero.1 hg).elim sub_eq_zero.1 fun e => ?_
    exfalso
    have hd : γ ^ 2 * d ≠ 0 := fun z => hL (by rw [z]; norm_num)
    have eG := h'.first_sq
    rw [show γ' ^ 2 * d = -(γ ^ 2 * d) by linear_combination d * e, h.first_sq] at eG
    have eS := h.second_sub
    generalize γ ^ 2 * d = D at hl hd eG eS
    have eH : H = D ^ 2 + 1 := by
      apply mul_left_cancel₀ (mul_ne_zero (show (4 : ℂ) ≠ 0 by norm_num) hd)
      linear_combination (-1 / 2 : ℂ) * eG
    have eD : (q + q⁻¹) ^ 2 = 2 - D := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hd)
      linear_combination eS - (q + q⁻¹) ^ 2 * eH
    have e3 : (r + q ^ 3) * (r * q ^ 3 - 1) = 0 := by
      have : r - r⁻¹ = -(q ^ 3 - q⁻¹ ^ 3) := by
        linear_combination -hl + (q - q⁻¹) * eD - (q - q⁻¹) * mul_inv_cancel₀ hq0
      field_simp at this
      linear_combination this
    exact (mul_eq_zero.1 e3).elim (fun e => hr.ne_neg_pow_three (eq_neg_of_add_eq_zero_left e))
      fun e => hr.mul_pow_three_ne_one (sub_eq_zero.1 e)
  have hs := h'.second_sub
  have hf := h'.first
  rw [hγ] at hl' hs hf
  -- the sums of `q` and its inverse agree up to sign, and so do those of `r`
  obtain ⟨ε, hε, hqε⟩ : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ q' + q'⁻¹ = ε * (q + q⁻¹) := by
    have hne : H - (γ ^ 2 * d - 1) ^ 2 ≠ 0 := fun e =>
      hL (by linear_combination (-1 / 2 : ℂ) * (q + q⁻¹) ^ 2 * e + (1 / 2 : ℂ) * h.second_sub)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (mul_left_cancel₀ hne (hs.trans h.second_sub.symm))
      with e | e
    · exact ⟨1, .inl rfl, by rw [e, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [e, neg_one_mul]⟩
  have hrε : r' + r'⁻¹ = ε * (r + r⁻¹) :=
    mul_left_cancel₀ hL0 (by linear_combination -hf + ε * h.first + G * hqε)
  obtain ⟨τ, hτ, rfl⟩ : ∃ τ : ℂ, (τ = 1 ∨ τ = -1) ∧ γ' = τ * γ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hγ with e | e
    · exact ⟨1, .inl rfl, by rw [e, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [e, neg_one_mul]⟩
  have hε2 : ε * ε = 1 := mul_self_eq_one_iff.2 hε
  have hqq : (q' - ε * q) * (q' * q - ε) = 0 := by
    field_simp at hqε
    linear_combination hqε + q * hε2
  rcases mul_eq_zero.1 hqq with e | e
  · obtain rfl : q' = ε * q := sub_eq_zero.1 e
    obtain rfl : r' = ε * r := by
      rw [mul_inv, inv_eq_of_mul_eq_one_right hε2] at hl'
      linear_combination (1 / 2 : ℂ) * (hrε - hl' + ε * hl)
    rcases hε with rfl | rfl <;> rcases hτ with rfl | rfl <;>
      simp only [SameOrbit, one_mul, mul_neg, inv_neg, neg_mul, neg_neg, and_self, true_or, or_true]
  · obtain rfl : q' = ε * q⁻¹ := by field_simp; linear_combination e
    obtain rfl : r' = ε * r⁻¹ := by
      rw [mul_inv, inv_inv, inv_eq_of_mul_eq_one_right hε2] at hl'
      linear_combination (1 / 2 : ℂ) * (hrε - hl' - ε * hl)
    have h2 : γ⁻¹ = γ ∨ γ⁻¹ = -γ := by
      have : (γ ^ 2 - 1) * (γ ^ 2 + 1) = 0 := by linear_combination h.gamma_pow
      exact (mul_eq_zero.1 this).imp
        (fun g => inv_eq_of_mul_eq_one_right (by linear_combination g))
        fun g => inv_eq_of_mul_eq_one_right (by linear_combination -g)
    rcases h2 with g | g <;> rcases hε with rfl | rfl <;> rcases hτ with rfl | rfl <;>
      simp only [SameOrbit, one_mul, mul_neg, inv_neg, neg_mul, neg_neg, mul_inv, inv_inv, g,
        and_self, true_or, or_true]

end StatementNotions
