/-
The sign of the signed count of a quadratic form over `ZMod 2` and its Arf invariant.
-/
import Canon.QuadraticForm.Arf
import Canon.Lemmas.QuadraticForm.SignedCount
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# The Arf invariant as the sign of the signed count

The Arf invariant of a quadratic form over `ZMod 2` on a finite space is the class of the sign of
its signed count, the number of its zeros minus the number of its ones.

## Main results

* `QuadraticForm.arfInvariant_eq_signClass`: the Arf invariant is the sign class of the signed
  count.
* `QuadraticForm.signedCount_mul_pos_of_arfInvariant_eq`,
  `QuadraticForm.signedCount_eq_zero_of_arfInvariant_eq_top`: the sign of the signed count of a
  form with Arf invariant `e` in `ZMod 2`, and its vanishing for a form with Arf invariant `⊤`.
* `Complex.eq_neg_sqrt_two_pow_mul_of_mul_eq`: a complex number `V` with
  `V (√2) ^ r = (-1) ^ (n - 1) G` for an integer `G` of the sign `(-1) ^ e`, which is `0` or of
  square modulus `2 ^ (n - 1)`, is `(-√2) ^ (n - 1) (-1) ^ e`.
-/

namespace QuadraticForm

/-- The Arf invariant of a quadratic form over `ZMod 2` on a finite space is the sign class of
its signed count. -/
theorem arfInvariant_eq_signClass {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (Q : QuadraticForm (ZMod 2) V) : arfInvariant Q = signClass (signedCount Q) :=
  majority_eq_signClass Q

/-- A form whose Arf invariant is the element `e` of `ZMod 2` has a signed count of the sign
`(-1) ^ e`. -/
theorem signedCount_mul_pos_of_arfInvariant_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (Q : QuadraticForm (ZMod 2) V) (e : ZMod 2)
    (h : arfInvariant Q = (e : WithTop (ZMod 2))) : 0 < signedCount Q * (-1) ^ e.val := by
  rw [arfInvariant_eq_signClass] at h
  rcases lt_trichotomy (signedCount Q) 0 with hG | hG | hG
  · rw [signClass_of_neg hG] at h
    obtain rfl : (1 : ZMod 2) = e := WithTop.coe_injective h
    simpa [show (1 : ZMod 2).val = 1 from rfl] using hG
  · rw [hG, signClass_zero] at h
    exact absurd h WithTop.top_ne_coe
  · rw [signClass_of_pos hG] at h
    obtain rfl : (0 : ZMod 2) = e := WithTop.coe_injective h
    simpa using hG

/-- A form whose Arf invariant is `⊤` has signed count zero. -/
theorem signedCount_eq_zero_of_arfInvariant_eq_top {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] (Q : QuadraticForm (ZMod 2) V) (h : arfInvariant Q = ⊤) :
    signedCount Q = 0 := by
  rw [arfInvariant_eq_signClass] at h
  exact signClass_eq_top_iff.1 h

end QuadraticForm

namespace Complex

/-- A complex number `V` with `V (√2) ^ r = (-1) ^ (n - 1) G` for an integer `G` of the sign
`(-1) ^ e`, which is `0` or of square modulus `2 ^ (n - 1)`, is `(-√2) ^ (n - 1) (-1) ^ e`. -/
theorem eq_neg_sqrt_two_pow_mul_of_mul_eq {V : ℂ} {G : ℤ} {r n e : ℕ}
    (hM : V * (Real.sqrt 2 : ℂ) ^ r = (-1) ^ (n - 1) * (G : ℂ))
    (hN : V = 0 ∨ normSq V = 2 ^ (n - 1))
    (hG : 0 < G * (-1) ^ e) :
    V = (-(Real.sqrt 2 : ℂ)) ^ (n - 1) * (-1) ^ e := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  obtain ⟨a, ha, haa⟩ : ∃ a : ℝ, a = (-1) ^ (n - 1) ∧ a * a = 1 :=
    ⟨_, rfl, by rw [← mul_pow]; norm_num⟩
  obtain ⟨b, hb, hbb⟩ : ∃ b : ℝ, b = (-1) ^ e ∧ b * b = 1 :=
    ⟨_, rfl, by rw [← mul_pow]; norm_num⟩
  have hGb : (0 : ℝ) < G * b := by
    rw [hb]
    exact_mod_cast hG
  -- the value is a real number `v`
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = a * G / Real.sqrt 2 ^ r := ⟨_, rfl⟩
  have hV : V = (v : ℂ) := by
    have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ^ r ≠ 0 := pow_ne_zero _ (by exact_mod_cast hs.ne')
    rw [hv, ha]
    push_cast
    rw [eq_div_iff h0, hM]
  -- the number `a b v` is positive, and its square is `2 ^ (n - 1)`
  have hw0 : 0 < a * b * v := by
    have h : a * b * v = G * b / Real.sqrt 2 ^ r := by
      rw [hv]
      field_simp
      linear_combination (b * G) * haa
    rw [h]
    positivity
  have hsq : (a * b * v) ^ 2 = (Real.sqrt 2 ^ (n - 1)) ^ 2 := by
    have hvv : Complex.normSq V = v * v := by rw [hV, Complex.normSq_ofReal]
    have h2 : (Real.sqrt 2 ^ (n - 1)) ^ 2 = 2 ^ (n - 1) := by
      rw [← pow_mul, mul_comm, pow_mul, hs2]
    rcases hN with h | h
    · rw [hV, Complex.ofReal_eq_zero] at h
      rw [h, mul_zero] at hw0
      exact absurd hw0 (lt_irrefl _)
    · rw [h2, ← h, hvv]
      linear_combination (v * v * b * b) * haa + (v * v) * hbb
  have hw1 : a * b * v = Real.sqrt 2 ^ (n - 1) := (sq_eq_sq₀ hw0.le (by positivity)).1 hsq
  have hvw : v = a * b * Real.sqrt 2 ^ (n - 1) := by
    rw [← hw1]
    linear_combination (-v * b * b) * haa - v * hbb
  rw [hV, hvw, ha, hb, neg_pow]
  push_cast
  ring

end Complex
