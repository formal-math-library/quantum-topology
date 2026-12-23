/-
Laurent polynomials in `q = A⁴` inside `ℚ(A)`, their classes in the Habiro ring, and the values of
Habiro's twist elements at `V₁ = v + v⁻¹`.
-/
import Canon.Lemmas.HabiroRing.Basic
import Canon.Lemmas.QuantumSl2.HabiroPFiltration
import Canon.Lemmas.QuantumSl2.HabiroTwistInverse
import Canon.Lemmas.WRT.BracketVariable
import Canon.RepresentationTheory.QuantumGroup.Habiro.TwistElement

/-!
# Colours in Habiro's completion

* `WRT.aeval_bracketVariable_pow_injective`: a polynomial with integer coefficients is determined
  by its value at a positive power of the variable `A` of `ℚ(A)`.
* `WRT.proj_eq_of_mul_pow_eq_aeval`: the class modulo `(q)_n` of a Laurent polynomial in
  `q = A⁴` does not depend on the way it is written as `g(q) / q^e`.
* `WRT.proj_ofPolynomial_X_pow_mul_ne_zero`: a power of `q` is not `0` modulo `1 - q`.
* `WRT.not_qPochhammer_two_dvd`: `(q)_2` does not divide `q^a - q^b` for `a ≠ b`.
* `WRT.pIdeal_zero`: the ideal `P_0` of Habiro's ring `P` is the whole ring.
* `WRT.eval_eq_eval_of_sub_mem_pFiltration`: polynomials that differ by an element of `P_N`,
  `N ≥ 1`, have the same value at `V₁ = v + v⁻¹`.
* `WRT.eval_eq_one_of_mk_eq_twistElement`: an element of `P` that agrees with a twist element
  modulo `P_N`, `N ≥ 1`, has the value `1` at `V₁ = v + v⁻¹`.
* `WRT.exists_forall_mk_eq`: elements of `P̂` can be approximated at two levels at once.
* `WRT.four_dvd_of_pow_eq_aeval`: a power of `A` that is a polynomial in `A⁴` is a power of `A⁴`.
* `WRT.sq_sq_mem_qLaurentSubalgebra`: `q = v²` with `v = A²` lies in the ring `ℤ[q, q⁻¹]`.
-/

open Polynomial

namespace WRT

/-- A polynomial with integer coefficients is determined by its value at a positive power of the
variable `A` of `ℚ(A)`. -/
theorem aeval_bracketVariable_pow_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective fun g : ℤ[X] => aeval ((bracketVariable : RatFunc ℚ) ^ k) g := by
  intro g g' h
  have key : ∀ f : ℤ[X], aeval ((bracketVariable : RatFunc ℚ) ^ k) f =
      aeval (bracketVariable : RatFunc ℚ) ((expand ℤ k f).map (algebraMap ℤ ℚ)) := by
    intro f
    rw [← expand_aeval, aeval_def, aeval_def, eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  simp only [key] at h
  exact expand_injective hk
    (map_injective (algebraMap ℤ ℚ) Int.cast_injective (aeval_bracketVariable_injective h))

/-- The class modulo `(q)_n` of a Laurent polynomial in `q = A⁴` is well defined: if
`q^e x = g(q)` and `q^e' x = g'(q)` in `ℚ(A)`, and `q^e J ≡ g`, `q^e' J' ≡ g'` modulo `(q)_n` in
the Habiro ring, then `J ≡ J'` modulo `(q)_n`. -/
theorem proj_eq_of_mul_pow_eq_aeval {n e e' : ℕ} {g g' : ℤ[X]} {x : RatFunc ℚ}
    {J J' : HabiroRingB}
    (h1 : x * (bracketVariable : RatFunc ℚ) ^ (4 * e) =
      aeval ((bracketVariable : RatFunc ℚ) ^ 4) g)
    (h2 : HabiroRingB.proj n (HabiroRingB.ofPolynomial X ^ e * J) = Ideal.Quotient.mk _ g)
    (h1' : x * (bracketVariable : RatFunc ℚ) ^ (4 * e') =
      aeval ((bracketVariable : RatFunc ℚ) ^ 4) g')
    (h2' : HabiroRingB.proj n (HabiroRingB.ofPolynomial X ^ e' * J') = Ideal.Quotient.mk _ g') :
    HabiroRingB.proj n J = HabiroRingB.proj n J' := by
  have hg : X ^ e' * g = X ^ e * g' := by
    refine aeval_bracketVariable_pow_injective (k := 4) (by norm_num) ?_
    simp only [map_mul, map_pow, aeval_X]
    rw [← h1, ← h1']
    ring
  have hu : IsUnit (HabiroRingB.proj n (HabiroRingB.ofPolynomial X ^ (e + e'))) :=
    (HabiroRingB.isUnit_ofPolynomial_X.pow _).map _
  refine hu.mul_left_cancel ?_
  calc HabiroRingB.proj n (HabiroRingB.ofPolynomial X ^ (e + e')) * HabiroRingB.proj n J
      = HabiroRingB.proj n (HabiroRingB.ofPolynomial X ^ e') *
          HabiroRingB.proj n (HabiroRingB.ofPolynomial X ^ e * J) := by
        rw [← map_mul, ← map_mul]
        congr 1
        ring
    _ = Ideal.Quotient.mk _ (X ^ e' * g) := by
        rw [h2, ← map_pow, HabiroRingB.proj_ofPolynomial, ← map_mul]
    _ = Ideal.Quotient.mk _ (X ^ e * g') := by rw [hg]
    _ = HabiroRingB.proj n (HabiroRingB.ofPolynomial X ^ e) *
          HabiroRingB.proj n (HabiroRingB.ofPolynomial X ^ e' * J') := by
        rw [h2', ← map_pow, HabiroRingB.proj_ofPolynomial, ← map_mul]
    _ = HabiroRingB.proj n (HabiroRingB.ofPolynomial X ^ (e + e')) * HabiroRingB.proj n J' := by
        rw [← map_mul, ← map_mul]
        congr 1
        ring

/-- A power of `q` times `1` is not `0` modulo `(q)_1 = 1 - q`. -/
theorem proj_ofPolynomial_X_pow_mul_ne_zero (e : ℕ) :
    HabiroRingB.proj 1 (HabiroRingB.ofPolynomial X ^ e * 1) ≠ Ideal.Quotient.mk _ 0 := by
  intro h
  have h1 : orderOf (1 : ℤ) ≤ 1 := by rw [orderOf_one]
  have h0 : IsOfFinOrder (1 : ℤ) := isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, one_pow 1⟩
  have h2 := HabiroRingB.eval_eq_aeval h0 h1 h
  rw [mul_one, map_pow, HabiroRingB.eval_ofPolynomial, aeval_X, one_pow, map_zero] at h2
  exact one_ne_zero h2

/-- The polynomial `(q)_2 = (1 - q)(1 - q²)` does not divide `q^a - q^b` when `a ≠ b`: it has a
double root at `1`. -/
theorem not_qPochhammer_two_dvd {a b : ℕ} (hab : a ≠ b) :
    ¬HabiroRingB.qPochhammer 2 ∣ (X : ℤ[X]) ^ a - X ^ b := by
  rintro ⟨h, hh⟩
  have hq : HabiroRingB.qPochhammer 2 = (1 - X) * (1 - X ^ 2) := by
    simp [HabiroRingB.qPochhammer, Finset.prod_range_succ]
  rw [hq] at hh
  have hd := congrArg (fun f : ℤ[X] => (derivative f).eval 1) hh
  simp only [derivative_sub, derivative_X_pow, derivative_mul, derivative_one, derivative_X,
    eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_add, eval_C,
    one_pow, mul_one, sub_self, zero_mul, mul_zero, add_zero, zero_sub, eval_neg] at hd
  have : (a : ℤ) = b := by linarith
  exact hab (by exact_mod_cast this)

/-- The ideal `P_0` of Habiro's ring `P` is the whole ring. -/
theorem pIdeal_zero {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) :
    QuantumSl2.pIdeal v hv 0 = ⊤ := by
  refine (Ideal.eq_top_iff_one _).2 ?_
  show ((1 : QuantumSl2.pSubalgebra v hv) : 𝕜[X]) ∈ QuantumSl2.pFiltration v 0
  have h0 : QuantumSl2.pFiltration v 0 = QuantumSl2.pSubmodule v := by
    rw [QuantumSl2.pFiltration, QuantumSl2.pSubmodule, ← Nat.bot_eq_zero, Set.Ici_bot,
      Set.image_univ]
  rw [h0]
  exact (1 : QuantumSl2.pSubalgebra v hv).2

/-- If two polynomials over `ℚ(A)` differ by an element of the term `P_N`, `N ≥ 1`, of the
filtration of Habiro's ring `P`, with `v = A²`, they have the same value at `V₁ = v + v⁻¹`. -/
theorem eval_eq_eval_of_sub_mem_pFiltration {N : ℕ} (hN : 0 < N)
    {p r : (RatFunc ℚ)[X]} (h : p - r ∈ QuantumSl2.pFiltration (bracketVariable ^ 2) N) :
    p.eval (((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (2 * 0 + 1) +
        (((bracketVariable ^ 2)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (2 * 0 + 1)) =
      r.eval (((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (2 * 0 + 1) +
        (((bracketVariable ^ 2)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (2 * 0 + 1)) := by
  have h0 := QuantumSl2.eval_root_eq_zero_of_mem_pFiltration (bracketVariable ^ 2) hN h
  rwa [eval_sub, sub_eq_zero] at h0

/-- An element `p` of Habiro's ring `P` over `ℚ(A)`, `v = A²`, that agrees with the twist element
`ω_s` modulo the ideal `P_N`, for some `N ≥ 1`, has the value `1` at `V₁ = v + v⁻¹`. -/
theorem eval_eq_one_of_mk_eq_twistElement {N : ℕ} (hN : 0 < N) (s : ℤˣ)
    (p : QuantumSl2.pSubalgebra (bracketVariable ^ 2) not_isOfFinOrder_bracketVariable_sq)
    (hp : Ideal.Quotient.mk
        (QuantumSl2.pIdeal (bracketVariable ^ 2) not_isOfFinOrder_bracketVariable_sq N) p =
      (QuantumSl2.twistElement (bracketVariable ^ 2) not_isOfFinOrder_bracketVariable_sq s).1 N) :
    (p : (RatFunc ℚ)[X]).eval
        (((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (2 * 0 + 1) +
          (((bracketVariable ^ 2)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (2 * 0 + 1)) = 1 := by
  have hfil : (p : (RatFunc ℚ)[X]) - ∑ n ∈ Finset.range N,
      C ((((s : ℤ) : RatFunc ℚ)) ^ n * ((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
          ((s : ℤ) * ((n * (n + 3) / 2 : ℕ) : ℤ))) *
        QuantumSl2.habiroPPrime (bracketVariable ^ 2) n ∈
      QuantumSl2.pFiltration (bracketVariable ^ 2) N := Ideal.Quotient.eq.1 hp
  rw [eval_eq_eval_of_sub_mem_pFiltration hN hfil,
    QuantumSl2.eval_sum_C_mul_habiroPPrime (bracketVariable ^ 2)
      (fun n => ((s : ℤ) : RatFunc ℚ) ^ n * ((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
        ((s : ℤ) * ((n * (n + 3) / 2 : ℕ) : ℤ))) hN]
  simp [QuantumSl2.eval_habiroPPrime_zero]

/-- Elements of Habiro's completion `P̂` can be approximated at two levels at once: for a family
`x` of elements of `P̂` and levels `N`, `N'` there are elements `p c` of `P` that agree with
`x c` modulo `P_N` and modulo `P_N'`. -/
theorem exists_forall_mk_eq {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) {ι : Type*}
    (x : ι → QuantumSl2.pCompletion v hv) (N N' : ℕ) :
    ∃ p : ι → QuantumSl2.pSubalgebra v hv,
      (∀ c, Ideal.Quotient.mk (QuantumSl2.pIdeal v hv N) (p c) = (x c).1 N) ∧
        ∀ c, Ideal.Quotient.mk (QuantumSl2.pIdeal v hv N') (p c) = (x c).1 N' := by
  choose p hp using fun c => Ideal.Quotient.mk_surjective ((x c).1 (max N N'))
  refine ⟨p, fun c => ?_, fun c => ?_⟩
  · rw [← (x c).2 N (max N N') (le_max_left _ _), ← hp c]
    rfl
  · rw [← (x c).2 N' (max N N') (le_max_right _ _), ← hp c]
    rfl

/-- A power `A^m` of the variable of `ℚ(A)` that is a polynomial in `A⁴` has `4 ∣ m`. -/
theorem four_dvd_of_pow_eq_aeval {m : ℕ} {g : ℤ[X]}
    (h : (bracketVariable : RatFunc ℚ) ^ m = aeval ((bracketVariable : RatFunc ℚ) ^ 4) g) :
    4 ∣ m := by
  have h1 : (X : ℤ[X]) ^ m = expand ℤ 4 g := by
    refine aeval_bracketVariable_pow_injective (k := 1) one_pos ?_
    simp only [pow_one, map_pow, aeval_X, expand_aeval]
    exact h
  have h2 := congrArg (fun f : ℤ[X] => f.coeff m) h1
  simp only [coeff_X_pow, if_true, coeff_expand (by norm_num : 0 < 4)] at h2
  by_contra hm
  rw [if_neg hm] at h2
  exact one_ne_zero h2

/-- The element `q = v²`, where `v = A²` is the square of the variable of `ℚ(A)`, lies in the
ring `ℤ[q, q⁻¹]` of scalars of Habiro's ring `P`. -/
theorem sq_sq_mem_qLaurentSubalgebra :
    ((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 ∈
      QuantumSl2.qLaurentSubalgebra (bracketVariable ^ 2 : (RatFunc ℚ)ˣ) := by
  have h := QuantumSl2.zpow_sq_mem_qLaurentSubalgebra (v := (bracketVariable ^ 2 : (RatFunc ℚ)ˣ)) 1
  rwa [zpow_one] at h

end WRT
