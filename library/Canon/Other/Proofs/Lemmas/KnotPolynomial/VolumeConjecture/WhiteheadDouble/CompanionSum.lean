import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnotAsymptotics
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnotAsymptotics.JumpTwo

/-!
# Morton's sums of `T(2, b)` near the colour `N`

At `A = exp (π i / (2 N))` Morton's sum of `T(2, b)` in colour `M` vanishes to order `(M - N)² / N`
and its derivative is the one in colour `N` times a chirp, up to `O(N (M - N)²)`. The latter is at
least of order `N^(5/2)` for odd `b` other than `± 1`.

## Main results

* `Canon.WhiteheadDouble.exists_mortonSum_two_near`
* `Canon.WhiteheadDouble.exists_norm_valueAt_two_bounds`
-/

noncomputable section

open Finset Complex LaurentPolynomial Filter Topology
open Canon.TorusKnotJones (mortonSum weightAt mortonSum_comm mortonSum_neg_right)
open Canon.TorusKnotAsymptotics

namespace Canon.WhiteheadDouble

/-- A summand of Morton's sum of `T(2, b)`, odd about `j = -1/2`. -/
def companionTerm (b j : ℤ) : ℤ[T;T⁻¹] :=
  T (2 * b * j * (j + 1)) * (T (2 * (2 * j + 1)) - T (-(2 * (2 * j + 1))))

theorem companionTerm_reflect (b j : ℤ) : companionTerm b (-j - 1) = -companionTerm b j := by
  rw [companionTerm, companionTerm,
    show 2 * b * (-j - 1) * (-j - 1 + 1) = 2 * b * j * (j + 1) by ring,
    show 2 * (2 * (-j - 1) + 1) = -(2 * (2 * j + 1)) by ring, neg_neg]
  ring

theorem sum_companionTerm_weightAt (b : ℤ) : ∀ M : ℕ,
    ∑ i ∈ range M, companionTerm b (weightAt M i) =
      (-1) ^ (M + 1) * ∑ j ∈ range M, (-1) ^ j * companionTerm b j
  | 0 => by simp
  | 1 => by simp [weightAt]
  | M + 2 => by
    have h : ∀ i : ℕ, weightAt (M + 2) (i + 1) = weightAt M i := fun i => by
      simp only [weightAt]; push_cast; ring
    have hl : weightAt (M + 2) 0 = -(M : ℤ) - 1 := by simp only [weightAt]; push_cast; ring
    have hr : weightAt M M = (M : ℤ) + 1 := by simp only [weightAt]; ring
    rw [sum_range_succ', sum_range_succ]
    simp only [h, hl, hr, companionTerm_reflect]
    rw [sum_companionTerm_weightAt b M, sum_range_succ _ (M + 1), sum_range_succ _ M]
    have hs : ((-1 : ℤ[T;T⁻¹]) ^ (M + 1)) * (-1) ^ (M + 1) = 1 := by
      rw [← mul_pow]; simp
    simp only [pow_succ] at hs ⊢
    push_cast
    linear_combination (-companionTerm b ((M : ℤ) + 1) + companionTerm b (M : ℤ)) * hs

/-- Morton's sum of `T(2, b)` as an alternating sum. -/
theorem mortonSum_two (b : ℤ) (M : ℕ) : mortonSum 2 b M =
    T (-(2 * b * ((M : ℤ) ^ 2 - 1))) *
      ((-1) ^ (M + 1) * ∑ j ∈ range M, (-1) ^ j * companionTerm b j) := by
  rw [mortonSum, ← sum_companionTerm_weightAt]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [companionTerm, mul_sub (T _), ← T_add, ← T_add]
  congr 2 <;> ring

variable {N : ℕ}

theorem valueAt_companionTerm (b j : ℤ) (t : ℂ) : valueAt t (companionTerm b j) =
    exp ((2 * b * j * (j + 1) : ℤ) * t) *
      (exp ((2 * (2 * j + 1) : ℤ) * t) - exp ((-(2 * (2 * j + 1)) : ℤ) * t)) := by
  rw [companionTerm, valueAt_mul, valueAt_sub, valueAt_T, valueAt_T, valueAt_T]

theorem norm_exp_int_mul_rootArg (N : ℕ) (k : ℤ) : ‖exp ((k : ℂ) * rootArg N)‖ = 1 := by
  rw [show (k : ℂ) * rootArg N = (((k : ℝ) * (Real.pi / (2 * N)) : ℝ) : ℂ) * I by
    rw [rootArg]; push_cast; ring, norm_exp_ofReal_mul_I]

/-- The bounds on a summand with index within `d` of `N`. -/
theorem exists_hasDerivAt_companionTerm (b : ℤ) (hN : 0 < N) {j : ℤ} (hj0 : 0 ≤ j)
    (hj : j ≤ 2 * N) {d : ℕ} (hd1 : (N : ℤ) - d ≤ j) (hd2 : j + 1 ≤ (N : ℤ) + d) :
    ∃ D : ℂ, HasDerivAt (fun t => valueAt t (companionTerm b j)) D (rootArg N) ∧
      ‖valueAt (rootArg N) (companionTerm b j)‖ ≤ 16 * (d : ℝ) / N ∧
      ‖D‖ ≤ (192 * |(b : ℝ)| + 20) * N * ((d : ℝ) + 1) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  set u : ℤ := 2 * b * j * (j + 1)
  set v : ℤ := 2 * (2 * j + 1)
  have hval : ‖exp ((v : ℂ) * rootArg N) - exp (((-v : ℤ) : ℂ) * rootArg N)‖ ≤ 16 * (d : ℝ) / N :=
      by
    set θ : ℝ := Real.pi * (2 * ((j : ℝ) - N) + 1) / N
    have e1 : (v : ℂ) * rootArg N = (θ : ℂ) * I + 2 * Real.pi * I := by
      have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      simp only [θ, v, rootArg]
      push_cast
      field_simp
      ring
    rw [Int.cast_neg, neg_mul, exp_neg, e1, exp_add, exp_two_pi_mul_I, mul_one, ← exp_neg,
      show exp ((θ : ℂ) * I) - exp (-((θ : ℂ) * I)) = 2 * ((Real.sin θ : ℝ) * I) by
        rw [← two_sinh, sinh_mul_I, ofReal_sin]]
    rw [norm_mul, norm_mul, norm_I, norm_real, Real.norm_eq_abs, RCLike.norm_ofNat, mul_one]
    calc 2 * |Real.sin θ| ≤ 2 * |θ| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs two_pos.le
      _ = 2 * Real.pi * |2 * ((j : ℝ) - N) + 1| / N := by
          simp only [θ, abs_div, abs_mul, abs_of_pos Real.pi_pos, Nat.abs_cast]; ring
      _ ≤ 2 * 4 * (2 * d) / N := by
          gcongr
          · exact Real.pi_le_four
          · have a1 : (N : ℝ) - d ≤ j := by exact_mod_cast hd1
            have a2 : (j : ℝ) + 1 ≤ N + d := by exact_mod_cast hd2
            exact abs_le.2 ⟨by linarith, by linarith⟩
      _ = _ := by ring
  simp only [valueAt_companionTerm]
  refine ⟨_, (((hasDerivAt_id _).const_mul (u : ℂ)).cexp).mul
    ((((hasDerivAt_id _).const_mul (v : ℂ)).cexp).sub
      (((hasDerivAt_id _).const_mul ((-v : ℤ) : ℂ)).cexp)), ?_, ?_⟩
  · rw [norm_mul, norm_exp_int_mul_rootArg, one_mul]
    exact hval
  simp only [id, mul_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_exp_int_mul_rootArg, norm_intCast, one_mul, one_mul]
  have hj0' : (0 : ℝ) ≤ j := Int.cast_nonneg hj0
  have hj' : (j : ℝ) ≤ 2 * N := by exact_mod_cast hj
  have hu : |(u : ℝ)| ≤ 12 * |(b : ℝ)| * (N : ℝ) ^ 2 := by
    simp only [u]
    push_cast
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hj0',
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ j + 1)]
    nlinarith [abs_nonneg (b : ℝ), mul_le_mul hj' (show (j : ℝ) + 1 ≤ 3 * N by linarith)
      (by linarith) (by linarith)]
  have hv : ‖exp ((v : ℂ) * rootArg N) * (v : ℂ) -
      exp (((-v : ℤ) : ℂ) * rootArg N) * ((-v : ℤ) : ℂ)‖ ≤ 20 * N := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_exp_int_mul_rootArg, norm_exp_int_mul_rootArg, norm_intCast,
      norm_intCast]
    simp only [v]
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (2 * (j : ℝ) + 1))]
    linarith
  calc |(u : ℝ)| * ‖exp ((v : ℂ) * rootArg N) - exp (((-v : ℤ) : ℂ) * rootArg N)‖ +
        ‖exp ((v : ℂ) * rootArg N) * (v : ℂ) -
          exp (((-v : ℤ) : ℂ) * rootArg N) * ((-v : ℤ) : ℂ)‖
      ≤ 12 * |(b : ℝ)| * (N : ℝ) ^ 2 * (16 * (d : ℝ) / N) + 20 * N :=
        add_le_add (mul_le_mul hu hval (norm_nonneg _) (by positivity)) hv
    _ = 192 * |(b : ℝ)| * N * d + 20 * N := by field_simp; ring
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (abs_nonneg (b : ℝ)) hN'.le) d.cast_nonneg,
        mul_nonneg (abs_nonneg (b : ℝ)) hN'.le, mul_nonneg hN'.le (d.cast_nonneg (α := ℝ))]

/-- The alternating sum. -/
def companionSum (b : ℤ) (M : ℕ) (t : ℂ) : ℂ :=
  ∑ j ∈ range M, (-1 : ℂ) ^ j * valueAt t (companionTerm b j)

theorem valueAt_mortonSum_two (b : ℤ) (M : ℕ) (t : ℂ) : valueAt t (mortonSum 2 b M) =
    exp ((-(2 * b * ((M : ℤ) ^ 2 - 1)) : ℤ) * t) * ((-1) ^ (M + 1) * companionSum b M t) := by
  have hpow : ∀ k : ℕ, valueAt t ((-1 : ℤ[T;T⁻¹]) ^ k) = (-1 : ℂ) ^ k := fun k => by
    simp [valueAt]
  rw [mortonSum_two, valueAt_mul, valueAt_T, valueAt_mul, valueAt_sum, hpow]
  simp only [valueAt_mul, hpow]
  rfl

theorem differentiable_companionSum (b : ℤ) (M : ℕ) : Differentiable ℂ (companionSum b M) :=
  Differentiable.fun_sum fun _ _ => (differentiable_valueAt _).const_mul _

/-- The bound on a run of middle terms. -/
theorem norm_sum_middle_le (b : ℤ) {M d : ℕ} (hN : 0 < N) (h1 : ∀ k < d, M + k ≤ 2 * N)
    (h2 : ∀ k < d, N ≤ M + k + d ∧ M + k + 1 ≤ N + d) :
    ‖∑ k ∈ range d, (-1 : ℂ) ^ (M + k) * valueAt (rootArg N) (companionTerm b (M + k : ℕ))‖ ≤
        16 * (d : ℝ) ^ 2 / N ∧
      ‖∑ k ∈ range d, (-1 : ℂ) ^ (M + k) *
          deriv (fun t => valueAt t (companionTerm b (M + k : ℕ))) (rootArg N)‖ ≤
        (192 * |(b : ℝ)| + 20) * N * ((d : ℝ) + 1) ^ 2 := by
  have hterm : ∀ k < d, ‖valueAt (rootArg N) (companionTerm b (M + k : ℕ))‖ ≤ 16 * (d : ℝ) / N ∧
      ‖deriv (fun t => valueAt t (companionTerm b (M + k : ℕ))) (rootArg N)‖ ≤
        (192 * |(b : ℝ)| + 20) * N * ((d : ℝ) + 1) := fun k hk => by
    obtain ⟨a1, a2⟩ := h2 k hk
    obtain ⟨D, hD, e1, e2⟩ := exists_hasDerivAt_companionTerm b hN (j := ((M + k : ℕ) : ℤ))
      (Int.natCast_nonneg _) (by have := h1 k hk; omega) (d := d) (by omega) (by omega)
    exact ⟨e1, hD.deriv ▸ e2⟩
  refine ⟨((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ (16 * (d : ℝ) / N) fun k hk => ?_)).trans
    (le_of_eq ?_), ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _
      ((192 * |(b : ℝ)| + 20) * N * ((d : ℝ) + 1)) fun k hk => ?_)).trans ?_⟩
  · simpa using (hterm k (mem_range.1 hk)).1
  · rw [card_range, nsmul_eq_mul]; ring
  · simpa using (hterm k (mem_range.1 hk)).2
  · rw [card_range, nsmul_eq_mul]
    have : 0 ≤ (192 * |(b : ℝ)| + 20) * N * ((d : ℝ) + 1) := by positivity
    nlinarith

/-- Between two colours near `N` the alternating sums differ by their middle terms. -/
theorem norm_companionSum_sub_le (b : ℤ) (hN : 0 < N) {M d : ℕ} (hM : M ≤ 2 * N + 1)
    (hd : M + d = N ∨ N + d = M) :
    ‖companionSum b M (rootArg N) - companionSum b N (rootArg N)‖ ≤ 16 * (d : ℝ) ^ 2 / N ∧
      ‖deriv (companionSum b M) (rootArg N) - deriv (companionSum b N) (rootArg N)‖ ≤
        (192 * |(b : ℝ)| + 20) * N * ((d : ℝ) + 1) ^ 2 := by
  wlog h : N ≤ M generalizing
  · obtain h' | h' := hd
    swap
    · omega
    have hsplit : ∀ t, companionSum b N t = companionSum b M t +
        ∑ k ∈ range d, (-1 : ℂ) ^ (M + k) * valueAt t (companionTerm b (M + k : ℕ)) := fun t => by
      rw [companionSum, ← h', sum_range_add]; rfl
    have hder : HasDerivAt (companionSum b N) (deriv (companionSum b M) (rootArg N) +
        ∑ k ∈ range d, (-1 : ℂ) ^ (M + k) *
          deriv (fun t => valueAt t (companionTerm b (M + k : ℕ))) (rootArg N)) (rootArg N) := by
      rw [funext hsplit]
      exact (differentiable_companionSum b M _).hasDerivAt.fun_add
        (HasDerivAt.fun_sum fun k _ => (differentiable_valueAt _ _).hasDerivAt.const_mul _)
    rw [hder.deriv, hsplit, sub_add_cancel_left, sub_add_cancel_left, norm_neg, norm_neg]
    exact norm_sum_middle_le b hN (fun k hk => by omega) (fun k hk => by omega)
  obtain h' | h' := hd
  · obtain rfl : d = 0 := by omega
    rw [Nat.add_zero] at h'
    subst h'
    simp
    positivity
  have hsplit : ∀ t, companionSum b M t = companionSum b N t +
      ∑ k ∈ range d, (-1 : ℂ) ^ (N + k) * valueAt t (companionTerm b (N + k : ℕ)) := fun t => by
    rw [companionSum, ← h', sum_range_add]; rfl
  have hder : HasDerivAt (companionSum b M) (deriv (companionSum b N) (rootArg N) +
      ∑ k ∈ range d, (-1 : ℂ) ^ (N + k) *
        deriv (fun t => valueAt t (companionTerm b (N + k : ℕ))) (rootArg N)) (rootArg N) := by
    rw [funext hsplit]
    exact (differentiable_companionSum b N _).hasDerivAt.fun_add
      (HasDerivAt.fun_sum fun k _ => (differentiable_valueAt _ _).hasDerivAt.const_mul _)
  rw [hder.deriv, hsplit, add_sub_cancel_left, add_sub_cancel_left]
  exact norm_sum_middle_le b hN (fun k hk => by omega) (fun k hk => by omega)
/-- A multiple of `A^(2N) - A^(-2N)` vanishes at the root of unity, with derivative `- 4 N` times
the value of the quotient. -/
theorem valueAt_eq_zero_and_norm_deriv (hN : 0 < N) {P Q : ℤ[T;T⁻¹]}
    (hP : (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * P = Q) :
    valueAt (rootArg N) Q = 0 ∧
      ‖deriv (fun t => valueAt t Q) (rootArg N)‖ =
        4 * N * ‖valueAt (rootArg N) P‖ := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h : 2 * (N : ℂ) * rootArg N = Real.pi * I := by
    rw [rootArg]; push_cast; field_simp
  have hfun : (fun t => valueAt t Q) = fun t =>
      (exp (2 * (N : ℂ) * t) - exp (-(2 * (N : ℂ)) * t)) * valueAt t P := by
    funext t
    rw [← hP, valueAt_mul, valueAt_sub, valueAt_T, valueAt_T]
    push_cast
    rfl
  have hpos : exp (2 * (N : ℂ) * rootArg N) = -1 ∧ exp (-(2 * (N : ℂ)) * rootArg N) = -1 := by
    rw [neg_mul, h, exp_neg, exp_pi_mul_I]; norm_num
  have hd : HasDerivAt (fun t => (exp (2 * (N : ℂ) * t) - exp (-(2 * (N : ℂ)) * t)) * valueAt t P)
      (-(4 * (N : ℂ)) * valueAt (rootArg N) P) (rootArg N) := by
    refine ((((hasDerivAt_id _).const_mul (2 * (N : ℂ))).cexp.sub
      (((hasDerivAt_id _).const_mul (-(2 * (N : ℂ)))).cexp)).mul
      (differentiable_valueAt P _).hasDerivAt).congr_deriv ?_
    simp only [id, mul_one, Pi.sub_apply, hpos.1, hpos.2, sub_self, zero_mul, add_zero]
    ring
  rw [congrFun hfun, hfun, hd.deriv]
  refine ⟨?_, ?_⟩
  · simp only [hpos.1, hpos.2, sub_self, zero_mul]
  · rw [norm_mul, norm_neg, norm_mul, RCLike.norm_ofNat, Complex.norm_natCast]

/-- The chirp of the companion. -/
def companionPhase (b : ℤ) (N c : ℕ) : ℂ :=
  (-1) ^ (N + 1) * exp (-(4 * Real.pi * b * I / N * ((((c : ℝ) - ((N : ℝ) - 1) / 2) ^ 2 : ℝ) : ℂ)))

/-- Near the middle colour the sums vanish to second order and their derivatives are chirped
copies of the one in colour `N`. -/
theorem exists_mortonSum_two_near (b : ℤ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ P : ℤ[T;T⁻¹],
    (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * P = mortonSum 2 b N → ∀ c < N,
      ‖valueAt (rootArg N) (mortonSum 2 b (2 * c + 1))‖ ≤
          C * (|2 * (c : ℝ) + 1 - N| + 1) ^ 2 / N ∧
        ‖deriv (fun t => valueAt t (mortonSum 2 b (2 * c + 1))) (rootArg N) -
            companionPhase b N c * deriv (fun t => valueAt t (mortonSum 2 b N)) (rootArg N)‖ ≤
          C * N * (|2 * (c : ℝ) + 1 - N| + 1) ^ 2 := by
  refine ⟨512 * |(b : ℝ)| + 20, by positivity, fun N hN P hP c hc => ?_⟩
  set M := 2 * c + 1 with hMdef
  obtain ⟨hV, -⟩ := valueAt_eq_zero_and_norm_deriv hN hP
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hΦ : companionSum b N (rootArg N) = 0 := by
    rw [valueAt_mortonSum_two] at hV
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hV).resolve_left (exp_ne_zero _))).resolve_left
      (pow_ne_zero _ (by norm_num))
  set d : ℕ := ((M : ℤ) - N).natAbs
  have hd : (d : ℝ) = |2 * (c : ℝ) + 1 - N| := by
    rw [show (d : ℝ) = ((d : ℤ) : ℝ) by push_cast; rfl, Int.natCast_natAbs, Int.cast_abs, hMdef]
    push_cast
    rfl
  obtain ⟨h1, h2⟩ := norm_companionSum_sub_le b hN (M := M) (d := d) (by omega) (by omega)
  rw [hΦ, sub_zero] at h1
  set u : ℕ → ℤ := fun K => -(2 * b * ((K : ℤ) ^ 2 - 1))
  have hderiv : ∀ K : ℕ, deriv (fun t => valueAt t (mortonSum 2 b K)) (rootArg N) =
      exp ((u K : ℂ) * rootArg N) * (-1) ^ (K + 1) *
        ((u K : ℂ) * companionSum b K (rootArg N) + deriv (companionSum b K) (rootArg N)) :=
            fun K => by
    have h := (((hasDerivAt_id (rootArg N)).const_mul (u K : ℂ)).cexp).mul
      ((differentiable_companionSum b K (rootArg N)).hasDerivAt.const_mul ((-1 : ℂ) ^ (K + 1)))
    rw [funext fun t => valueAt_mortonSum_two b K t]
    refine h.deriv.trans ?_
    simp only [id, mul_one]
    ring
  have hsign : (-1 : ℂ) ^ (M + 1) = 1 := by
    rw [hMdef, show 2 * c + 1 + 1 = 2 * (c + 1) by ring, pow_mul]; norm_num
  have hphase : exp ((u M : ℂ) * rootArg N) * (-1) ^ (M + 1) =
      companionPhase b N c * (exp ((u N : ℂ) * rootArg N) * (-1) ^ (N + 1)) := by
    have hs : (-1 : ℂ) ^ (N + 1) * (-1) ^ (N + 1) = 1 := by rw [← mul_pow]; norm_num
    rw [companionPhase, hsign, mul_one, mul_mul_mul_comm,
      mul_comm (exp _) ((-1 : ℂ) ^ (N + 1)), mul_mul_mul_comm, hs, one_mul, ← exp_add,
      exp_eq_exp_iff_exists_int]
    refine ⟨-b * (2 * (c : ℤ) + 1 - N), ?_⟩
    simp only [u, hMdef, rootArg]
    push_cast
    field_simp
    ring
  have hR : 1 ≤ |2 * (c : ℝ) + 1 - N| + 1 := le_add_of_nonneg_left (abs_nonneg _)
  have hnorm : ∀ k : ℤ, ‖exp ((k : ℂ) * rootArg N) * (-1 : ℂ) ^ (M + 1)‖ = 1 := fun k => by
    rw [norm_mul, norm_exp_int_mul_rootArg, hsign, norm_one, one_mul]
  refine ⟨?_, ?_⟩
  · rw [valueAt_mortonSum_two, ← mul_assoc, norm_mul, hnorm, one_mul]
    refine h1.trans (div_le_div_of_nonneg_right ?_ hN'.le)
    rw [hd]
    refine mul_le_mul (by linarith [abs_nonneg (b : ℝ)])
      (pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2) (by positivity) (by positivity)
  · rw [hderiv, hderiv, hΦ, mul_zero, zero_add, ← mul_assoc (companionPhase b N c), ← hphase,
      ← mul_sub, norm_mul, hnorm, one_mul, add_sub_assoc]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_intCast]
    have hu : |(u M : ℝ)| ≤ 20 * |(b : ℝ)| * (N : ℝ) ^ 2 := by
      have h1 : (c : ℝ) + 1 ≤ N := by exact_mod_cast hc
      simp only [u, hMdef]
      push_cast
      rw [abs_neg, abs_mul, abs_mul, abs_two,
        abs_of_nonneg (show (0 : ℝ) ≤ (2 * (c : ℝ) + 1) ^ 2 - 1 by nlinarith)]
      nlinarith [abs_nonneg (b : ℝ), mul_le_mul h1 h1 (by positivity) hN'.le]
    calc |(u M : ℝ)| * ‖companionSum b M (rootArg N)‖ +
          ‖deriv (companionSum b M) (rootArg N) - deriv (companionSum b N) (rootArg N)‖
        ≤ 20 * |(b : ℝ)| * (N : ℝ) ^ 2 * (16 * (d : ℝ) ^ 2 / N) +
            (192 * |(b : ℝ)| + 20) * N * ((d : ℝ) + 1) ^ 2 :=
          add_le_add (mul_le_mul hu h1 (norm_nonneg _) (by positivity)) h2
      _ = 320 * |(b : ℝ)| * N * (d : ℝ) ^ 2 + (192 * |(b : ℝ)| + 20) * N * ((d : ℝ) + 1) ^ 2 := by
          field_simp; ring
      _ ≤ 320 * |(b : ℝ)| * N * ((d : ℝ) + 1) ^ 2 +
            (192 * |(b : ℝ)| + 20) * N * ((d : ℝ) + 1) ^ 2 := by
          gcongr; linarith
      _ = _ := by rw [hd]; ring

/-- The quotient of Morton's sum of `T(2, b)` at the root of unity is at least of order
`N^(3/2)`. -/
theorem exists_norm_valueAt_two_bounds {b : ℤ} (hb : Odd b) (hb' : 3 ≤ |b|) {R : ℕ → ℤ[T;T⁻¹]}
    (hR : ∀ N : ℕ, 0 < N → (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * R N = mortonSum 2 b N) :
    ∃ κ C : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop, κ * N * √N ≤ ‖valueAt (rootArg N) (R N)‖ ∧
      ‖valueAt (rootArg N) (R N)‖ ≤ C * (N : ℝ) ^ 2 := by
  have hcop : IsCoprime (2 : ℤ) b := by
    obtain ⟨k, rfl⟩ := hb
    exact ⟨-k, 1, by ring⟩
  obtain ⟨κ₀, C, -, hC⟩ := exists_valueAt_bounds_int hcop hR
  suffices h : ∀ (m : ℕ) (R : ℕ → ℤ[T;T⁻¹]), 0 < m → (∀ N : ℕ, 0 < N →
      (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * R N = mortonSum ((2 * m + 1 : ℕ) : ℤ) (2 : ℕ) N) →
      ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop, κ * N * √N ≤ ‖valueAt (rootArg N) (R N)‖ by
    obtain ⟨k, hk⟩ := hb
    set m := (|b| - 1).toNat / 2
    have hbm : |b| = ((2 * m + 1 : ℕ) : ℤ) := by
      rcases abs_choice b with e | e <;> rw [e] at hb' ⊢ <;> simp only [m, e] <;> omega
    have hm : 0 < m := by omega
    rcases le_or_gt 0 b with hs | hs
    · rw [abs_of_nonneg hs] at hbm
      obtain ⟨κ, hκ, h⟩ := h m R hm fun N hN => by
        rw [hR N hN, hbm, ← mortonSum_comm]; rfl
      exact ⟨κ, C, hκ, h.and (hC.mono fun N h => h.2)⟩
    · rw [abs_of_neg hs] at hbm
      obtain ⟨κ, hκ, h⟩ := h m (fun N => invert (R N)) hm fun N hN => by
        have h := congrArg invert (hR N hN)
        simp only [map_mul, map_sub, invert_T, neg_neg] at h
        rw [← neg_sub, neg_mul, h, ← hbm, ← mortonSum_neg_right, ← mortonSum_comm]
        rfl
      refine ⟨κ, C, hκ, (h.and (hC.mono fun N h => h.2)).mono fun N hN => ⟨?_, hN.2⟩⟩
      simpa only [rootArg, valueAt_invert, RCLike.norm_conj] using hN.1
  intro m R hm hR
  obtain ⟨κ, hκ, h⟩ := exists_gaussSum_two_ge m hm fun N hN =>
    (balanceSum_eq_zero_and_norm_gaussSum (by omega) le_rfl hN (hR N hN)).1
  refine ⟨κ / (4 * ((2 * m + 1) * 2 : ℕ)), by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with N hN hN0
  rw [← (balanceSum_eq_zero_and_norm_gaussSum (by omega) le_rfl hN0 (hR N hN0)).2] at hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (hN.trans_eq ?_)) hN' <;> ring

end Canon.WhiteheadDouble

end
