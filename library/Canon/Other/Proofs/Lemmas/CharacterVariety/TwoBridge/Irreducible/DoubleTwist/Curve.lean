import Canon.Other.Proofs.Lemmas.Algebra.SmoothBivariate
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.DoubleTwist.Equation
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.TwistCriticalValues
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The curve of a double twist knot is irreducible

A singular point of the equation of `J(k, l)` is a pair of critical points of the twist functions
of `k` and `l` with one critical value, and there is none for `k ≠ l`.

## Main results

* `Canon.CharacterVariety.DoubleTwist.irreducible_map_twistEquation`
-/

noncomputable section

open Polynomial Polynomial.Bivariate Complex

namespace Canon.CharacterVariety.DoubleTwist

theorem twistTop_add_two (R : Type*) [CommRing R] (k : ℤ) :
    twistTop R (k + 2) = X * twistTop R k - twistBottom R k ∧
      twistBottom R (k + 2) = twistTop R k := by
  rcases Int.even_or_odd' k with ⟨a, rfl | rfl⟩
  · rw [show 2 * a + 2 = 2 * (a + 1) by ring, (twistTop_two_mul R a).1, (twistTop_two_mul R a).2,
      (twistTop_two_mul R (a + 1)).1, (twistTop_two_mul R (a + 1)).2, Chebyshev.S_sub_two,
      show a + 1 - 2 = a - 1 by ring, show a + 1 - 1 = a by ring, Chebyshev.S_add_one]
    exact ⟨by ring, rfl⟩
  · rw [show 2 * a + 1 + 2 = 2 * (a + 1) + 1 by ring, (twistTop_two_mul_add_one R a).1,
      (twistTop_two_mul_add_one R a).2, (twistTop_two_mul_add_one R (a + 1)).1,
      (twistTop_two_mul_add_one R (a + 1)).2, add_sub_cancel_right, Chebyshev.S_add_one]
    exact ⟨rfl, rfl⟩

/-- A band with the opposite number of half twists has the inverse ratio. -/
theorem twistTop_neg (R : Type*) [CommRing R] (k : ℤ) : ∃ ε : R, ε * ε = 1 ∧
    twistTop R (-k) = C ε * twistBottom R k ∧ twistBottom R (-k) = C ε * twistTop R k := by
  rcases Int.even_or_odd' k with ⟨a, rfl | rfl⟩
  · refine ⟨1, one_mul 1, ?_⟩
    rw [C_1, one_mul, one_mul, ← mul_neg, (twistTop_two_mul R (-a)).1, (twistTop_two_mul R (-a)).2,
      (twistTop_two_mul R a).1, (twistTop_two_mul R a).2, Chebyshev.S_neg R a,
      show -a - 1 = -(a + 1) by ring, show -a - 2 = -(a + 1 + 1) by ring, Chebyshev.S_neg,
      Chebyshev.S_neg, show a + 1 - 2 = a - 1 by ring, show a + 1 + 1 - 2 = a by ring]
    constructor <;> ring
  · refine ⟨-1, by ring, ?_⟩
    rw [show -(2 * a + 1) = 2 * (-(a + 1)) + 1 by ring, (twistTop_two_mul_add_one R (-(a + 1))).1,
      (twistTop_two_mul_add_one R (-(a + 1))).2, (twistTop_two_mul_add_one R a).1,
      (twistTop_two_mul_add_one R a).2, Chebyshev.S_neg, show -(a + 1) - 1 = -(a + 1 + 1) by ring,
      Chebyshev.S_neg, show a + 1 - 2 = a - 1 by ring, show a + 1 + 1 - 2 = a by ring, C_neg, C_1]
    constructor <;> ring

theorem twist_zero_one (R : Type*) [CommRing R] :
    twistTop R (0 : ℕ) = 1 ∧ twistBottom R (0 : ℕ) = 1 ∧
      twistTop R (1 : ℕ) = 1 ∧ twistBottom R (1 : ℕ) = 0 := by
  simp [twistTop, twistBottom]

theorem isCoprime_twist (n : ℕ) : IsCoprime (twistTop ℂ n) (twistBottom ℂ n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [twistTop, twistBottom, isCoprime_one_left]
  | one => simp [twistTop, twistBottom, isCoprime_one_left]
  | more n ih =>
    obtain ⟨h₁, h₂⟩ := twistTop_add_two ℂ (n : ℤ)
    rw [Nat.cast_add, Nat.cast_ofNat, h₁, h₂, sub_eq_neg_add, mul_comm]
    exact ih.symm.neg_left.add_mul_left_left X |> fun h => by simpa [mul_comm] using h

theorem monic_natDegree_twist {n : ℕ} (hn : 2 ≤ n) :
    (twistTop ℂ n).Monic ∧ (twistTop ℂ n).natDegree = n / 2 ∧
      (twistBottom ℂ n).Monic ∧ (twistBottom ℂ n).natDegree + 1 = n / 2 := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more n ih _ =>
    obtain ⟨h₁, h₂⟩ := twistTop_add_two ℂ (n : ℤ)
    rw [Nat.cast_add, Nat.cast_ofNat, h₁, h₂]
    rcases lt_or_ge n 2 with h | h
    · obtain ⟨e₁, e₂, e₃, e₄⟩ := twist_zero_one ℂ
      interval_cases n
      · rw [e₁, e₂, mul_one, ← C_1]
        exact ⟨monic_X_sub_C 1, natDegree_X_sub_C 1, monic_one, by simp⟩
      · rw [e₃, e₄, mul_one, sub_zero]
        exact ⟨monic_X, natDegree_X, monic_one, by simp⟩
    · obtain ⟨hm, hd, -, hd'⟩ := ih h
      have hlt : (twistBottom ℂ n).natDegree < (X * twistTop ℂ n).natDegree := by
        rw [natDegree_X_mul hm.ne_zero]
        omega
      refine ⟨(monic_X.mul hm).sub_of_left (degree_lt_degree hlt), ?_, hm, ?_⟩
      · rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_mul hm.ne_zero]
        omega
      · omega

/-- With `t = z + 1 / z` the ratio is `(W z + 1) / (W + z)` for `W = (-1) ^ n z ^ n`. -/
theorem exists_mul_eval_twist (n : ℕ) {z : ℂ} (hz : z ≠ 0) : ∃ μ : ℂ, (z ^ 2 ≠ 1 → μ ≠ 0) ∧
    μ * (twistTop ℂ n).eval (z + z⁻¹) = (-1) ^ n * z ^ n * z + 1 ∧
      μ * (twistBottom ℂ n).eval (z + z⁻¹) = (-1) ^ n * z ^ n + z := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := twist_zero_one ℂ
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨z + 1, fun h h0 => h (by rw [eq_neg_of_add_eq_zero_left h0]; ring), ?_, ?_⟩ <;>
      simp only [e₁, e₂, eval_one] <;> ring
  | one =>
    refine ⟨1 - z ^ 2, fun h h0 => h (sub_eq_zero.1 h0).symm, ?_, ?_⟩ <;>
      simp only [e₃, e₄, eval_one, eval_zero] <;> ring
  | more n ih =>
    obtain ⟨μ, hμ, hT, hD⟩ := ih
    obtain ⟨h₁, h₂⟩ := twistTop_add_two ℂ (n : ℤ)
    refine ⟨μ * z, fun h => mul_ne_zero (hμ h) hz, ?_, ?_⟩ <;>
      simp only [Nat.cast_add, Nat.cast_ofNat, h₁, h₂, eval_sub, eval_mul, eval_X]
    · linear_combination (z * (z + z⁻¹)) * hT - z * hD +
        ((-1) ^ n * z ^ n * z + 1) * mul_inv_cancel₀ hz
    · linear_combination z * hT

/-- The Wronskian of numerator and denominator is positive on the real line. -/
theorem exists_wronskian_pos {n : ℕ} (hn : 2 ≤ n) (t : ℝ) : ∃ w : ℝ, 0 < w ∧
    (derivative (twistTop ℂ n)).eval (t : ℂ) * (twistBottom ℂ n).eval (t : ℂ) -
      (twistTop ℂ n).eval (t : ℂ) * (derivative (twistBottom ℂ n)).eval (t : ℂ) = w := by
  suffices h : ∀ m : ℕ, ∃ x y w : ℝ, (twistTop ℂ m).eval (t : ℂ) = x ∧
      (twistBottom ℂ m).eval (t : ℂ) = y ∧
      ((derivative (twistTop ℂ m)).eval (t : ℂ) * (twistBottom ℂ m).eval (t : ℂ) -
        (twistTop ℂ m).eval (t : ℂ) * (derivative (twistBottom ℂ m)).eval (t : ℂ) = w) ∧
      0 ≤ w ∧ (2 ≤ m → 0 < w) ∧ (m < 2 → x = 1) by
    obtain ⟨x, y, w, -, -, hw, -, hpos, -⟩ := h n
    exact ⟨w, hpos hn, hw⟩
  intro m
  obtain ⟨e₁, e₂, e₃, e₄⟩ := twist_zero_one ℂ
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨1, 1, 0, by simp [twistTop], by simp [twistBottom],
      by simp [twistTop, twistBottom], le_rfl, by omega,
      fun _ => rfl⟩
  | one => exact ⟨1, 0, 0, by simp [twistTop], by simp [twistBottom],
      by simp [twistTop, twistBottom], le_rfl, by omega,
      fun _ => rfl⟩
  | more m ih =>
    obtain ⟨x, y, w, hx, hy, hw, hw0, hw2, hx1⟩ := ih
    obtain ⟨h₁, h₂⟩ := twistTop_add_two ℂ (m : ℤ)
    refine ⟨t * x - y, x, x ^ 2 + w, ?_, ?_, ?_, by positivity, fun _ => ?_, by omega⟩ <;>
      try simp only [Nat.cast_add, Nat.cast_ofNat, h₁, h₂, eval_sub, eval_mul, eval_X,
        derivative_sub, derivative_mul, derivative_X, one_mul, eval_add, hx, hy, ofReal_sub,
        ofReal_mul]
    · rw [hx, hy] at hw
      push_cast
      linear_combination hw
    · rcases lt_or_ge m 2 with h | h
      · rw [hx1 h]
        linarith
      · have := hw2 h
        positivity

/-- A zero of the Wronskian is a critical point of the twist function. -/
theorem exists_isTwistCritical {n : ℕ} (hn : 2 ≤ n) {t : ℂ}
    (h : (derivative (twistTop ℂ n)).eval t * (twistBottom ℂ n).eval t -
      (twistTop ℂ n).eval t * (derivative (twistBottom ℂ n)).eval t = 0) :
    ∃ z W μ : ℂ, IsTwistCritical n z W ∧ μ ≠ 0 ∧ μ * (twistTop ℂ n).eval t = W * z + 1 ∧
      μ * (twistBottom ℂ n).eval t = W + z := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (t ^ 2 - 4)
  set z := (t + r) / 2 with hzdef
  have hmul : z * (t - z) = 1 := by rw [hzdef]; linear_combination (1 / 4 : ℂ) * hr
  have hz : z ≠ 0 := fun h0 => by simp [h0] at hmul
  have ht : t = z + z⁻¹ := by
    rw [← eq_inv_of_mul_eq_one_right hmul]
    ring
  have hsq : z ^ 2 ≠ 1 := fun h1 => by
    have : t = ((2 * z.re : ℝ) : ℂ) := by
      rcases sq_eq_one_iff.1 h1 with h2 | h2 <;> rw [ht, h2] <;> norm_num
    rw [this] at h
    obtain ⟨w, hw, he⟩ := exists_wronskian_pos hn (2 * z.re)
    rw [he, ofReal_eq_zero] at h
    exact hw.ne' h
  obtain ⟨μ, hμ, hT, hD⟩ := exists_mul_eval_twist n hz
  set T := twistTop ℂ n
  set D := twistBottom ℂ n
  set ε : ℂ := (-1) ^ n
  set g : ℂ → ℂ := fun y => (ε * (y ^ n * y) + 1) * D.eval (y + y⁻¹) -
    (ε * y ^ n + y) * T.eval (y + y⁻¹)
  have hg : g =ᶠ[nhds z] fun _ => 0 := by
    filter_upwards [IsOpen.mem_nhds isOpen_compl_singleton hz,
      (continuous_pow 2).continuousAt.eventually_ne hsq] with y hy hy2
    obtain ⟨ν, hν, hTy, hDy⟩ := exists_mul_eval_twist n hy
    refine mul_left_cancel₀ (hν hy2) ?_
    simp only [g]
    linear_combination (ε * (y ^ n * y) + 1) * hDy - (ε * y ^ n + y) * hTy
  have ht' : HasDerivAt (fun y : ℂ => y + y⁻¹) (1 + -(z ^ 2)⁻¹) z :=
    (hasDerivAt_id z).add (hasDerivAt_inv hz)
  have h1 : HasDerivAt (fun y : ℂ => ε * (y ^ n * y) + 1)
      (ε * ((n * z ^ (n - 1)) * z + z ^ n * 1)) z :=
    (((hasDerivAt_pow n z).mul (hasDerivAt_id z)).const_mul ε).add_const 1
  have h2 : HasDerivAt (fun y : ℂ => ε * y ^ n + y) (ε * (n * z ^ (n - 1)) + 1) z :=
    ((hasDerivAt_pow n z).const_mul ε).add (hasDerivAt_id z)
  have hd := (h1.mul ((Polynomial.hasDerivAt D (z + z⁻¹)).comp z ht')).sub
    (h2.mul ((Polynomial.hasDerivAt T (z + z⁻¹)).comp z ht'))
  have e := hd.unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq hg)
  have hεsq : ε * ε = 1 := by rw [← mul_pow]; norm_num
  have hW : ε * z ^ n ≠ 0 := mul_ne_zero (left_ne_zero_of_mul_eq_one hεsq) (pow_ne_zero _ hz)
  have hpred : z ^ (n - 1) = z ^ n / z := by rw [eq_div_iff hz, ← pow_succ]; congr 1; omega
  rw [← ht] at hT hD
  simp only [Function.comp_apply, ← ht, hpred] at e
  refine ⟨z, ε * z ^ n, μ, ⟨hz, hsq, ?_, ?_⟩, hμ hsq, hT, hD⟩
  · rcases neg_one_pow_eq_or ℂ n with h | h <;> simp [ε, h]
  · set W := ε * z ^ n
    have key : W ^ 2 - 1 + n * W * (z - z⁻¹) = 0 := by
      have e' := congrArg (fun y => μ * z ^ 2 * y) e
      simp only [mul_zero] at e'
      generalize eval t T = a at hT h e'
      generalize eval t D = b at hD h e'
      generalize eval t (derivative D) = b' at h e'
      generalize eval t (derivative T) = a' at h e'
      field_simp at e' ⊢
      refine mul_left_cancel₀ hz ?_
      linear_combination e' - (n + 1) * W * z ^ 2 * hD + z * (n * W + z) * hT +
        (z ^ 2 - 1) * μ ^ 2 * h + (z ^ 2 - 1) * μ * b' * hT - (z ^ 2 - 1) * μ * a' * hD
    field_simp at key ⊢
    linear_combination key

theorem squarefree_twist {n : ℕ} (hn : 2 ≤ n) :
    Squarefree (twistTop ℂ n) ∧ Squarefree (twistBottom ℂ n) := by
  have key : ∀ t : ℂ, ((twistTop ℂ n).eval t = 0 → (derivative (twistTop ℂ n)).eval t ≠ 0) ∧
      ((twistBottom ℂ n).eval t = 0 → (derivative (twistBottom ℂ n)).eval t ≠ 0) := by
    intro t
    constructor <;> intro h₀ h₁ <;>
      obtain ⟨z, W, μ, hc, -, hT, hD⟩ := exists_isTwistCritical hn (t := t) (by simp [h₀, h₁])
    all_goals
      have hz := hc.ne_zero
      have hW : W ≠ 0 := hc.ne_zero'
      have e := hc.sub_inv
      have hne : z - z⁻¹ ≠ 0 := fun h => hc.sq_ne_one (by
        field_simp at h
        linear_combination h)
    · rw [h₀, mul_zero] at hT
      have : W = -z⁻¹ := by field_simp; linear_combination -hT
      rw [this, inv_neg, inv_inv] at e
      have : ((n : ℂ) + 1) * (z - z⁻¹) = 0 := by linear_combination e
      rcases mul_eq_zero.1 this with h | h
      · exact Nat.cast_add_one_ne_zero n h
      · exact hne h
    · rw [h₀, mul_zero] at hD
      have : W = -z := by linear_combination -hD
      rw [this, inv_neg] at e
      have : ((n : ℂ) - 1) * (z - z⁻¹) = 0 := by linear_combination e
      rcases mul_eq_zero.1 this with h | h
      · rw [sub_eq_zero, Nat.cast_eq_one] at h
        omega
      · exact hne h
  constructor <;> refine Polynomial.Separable.squarefree ?_ <;>
    rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ] <;>
    intro t <;> simp only [coe_aeval_eq_eval] <;>
    refine or_iff_not_imp_left.2 fun h => ?_
  · exact (key t).1 (not_not.1 h)
  · exact (key t).2 (not_not.1 h)

theorem isCoprime_twist_int (k : ℤ) : IsCoprime (twistTop ℂ k) (twistBottom ℂ k) := by
  rcases Int.natAbs_eq k with h | h
  · rw [h]
    exact isCoprime_twist _
  · obtain ⟨ε, hε, h₁, h₂⟩ := twistTop_neg ℂ (k.natAbs : ℤ)
    have hu : IsUnit (C ε) := isUnit_C.2 (.of_mul_eq_one ε hε)
    rw [h, h₁, h₂, isCoprime_mul_unit_left hu]
    exact (isCoprime_twist _).symm

/-- The degrees of numerator and denominator differ by one. -/
theorem natDegree_twist {k : ℤ} (hk : 2 ≤ k.natAbs) :
    twistTop ℂ k ≠ 0 ∧ twistBottom ℂ k ≠ 0 ∧ Squarefree (twistTop ℂ k) ∧
      Squarefree (twistBottom ℂ k) ∧
      ((twistTop ℂ k).natDegree = (twistBottom ℂ k).natDegree + 1 ∨
        (twistBottom ℂ k).natDegree = (twistTop ℂ k).natDegree + 1) := by
  obtain ⟨hT, hdT, hD, hdD⟩ := monic_natDegree_twist hk
  obtain ⟨sT, sD⟩ := squarefree_twist hk
  rcases Int.natAbs_eq k with h | h <;> rw [h]
  · exact ⟨hT.ne_zero, hD.ne_zero, sT, sD, .inl (by omega)⟩
  · obtain ⟨ε, hε, h₁, h₂⟩ := twistTop_neg ℂ (k.natAbs : ℤ)
    have hε0 : ε ≠ 0 := left_ne_zero_of_mul_eq_one hε
    have hu : IsUnit (C ε) := isUnit_C.2 (.of_mul_eq_one ε hε)
    rw [h₁, h₂, natDegree_C_mul hε0, natDegree_C_mul hε0]
    exact ⟨mul_ne_zero hu.ne_zero hD.ne_zero, mul_ne_zero hu.ne_zero hT.ne_zero,
      (squarefree_mul_iff.2 ⟨hu.isRelPrime_left, hu.squarefree, sD⟩),
      (squarefree_mul_iff.2 ⟨hu.isRelPrime_left, hu.squarefree, sT⟩), .inr (by omega)⟩

/-- A zero of the Wronskian determines, from the ratio there, a critical value with the sign of
the parameter. -/
theorem exists_value {k : ℤ} (hk : 2 ≤ k.natAbs) {t : ℂ}
    (h : (derivative (twistTop ℂ k)).eval t * (twistBottom ℂ k).eval t -
      (twistTop ℂ k).eval t * (derivative (twistBottom ℂ k)).eval t = 0) :
    ∃ z W : ℂ, IsTwistCritical k.natAbs z W ∧
      (twistTop ℂ k).eval t + (twistBottom ℂ k).eval t ≠ 0 ∧
      (k.sign : ℂ) * twistValue z W * ((twistTop ℂ k).eval t + (twistBottom ℂ k).eval t) =
        (twistBottom ℂ k).eval t - (twistTop ℂ k).eval t := by
  suffices key : ∀ {u b : ℂ} {z W μ : ℂ}, IsTwistCritical k.natAbs z W → μ ≠ 0 →
      μ * u = W * z + 1 → μ * b = W + z →
      u + b ≠ 0 ∧ twistValue z W * (u + b) = b - u by
    rcases Int.natAbs_eq k with hs | hs
    · rw [hs] at h
      obtain ⟨z, W, μ, hc, hμ, hT, hD⟩ := exists_isTwistCritical hk h
      obtain ⟨h₁, h₂⟩ := key hc hμ hT hD
      rw [← hs] at h₁ h₂
      have : k.sign = 1 := Int.sign_eq_one_of_pos (by omega)
      exact ⟨z, W, hc, h₁, by rw [this, Int.cast_one, one_mul, h₂]⟩
    · obtain ⟨ε, hε, e₁, e₂⟩ := twistTop_neg ℂ (k.natAbs : ℤ)
      rw [← hs] at e₁ e₂
      rw [e₁, e₂] at h ⊢
      simp only [derivative_C_mul, eval_mul, eval_C] at h ⊢
      obtain ⟨z, W, μ, hc, hμ, hT, hD⟩ := exists_isTwistCritical hk (t := t)
        (by linear_combination -h - (((derivative (twistTop ℂ k.natAbs)).eval t *
          (twistBottom ℂ k.natAbs).eval t - (twistTop ℂ k.natAbs).eval t *
            (derivative (twistBottom ℂ k.natAbs)).eval t)) * hε)
      obtain ⟨h₁, h₂⟩ := key hc hμ hT hD
      have : k.sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
      refine ⟨z, W, hc, ?_, ?_⟩
      · rw [← mul_add, add_comm ((twistBottom ℂ _).eval t)]
        exact mul_ne_zero (left_ne_zero_of_mul_eq_one hε) h₁
      · rw [this, Int.cast_neg, Int.cast_one]
        linear_combination -ε * h₂
  intro u b z W μ hc hμ hu hb
  have hn := hc.norm_ne_one hk
  have hzp : z + 1 ≠ 0 := fun h0 => by simp [eq_neg_of_add_eq_zero_left h0] at hn
  have hWp : W + 1 ≠ 0 := fun h0 => hn <| by
    have e := hc.norm_eq
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one, eq_comm,
      pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)] at e
    exact e
  have hsum : μ * (u + b) = (z + 1) * (W + 1) := by linear_combination hu + hb
  refine ⟨fun h0 => mul_ne_zero hzp hWp (by rw [← hsum, h0, mul_zero]), mul_left_cancel₀ hμ ?_⟩
  rw [mul_left_comm, hsum, twistValue, neg_mul, div_mul_cancel₀ _ (mul_ne_zero hzp hWp)]
  linear_combination hu - hb

/-- The degree and the leading coefficient of an equation with separated variables. -/
theorem natDegree_separated (A : ℂ[X]) {B P Q : ℂ[X]} (hB : B ≠ 0)
    (hPQ : P.natDegree < Q.natDegree) :
    (C A * P.map C - C B * Q.map C).natDegree = Q.natDegree ∧
      (C A * P.map C - C B * Q.map C).leadingCoeff = -(B * C Q.leadingCoeff) := by
  have hQ : Q ≠ 0 := fun h => by simp [h] at hPQ
  have hcoeff : (C A * P.map C - C B * Q.map C).coeff Q.natDegree = -(B * C Q.leadingCoeff) := by
    simp [coeff_eq_zero_of_natDegree_lt hPQ]
  have hdeg : (C A * P.map C - C B * Q.map C).natDegree = Q.natDegree := by
    refine natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_) (hcoeff ▸ ?_)
    · simp [coeff_eq_zero_of_natDegree_lt (hPQ.trans hj), coeff_eq_zero_of_natDegree_lt hj]
    · simp [hB, hQ]
  exact ⟨hdeg, by rw [leadingCoeff, hdeg, hcoeff]⟩

theorem lead_separated {A B P Q : ℂ[X]} (hA : A ≠ 0) (hB : B ≠ 0) (sA : Squarefree A)
    (sB : Squarefree B) (hne : P ≠ 0 ∧ Q ≠ 0)
    (hdeg : P.natDegree + 1 = Q.natDegree ∨ Q.natDegree + 1 = P.natDegree) :
    (C A * P.map C - C B * Q.map C).natDegree = max P.natDegree Q.natDegree ∧
      Squarefree (C A * P.map C - C B * Q.map C).leadingCoeff ∧
      min A.natDegree B.natDegree ≤ (C A * P.map C - C B * Q.map C).leadingCoeff.natDegree := by
  rcases hdeg with h | h
  · obtain ⟨e₁, e₂⟩ := natDegree_separated A hB (show P.natDegree < Q.natDegree by omega)
    have hu : IsUnit (-C Q.leadingCoeff) := (isUnit_C.2 (isUnit_iff_ne_zero.2 (by simp [hne]))).neg
    rw [e₁, e₂, ← mul_neg, natDegree_mul hB hu.ne_zero, natDegree_eq_zero_of_isUnit hu]
    exact ⟨by omega, squarefree_mul_iff.2 ⟨hu.isRelPrime_right, sB, hu.squarefree⟩, by omega⟩
  · obtain ⟨e₁, e₂⟩ := natDegree_separated B hA (show Q.natDegree < P.natDegree by omega)
    have hu : IsUnit (C P.leadingCoeff : ℂ[X]) :=
      isUnit_C.2 (isUnit_iff_ne_zero.2 (by simp [hne]))
    rw [← neg_sub (C B * Q.map C), natDegree_neg, leadingCoeff_neg, e₁, e₂, neg_neg,
      natDegree_mul hA hu.ne_zero, natDegree_eq_zero_of_isUnit hu]
    exact ⟨by omega, squarefree_mul_iff.2 ⟨hu.isRelPrime_right, sA, hu.squarefree⟩, by omega⟩

/-- The curve of `J(k, l)` is irreducible for `k ≠ l`. -/
theorem irreducible_map_twistEquation {k l : ℤ} (hk : 2 ≤ k.natAbs) (hl : 2 ≤ l.natAbs)
    (hkl : k ≠ l) : Irreducible ((twistEquation k l).map (algebraMap ℂ[X] (RatFunc ℂ))) := by
  obtain ⟨hQ, hP, sQ, sP, dk⟩ := natDegree_twist hk
  obtain ⟨hA, hB, sA, sB, dl⟩ := natDegree_twist hl
  have cPQ := isCoprime_twist_int k
  have cAB := isCoprime_twist_int l
  rw [twistEquation]
  set A := twistTop ℂ l with hAdef
  set B := twistBottom ℂ l with hBdef
  set P := twistBottom ℂ k with hPdef
  set Q := twistTop ℂ k with hQdef
  set H := C A * P.map C - C B * Q.map C with hH
  obtain ⟨eM, sL, -⟩ := lead_separated hA hB sA sB ⟨hP, hQ⟩ (by omega)
  obtain ⟨eN, sT, dT⟩ := lead_separated hP hQ sP sQ ⟨hA, hB⟩ (by omega)
  have hswap : Bivariate.swap H = C P * A.map C - C Q * B.map C := by
    rw [hH, map_sub, map_mul, map_mul, Bivariate.swap_C, Bivariate.swap_C, Bivariate.swap_map_C,
      Bivariate.swap_map_C]
    ring
  have hprim : H.IsPrimitive := by
    intro r hr
    by_contra hu
    rw [C_dvd_iff_dvd_coeff] at hr
    obtain ⟨x, hx⟩ : ∃ x, r.IsRoot x := by
      refine IsAlgClosed.exists_root r fun h0 => hu (isUnit_iff_degree_eq_zero.2 h0)
    have hj : ∀ j, A.eval x * P.coeff j - B.eval x * Q.coeff j = 0 := fun j => by
      have e := eval_eq_zero_of_dvd_of_eval_eq_zero (hr j) hx
      simpa [hH] using e
    have hfin : A.eval x = 0 ∧ B.eval x = 0 := by
      rcases dk with d | d
      · have e := hj Q.natDegree
        rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < Q.natDegree by omega), mul_zero,
          zero_sub, neg_eq_zero, mul_eq_zero] at e
        have hB0 := e.resolve_right (leadingCoeff_ne_zero.2 hQ)
        have e' := hj P.natDegree
        rw [hB0, zero_mul, sub_zero, mul_eq_zero] at e'
        exact ⟨e'.resolve_right (leadingCoeff_ne_zero.2 hP), hB0⟩
      · have e := hj P.natDegree
        rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < P.natDegree by omega), mul_zero,
          sub_zero, mul_eq_zero] at e
        have hA0 := e.resolve_right (leadingCoeff_ne_zero.2 hP)
        have e' := hj Q.natDegree
        rw [hA0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at e'
        exact ⟨hA0, e'.resolve_right (leadingCoeff_ne_zero.2 hQ)⟩
    have := aeval_ne_zero_of_isCoprime cAB x
    simp [coe_aeval_eq_eval, hfin] at this
  rw [← hprim.irreducible_iff_irreducible_map_fraction_map]
  refine irreducible_of_forall_not_singular hprim (by rw [eM]; rcases dk with d | d <;> simp [d])
      (by
    rw [hswap, eN]; rcases dl with d | d <;> simp [d]) sL
    (hswap ▸ sT) (by
      rw [hswap, eM]
      rcases dk with d | d <;> rw [d] at dT ⊢ <;> simpa using dT) fun x y h₀ h₁ h₂ => ?_
  rw [hswap] at h₂
  simp only [hH, evalEval_sub, evalEval_mul, evalEval_C, evalEval_map_C, derivative_sub,
    derivative_C_mul, derivative_map] at h₀ h₁ h₂
  have hPQ := aeval_ne_zero_of_isCoprime cPQ y
  have hAB := aeval_ne_zero_of_isCoprime cAB x
  simp only [coe_aeval_eq_eval] at hPQ hAB
  have wk : (derivative Q).eval y * P.eval y - Q.eval y * (derivative P).eval y = 0 := by
    rcases hAB with h | h
    · refine mul_left_cancel₀ h (a := A.eval x) ?_
      linear_combination (derivative Q).eval y * h₀ - Q.eval y * h₁
    · refine mul_left_cancel₀ h (a := B.eval x) ?_
      linear_combination (derivative P).eval y * h₀ - P.eval y * h₁
  have wl : (derivative A).eval x * B.eval x - A.eval x * (derivative B).eval x = 0 := by
    rcases hPQ with h | h
    · refine mul_left_cancel₀ h (a := Q.eval y) ?_
      linear_combination -(derivative A).eval x * h₀ + A.eval x * h₂
    · refine mul_left_cancel₀ h (a := P.eval y) ?_
      linear_combination -(derivative B).eval x * h₀ + B.eval x * h₂
  obtain ⟨z₁, W₁, c₁, n₁, v₁⟩ := exists_value hk wk
  obtain ⟨z₂, W₂, c₂, n₂, v₂⟩ := exists_value hl wl
  rw [← hPdef, ← hQdef] at n₁ v₁
  rw [← hAdef, ← hBdef] at n₂ v₂
  have hv : (k.sign : ℂ) * twistValue z₁ W₁ = l.sign * twistValue z₂ W₂ := by
    refine mul_right_cancel₀ n₁ (mul_right_cancel₀ n₂ ?_)
    linear_combination (A.eval x + B.eval x) * v₁ - (Q.eval y + P.eval y) * v₂ + 2 * h₀
  have hre := congrArg Complex.re hv
  simp only [mul_re, intCast_re, intCast_im, zero_mul, sub_zero] at hre
  have r₁ := c₁.re_twistValue_neg hk
  have r₂ := c₂.re_twistValue_neg hl
  have hsign : k.sign = l.sign := by
    rcases lt_or_gt_of_ne (show k ≠ 0 by omega) with hk0 | hk0 <;>
      rcases lt_or_gt_of_ne (show l ≠ 0 by omega) with hl0 | hl0 <;>
      simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, hk0, hl0] at hre ⊢ <;>
      push_cast at hre <;> linarith
  rw [hsign] at hv
  have hne : (l.sign : ℂ) ≠ 0 := by
    rw [Int.cast_ne_zero, Ne, Int.sign_eq_zero_iff_zero]
    omega
  have := c₁.eq_of_twistValue_eq hk hl c₂ (mul_left_cancel₀ hne hv)
  refine hkl ?_
  rw [← Int.sign_mul_natAbs k, ← Int.sign_mul_natAbs l, hsign, this]

end Canon.CharacterVariety.DoubleTwist

end
