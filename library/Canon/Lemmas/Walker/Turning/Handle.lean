/-
The hermitian form of one handle: a unitary frame over all characters.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# The hermitian form of one handle

A crossed homomorphism on the free group of a handle with generators `a`, `b`, on which the group
acts by the square of the character `a ↦ exp (2πi x)`, `b ↦ exp (2πi y)`, is given by its values at
`a` and `b`.  The cup product makes these pairs of complex numbers a hermitian plane with one
positive and one negative direction (`ComparisonTheorems.Walker.handleForm`).

We give an orthonormal basis of this plane which is continuous in `x` and `y` on the whole plane of
the logarithms, `ComparisonTheorems.Walker.frameVector`, and which changes by explicit phases when a half
integer is added to `x` or to `y`.

## Main results

* `ComparisonTheorems.Walker.handleForm_eq_sub`: the form in the coordinates of the frame.
* `ComparisonTheorems.Walker.continuous_frameVector`
* `ComparisonTheorems.Walker.frameVector_add_half`
-/

open Complex Set
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

/-- The cup product of two crossed homomorphisms of one handle, with the values `z` and `w` at the
two generators, on which these act by `α` and `β`. -/
def handleCup (α β : ℂ) (z w : ℂ × ℂ) : ℂ :=
  z.1 * conj (α * w.2) - ((1 - β) * z.1 + α * z.2) * conj (β * w.1)
    - ((1 - β) * z.1 + (α - 1) * z.2) * conj w.2

/-- The hermitian form of one handle. -/
def handleForm (α β : ℂ) (z w : ℂ × ℂ) : ℂ :=
  I / 2 * (handleCup α β z w - conj (handleCup α β w z))

/-- A vector of the plane of the handle with `α = P² Q²` and `β = P² Q⁻²`; for `σ = I` it is
positive and for `σ = -I` it is negative. -/
def stripVector (σ P Q : ℂ) : ℂ × ℂ :=
  (P * Q * ((P + P⁻¹) ^ 2 + Q ^ 2 - Q⁻¹ ^ 2 + σ * (P ^ 2 * Q ^ 2 - P⁻¹ ^ 2 * Q⁻¹ ^ 2)),
    P * Q⁻¹ * (P ^ 2 * Q⁻¹ ^ 2 - P⁻¹ ^ 2 * Q ^ 2 + σ * ((P + P⁻¹) ^ 2 - Q ^ 2 + Q⁻¹ ^ 2)))

/-- The form is linear in the first and conjugate linear in the second argument. -/
lemma handleForm_smul_smul (α β c d : ℂ) (z w : ℂ × ℂ) :
    handleForm α β (c • z) (d • w) = c * conj d * handleForm α β z w := by
  simp only [handleForm, handleCup, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, map_sub,
    map_add, conj_conj]
  ring

section Units

variable {P Q : ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) (hP' : conj P = P⁻¹) (hQ' : conj Q = Q⁻¹)
include hP hQ hP' hQ'

/-- The form is the difference of the squares of the coordinates along the two vectors
`stripVector`. -/
lemma handleForm_eq_stripVector (z w : ℂ × ℂ) :
    handleForm (P ^ 2 * Q ^ 2) (P ^ 2 * Q⁻¹ ^ 2) z w * (8 * (P + P⁻¹) ^ 2) =
      handleForm (P ^ 2 * Q ^ 2) (P ^ 2 * Q⁻¹ ^ 2) z (stripVector I P Q) *
        conj (handleForm (P ^ 2 * Q ^ 2) (P ^ 2 * Q⁻¹ ^ 2) w (stripVector I P Q)) -
      handleForm (P ^ 2 * Q ^ 2) (P ^ 2 * Q⁻¹ ^ 2) z (stripVector (-I) P Q) *
        conj (handleForm (P ^ 2 * Q ^ 2) (P ^ 2 * Q⁻¹ ^ 2) w (stripVector (-I) P Q)) := by
  have h1 : conj (P⁻¹) = P := by rw [map_inv₀, hP', inv_inv]
  have h2 : conj (Q⁻¹) = Q := by rw [map_inv₀, hQ', inv_inv]
  have h3 : conj (I / 2) = -I / 2 := by rw [map_div₀, conj_I, map_ofNat]
  simp only [handleForm, handleCup, stripVector, map_mul, map_sub, map_add, map_pow, hP', hQ', h1,
    h2, map_one, conj_conj, conj_I, map_neg, h3]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

end Units

/-- The vectors `stripVector` on the two sides of a line where two strips meet. -/
lemma stripVector_of_sq_eq_I {P Q : ℂ} (hP : P ^ 2 = I) (hQ : Q ≠ 0) :
    stripVector I P Q = Q⁻¹ ^ 2 • stripVector I P⁻¹ (-I * Q) ∧
      stripVector (-I) P Q = -Q ^ 2 • stripVector (-I) P⁻¹ (-I * Q) := by
  have h4 : P ^ 4 = -1 := by rw [show P ^ 4 = (P ^ 2) ^ 2 by ring, hP, I_sq]
  have h0 : P ≠ 0 := by rintro rfl; norm_num at h4
  have hi : P⁻¹ = -P ^ 3 := by field_simp; linear_combination h4
  have h6 : P ^ 6 = -P ^ 2 := by linear_combination P ^ 2 * h4
  have h8 : P ^ 8 = 1 := by linear_combination (P ^ 4 - 1) * h4
  have h10 : P ^ 10 = P ^ 2 := by linear_combination P ^ 2 * h8
  have h12 : P ^ 12 = -1 := by linear_combination P ^ 4 * h8 + h4
  have h14 : P ^ 14 = -P ^ 2 := by linear_combination P ^ 6 * h8 + h6
  have h20 : P ^ 20 = -1 := by linear_combination P ^ 12 * h8 + h12
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
  · simp only [stripVector, hi, ← hP, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
    ring_nf
    simp only [h4, h6, h8, h10, h12, h14, h20]
    ring

/-- A vector of the frame at the character with logarithm `(x, y)`, by a formula that is good on the
strip of the points with `2 (x + y)` near `k`.  It is positive for `s = 1` and negative for
`s = -1`. -/
def frameVectorAt (s k : ℤ) (x y : ℝ) : ℂ × ℂ :=
  ((I * exp (4 * π * x * I) ^ (-s)) ^ k / (4 * √2 * Real.cos (π * (x + y - k / 2)))) •
    stripVector (s * I) (exp ((π * (x + y - k / 2) : ℝ) * I)) (exp ((π * (x - y - k / 2) : ℝ) * I))

/-- The frame of the plane of the handle at the character with logarithm `(x, y)`: a positive unit
vector for `s = 1` and a negative one for `s = -1`. -/
def frameVector (s : ℤ) (x y : ℝ) : ℂ × ℂ :=
  frameVectorAt s (round (2 * (x + y))) x y

/-- The complex conjugate of a number of absolute value one is its inverse. -/
lemma conj_exp_ofReal_mul_I (t : ℝ) : conj (exp (t * I)) = (exp (t * I))⁻¹ := by
  rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, exp_neg]

/-- The sum of a number of absolute value one and its inverse. -/
lemma exp_add_inv (t : ℝ) : exp (t * I) + (exp (t * I))⁻¹ = 2 * Real.cos t := by
  rw [← exp_neg, ofReal_cos, ← neg_mul, two_cos]

/-- The character at the first generator, in the variables of a strip. -/
lemma exp_sq_mul_exp_sq (x y k : ℝ) (hk : exp (2 * π * k * I) = 1) :
    exp ((π * (x + y - k / 2) : ℝ) * I) ^ 2 * exp ((π * (x - y - k / 2) : ℝ) * I) ^ 2 =
      exp (4 * π * x * I) := by
  rw [← mul_one (_ * _), ← hk, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
  push_cast
  ring_nf

/-- The character at the second generator, in the variables of a strip. -/
lemma exp_sq_mul_inv_sq (x y k : ℝ) :
    exp ((π * (x + y - k / 2) : ℝ) * I) ^ 2 * (exp ((π * (x - y - k / 2) : ℝ) * I))⁻¹ ^ 2 =
      exp (4 * π * y * I) := by
  rw [← exp_neg, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  push_cast
  ring_nf

/-- The frame vectors of a strip have no pole in it. -/
lemma cos_strip_pos (x y : ℝ) : 0 < Real.cos (π * (x + y - round (2 * (x + y)) / 2)) := by
  have h := abs_le.1 (abs_sub_round (2 * (x + y)))
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos]

/-- The phases of the frame vectors have absolute value one. -/
lemma norm_phase (x : ℝ) (s k : ℤ) :
    (I * exp (4 * π * x * I) ^ (-s)) ^ k * conj ((I * exp (4 * π * x * I) ^ (-s)) ^ k) = 1 := by
  have h : ‖exp (4 * π * x * I)‖ = 1 := by
    rw [show (4 * π * x * I : ℂ) = ((4 * π * x : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  rw [mul_conj, normSq_eq_norm_sq, norm_zpow, norm_mul, norm_zpow, h]
  simp

/-- The hermitian form in the coordinates of the frame. -/
lemma handleForm_eq_sub (x y : ℝ) (z w : ℂ × ℂ) :
    handleForm (exp (4 * π * x * I)) (exp (4 * π * y * I)) z w =
      handleForm (exp (4 * π * x * I)) (exp (4 * π * y * I)) z (frameVector 1 x y) *
        conj (handleForm (exp (4 * π * x * I)) (exp (4 * π * y * I)) w (frameVector 1 x y)) -
      handleForm (exp (4 * π * x * I)) (exp (4 * π * y * I)) z (frameVector (-1) x y) *
        conj (handleForm (exp (4 * π * x * I)) (exp (4 * π * y * I)) w (frameVector (-1) x y)) := by
  have hc := (cos_strip_pos x y).ne'
  set k := round (2 * (x + y)) with hk
  have hk1 : exp (2 * π * (k : ℝ) * I) = 1 := by
    rw [exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩
  have hc' : ((Real.cos (π * (x + y - k / 2)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h3 : ((√2 : ℝ) : ℂ) ≠ 0 := by rintro h; simp [h] at h2
  have h4 : conj (4 * (√2 : ℂ) * Real.cos (π * (x + y - k / 2))) =
      4 * √2 * Real.cos (π * (x + y - k / 2)) := by
    rw [map_mul, map_mul, map_ofNat, conj_ofReal, conj_ofReal]
  have key (s : ℤ) (u : ℂ × ℂ) :
      handleForm (exp (4 * π * x * I)) (exp (4 * π * y * I)) z (frameVector s x y) *
        conj (handleForm (exp (4 * π * x * I)) (exp (4 * π * y * I)) u (frameVector s x y)) =
      handleForm (exp (4 * π * x * I)) (exp (4 * π * y * I)) z
          (stripVector (s * I) (exp ((π * (x + y - k / 2) : ℝ) * I))
            (exp ((π * (x - y - k / 2) : ℝ) * I))) *
        conj (handleForm (exp (4 * π * x * I)) (exp (4 * π * y * I)) u
          (stripVector (s * I) (exp ((π * (x + y - k / 2) : ℝ) * I))
            (exp ((π * (x - y - k / 2) : ℝ) * I)))) /
        (32 * (Real.cos (π * (x + y - k / 2)) : ℂ) ^ 2) := by
    have h (v : ℂ × ℂ) (c : ℂ) (v' : ℂ × ℂ) (α β : ℂ) :
        handleForm α β v (c • v') = conj c * handleForm α β v v' := by
      simpa using handleForm_smul_smul α β 1 c v v'
    have hn := norm_phase x s k
    rw [frameVector, ← hk, frameVectorAt, h, h, map_mul, conj_conj, map_div₀, h4]
    generalize (I * exp (4 * π * x * I) ^ (-s)) ^ k = p at hn ⊢
    generalize handleForm _ _ z (stripVector _ _ _) = A
    generalize handleForm _ _ u (stripVector _ _ _) = B
    generalize ((Real.cos (π * (x + y - k / 2)) : ℝ) : ℂ) = c at hc' ⊢
    field_simp
    rw [h2]
    linear_combination 32 * A * conj B * hn
  have h5 := handleForm_eq_stripVector (exp_ne_zero _) (exp_ne_zero _)
    (conj_exp_ofReal_mul_I (π * (x + y - k / 2))) (conj_exp_ofReal_mul_I (π * (x - y - k / 2))) z w
  rw [exp_sq_mul_exp_sq x y k hk1, exp_sq_mul_inv_sq x y k, exp_add_inv] at h5
  rw [key 1 w, key (-1) w, ← sub_div, eq_div_iff (by simpa using hc')]
  simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul] at h5 ⊢
  rw [← h5]
  ring

/-- The formulas for the frame on two neighbouring strips agree where the strips meet. -/
lemma frameVectorAt_add_one {s : ℤ} (hs : s = 1 ∨ s = -1) {k : ℤ} {x y : ℝ}
    (h : 2 * (x + y) = k + 1 / 2) : frameVectorAt s (k + 1) x y = frameVectorAt s k x y := by
  have hk1 : exp (2 * π * (k : ℝ) * I) = 1 := by
    rw [exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩
  have hα := exp_sq_mul_exp_sq x y k hk1
  have e1 : (π * (x + y - k / 2) : ℝ) = π / 4 := by linear_combination π / 2 * h
  have e2 : (π * (x + y - (k + 1 : ℤ) / 2) : ℝ) = -(π / 4) := by
    push_cast; linear_combination π / 2 * h
  have e3 : exp ((π * (x - y - (k + 1 : ℤ) / 2) : ℝ) * I) =
      -I * exp ((π * (x - y - k / 2) : ℝ) * I) := by
    rw [← exp_neg_pi_div_two_mul_I, ← exp_add]
    push_cast; ring_nf
  have e4 : exp ((-(π / 4) : ℝ) * I) = (exp ((π / 4 : ℝ) * I))⁻¹ := by
    rw [← exp_neg]; push_cast; ring_nf
  have e5 : exp ((π / 4 : ℝ) * I) ^ 2 = I := by
    rw [← exp_nat_mul]
    convert exp_pi_div_two_mul_I using 2
    push_cast
    ring
  obtain ⟨f1, f2⟩ := stripVector_of_sq_eq_I e5 (exp_ne_zero ((π * (x - y - k / 2) : ℝ) * I))
  rw [frameVectorAt, frameVectorAt, e1, e2, e3, e4, Real.cos_neg,
    zpow_add_one₀ (mul_ne_zero I_ne_zero (zpow_ne_zero _ (exp_ne_zero _)))]
  rw [e1, e5] at hα
  rcases hs with rfl | rfl
  · rw [Int.cast_one, one_mul, f1, smul_smul]
    have h1 : I * exp (4 * π * x * I) ^ (-1 : ℤ) =
        (exp ((π * (x - y - k / 2) : ℝ) * I))⁻¹ ^ 2 := by
      rw [← hα, zpow_neg_one]
      field_simp
    rw [h1]
    congr 1
    ring
  · rw [Int.cast_neg, Int.cast_one, neg_one_mul, f2, smul_smul]
    have h1 : I * exp (4 * π * x * I) ^ (- -1 : ℤ) =
        -exp ((π * (x - y - k / 2) : ℝ) * I) ^ 2 := by
      rw [← hα, neg_neg, zpow_one]
      linear_combination exp ((π * (x - y - k / 2) : ℝ) * I) ^ 2 * I_sq
    rw [h1]
    congr 1
    ring

/-- The frame is continuous on the whole plane of the logarithms. -/
lemma continuous_frameVector {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Continuous fun p : ℝ × ℝ => frameVector s p.1 p.2 := by
  have hl : LocallyFinite fun k : ℤ => Icc ((k : ℝ) - 1 / 2) (k + 1 / 2) :=
    locallyFinite_Icc_of_tendsto
      (Filter.tendsto_atTop_add_const_right _ _ tendsto_intCast_atTop_atTop)
      (Filter.tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.2 Filter.tendsto_id))
  have hg : Continuous fun p : ℝ × ℝ => 2 * (p.1 + p.2) := by fun_prop
  refine (hl.preimage_continuous hg).continuous (iUnion_eq_univ_iff.2 fun p => ?_)
    (fun k => isClosed_Icc.preimage hg) fun k => ?_
  · have h := abs_le.1 (abs_sub_round (2 * (p.1 + p.2)))
    exact ⟨round (2 * (p.1 + p.2)), by constructor <;> linarith⟩
  · refine ContinuousOn.congr (f := fun p => frameVectorAt s k p.1 p.2) ?_ fun p hp => ?_
    · have hc (p : ℝ × ℝ) (hp : p ∈ (fun p : ℝ × ℝ => 2 * (p.1 + p.2)) ⁻¹'
          Icc ((k : ℝ) - 1 / 2) (k + 1 / 2)) :
          (4 * √2 * Real.cos (π * (p.1 + p.2 - k / 2)) : ℂ) ≠ 0 := by
        have h := Real.cos_pos_of_mem_Ioo (x := π * (p.1 + p.2 - k / 2))
          (by constructor <;> nlinarith [Real.pi_pos, hp.1, hp.2])
        exact mul_ne_zero (by simp) (ofReal_ne_zero.2 h.ne')
      unfold frameVectorAt stripVector
      refine ContinuousOn.smul (ContinuousOn.div ?_ (by fun_prop) hc) ?_
      · refine Continuous.continuousOn ?_
        refine Continuous.zpow₀ (continuous_const.mul (Continuous.zpow₀ (by fun_prop) _ ?_)) _ ?_
        · simp
        · simp [zpow_ne_zero]
      · refine Continuous.continuousOn ?_
        fun_prop (disch := simp)
    · rcases hp.2.lt_or_eq with h | h
      · rw [frameVector, round_eq_iff.2 ⟨hp.1, h⟩]
      · have h1 : round (2 * (p.1 + p.2)) = k + 1 := round_eq_iff.2 (by
          push_cast; constructor <;> simp only at h <;> linarith)
        rw [frameVector, h1, frameVectorAt_add_one hs h]

/-- The vectors `stripVector` are odd in the second variable. -/
lemma stripVector_neg (σ P Q : ℂ) : stripVector σ P (-Q) = -stripVector σ P Q := by
  ext <;> simp [stripVector, inv_neg]

/-- When half integers are added to `x` and `y`, the character changes by signs, and the vectors of
the frame change by phases. -/
lemma frameVector_add_half (s m n : ℤ) (x y : ℝ) :
    frameVector s (x + m / 2) (y + n / 2) =
      ((-1) ^ n * (I * exp (4 * π * x * I) ^ (-s)) ^ (m + n)) • frameVector s x y := by
  have h1 : round (2 * (x + m / 2 + (y + n / 2))) = round (2 * (x + y)) + (m + n) := by
    rw [← round_add_intCast]
    congr 1
    push_cast
    ring
  have h2 : exp (4 * π * (x + m / 2 : ℝ) * I) = exp (4 * π * x * I) := by
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨m, by push_cast; ring⟩
  have h3 : I * exp (4 * π * x * I) ^ (-s) ≠ 0 :=
    mul_ne_zero I_ne_zero (zpow_ne_zero _ (exp_ne_zero _))
  have h4 (k : ℤ) : (π * (x + m / 2 + (y + n / 2) - (k + (m + n) : ℤ) / 2) : ℝ) =
      π * (x + y - k / 2) := by push_cast; ring
  have h5 (k : ℤ) : exp ((π * (x + m / 2 - (y + n / 2) - (k + (m + n) : ℤ) / 2) : ℝ) * I) =
      (-1) ^ n * exp ((π * (x - y - k / 2) : ℝ) * I) := by
    rw [← exp_neg_pi_mul_I, ← exp_int_mul, ← exp_add]
    congr 1
    push_cast
    ring
  rw [frameVector, frameVector, h1, frameVectorAt, frameVectorAt, h2, h4, h5, zpow_add₀ h3]
  rcases Int.even_or_odd n with hn | hn
  · rw [hn.neg_one_zpow, one_mul, one_mul, smul_smul]
    congr 1
    ring
  · rw [hn.neg_one_zpow, neg_one_mul, neg_one_mul, stripVector_neg, smul_neg, neg_smul, smul_smul]
    congr 2
    ring

end ComparisonTheorems.Walker
