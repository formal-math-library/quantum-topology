/-
Lagrangian subspaces that are the product of one line for each handle.
-/
import Canon.Lemmas.Walker.Turning.HandleValue

/-!
# Products of lines

A Lagrangian subspace that is the product of one null line for each handle has a diagonal matrix in
the frame over all characters.  For the lines of the standard handlebodies and for the line of the
coboundaries of one handle the entries are given explicitly.

## Main results

* `ComparisonTheorems.Walker.hasMatrix_diagonal`: the matrix of a product of lines.
* `ComparisonTheorems.Walker.handleForm_angleVector`: the entry for a line of one handle.
-/

open Complex Set
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

/-- The products of a vector with the two vectors of the frame. -/
lemma handleForm_mul_stripVector {P Q : ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) (hP' : conj P = P⁻¹)
    (hQ' : conj Q = Q⁻¹) (σ X Y : ℂ) :
    handleForm (P ^ 2 * Q ^ 2) (P ^ 2 * Q⁻¹ ^ 2) (X * (P * Q), Y * (P * Q⁻¹)) (stripVector σ P Q) =
      2 * I * P⁻¹ * (P + P⁻¹) * (conj σ * X - Y) +
        I * (conj σ * (P * Q + P⁻¹ * Q⁻¹) + (P * Q⁻¹ + P⁻¹ * Q)) *
          (X * (P * Q⁻¹ - P⁻¹ * Q) - Y * (P * Q - P⁻¹ * Q⁻¹)) := by
  simp only [handleForm, handleCup, stripVector, map_sub, map_add, map_mul, map_pow, map_inv₀, hP',
    hQ', inv_inv, map_one, conj_conj]
  field_simp
  ring

/-- The null vector of a handle whose components have the angles of the character at the two
generators and the absolute values `X` and `Y`, up to signs. -/
def angleVector (x y X Y : ℝ) : ℂ × ℂ := (X * exp (2 * π * x * I), Y * exp (2 * π * y * I))

/-- The coordinates of `angleVector`. -/
lemma handleForm_angleVector {x y X Y : ℝ}
    (h : X * Real.sin (2 * π * y) = Y * Real.sin (2 * π * x)) (hXY : X ≠ 0 ∨ Y ≠ 0) :
    handleForm (exp (4 * π * x * I)) (exp (4 * π * y * I)) (angleVector x y X Y)
        (frameVector 1 x y) ≠ 0 ∧
      handleForm (exp (4 * π * x * I)) (exp (4 * π * y * I)) (angleVector x y X Y)
          (frameVector (-1) x y) =
        -(exp (-(8 * π * round (2 * (x + y)) * x) * I) *
            (((-1) ^ round (2 * (x + y)) * X + Y * I) / ((-1) ^ round (2 * (x + y)) * X - Y * I))) *
          handleForm (exp (4 * π * x * I)) (exp (4 * π * y * I)) (angleVector x y X Y)
            (frameVector 1 x y) := by
  have hc := (cos_strip_pos x y).ne'
  set k := round (2 * (x + y)) with hk
  have hk1 : exp (2 * π * (k : ℝ) * I) = 1 := by
    rw [exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩
  have hs : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
    rw [← mul_zpow, neg_mul_neg, one_mul, one_zpow]
  have h0 (u w : ℂ × ℂ) (c : ℂ) (α β : ℂ) :
      handleForm α β u (c • w) = conj c * handleForm α β u w := by
    simpa using handleForm_smul_smul α β 1 c u w
  have h1 (t : ℝ) : exp (t * I) - (exp (t * I))⁻¹ = 2 * I * Real.sin t := by
    rw [← exp_neg, ofReal_sin, ← neg_mul]
    linear_combination (-I) * Complex.two_sin (t : ℂ) + (exp (t * I) - exp (-t * I)) * I_sq
  have e0 : (-1 : ℂ) ^ k = exp (-(π * k : ℝ) * I) := by
    rw [← exp_neg_pi_mul_I, ← exp_int_mul]
    push_cast
    ring_nf
  have e1 : exp ((π * (x + y - k / 2) : ℝ) * I) * exp ((π * (x - y - k / 2) : ℝ) * I) =
      (-1) ^ k * exp ((2 * π * x : ℝ) * I) := by
    rw [e0, ← exp_add, ← exp_add]
    push_cast
    ring_nf
  have e2 : exp ((π * (x + y - k / 2) : ℝ) * I) * (exp ((π * (x - y - k / 2) : ℝ) * I))⁻¹ =
      exp ((2 * π * y : ℝ) * I) := by
    rw [← exp_neg, ← exp_add]
    push_cast
    ring_nf
  have hu : angleVector x y X Y = (((-1) ^ k * X : ℂ) *
      (exp ((π * (x + y - k / 2) : ℝ) * I) * exp ((π * (x - y - k / 2) : ℝ) * I)),
      (Y : ℂ) * (exp ((π * (x + y - k / 2) : ℝ) * I) *
        (exp ((π * (x - y - k / 2) : ℝ) * I))⁻¹)) := by
    rw [e1, e2, angleVector]
    push_cast
    refine Prod.ext ?_ rfl
    linear_combination (-(X : ℂ) * exp (2 * π * x * I)) * hs
  have h2 (s : ℤ) := handleForm_mul_stripVector (exp_ne_zero _) (exp_ne_zero _)
    (conj_exp_ofReal_mul_I (π * (x + y - k / 2))) (conj_exp_ofReal_mul_I (π * (x - y - k / 2)))
    ((s : ℂ) * I) ((-1) ^ k * X) Y
  have h3 : (-1 : ℂ) ^ k * X * (exp ((π * (x + y - k / 2) : ℝ) * I) *
      (exp ((π * (x - y - k / 2) : ℝ) * I))⁻¹ - (exp ((π * (x + y - k / 2) : ℝ) * I))⁻¹ *
        exp ((π * (x - y - k / 2) : ℝ) * I)) - Y * (exp ((π * (x + y - k / 2) : ℝ) * I) *
      exp ((π * (x - y - k / 2) : ℝ) * I) - (exp ((π * (x + y - k / 2) : ℝ) * I))⁻¹ *
        (exp ((π * (x - y - k / 2) : ℝ) * I))⁻¹) = 0 := by
    have e3 : (exp ((π * (x + y - k / 2) : ℝ) * I))⁻¹ * (exp ((π * (x - y - k / 2) : ℝ) * I))⁻¹ =
        (-1) ^ k * (exp ((2 * π * x : ℝ) * I))⁻¹ := by
      rw [← mul_inv, e1, mul_inv, inv_eq_of_mul_eq_one_left hs]
    have e4 : (exp ((π * (x + y - k / 2) : ℝ) * I))⁻¹ * exp ((π * (x - y - k / 2) : ℝ) * I) =
        (exp ((2 * π * y : ℝ) * I))⁻¹ := by
      rw [← e2, mul_inv, inv_inv]
    have h' : (X : ℂ) * Real.sin (2 * π * y) = Y * Real.sin (2 * π * x) := by exact_mod_cast h
    rw [e1, e2, e3, e4]
    linear_combination (-1 : ℂ) ^ k * (X * h1 (2 * π * y) - Y * h1 (2 * π * x) + 2 * I * h')
  simp only [h3, mul_zero, add_zero, ← hu, exp_sq_mul_exp_sq x y k hk1,
    exp_sq_mul_inv_sq x y k] at h2
  have h4 : conj ((I * exp (4 * π * x * I) ^ (-(-1 : ℤ))) ^ k) =
      exp (-(8 * π * k * x) * I) * conj ((I * exp (4 * π * x * I) ^ (-1 : ℤ)) ^ k) := by
    have h5 : conj (exp (4 * π * x * I)) = exp (4 * π * x * I) ^ (-1 : ℤ) := by
      rw [← exp_conj, ← exp_int_mul]
      simp [map_ofNat]
    have h6 : exp (-(8 * π * k * x) * I) = (exp (4 * π * x * I) ^ (-2 : ℤ)) ^ k := by
      rw [← exp_int_mul, ← exp_int_mul]
      push_cast
      ring_nf
    have h7 := exp_ne_zero (4 * π * x * I)
    rw [map_zpow₀, map_zpow₀, map_mul, map_mul, map_zpow₀, map_zpow₀, h5, h6, ← mul_zpow, neg_neg,
      zpow_one]
    congr 1
    rw [← zpow_mul, mul_left_comm, ← zpow_add₀ h7]
    norm_num
  have h5 : conj ((I * exp (4 * π * x * I) ^ (-1 : ℤ)) ^ k) ≠ 0 :=
    right_ne_zero_of_mul_eq_one (norm_phase x 1 k)
  have h6 : conj (4 * (√2 : ℂ) * Real.cos (π * (x + y - k / 2))) ≠ 0 := by
    rw [map_ne_zero]
    exact mul_ne_zero (by simp) (by exact_mod_cast hc)
  have h7 : exp ((π * (x + y - k / 2) : ℝ) * I) + (exp ((π * (x + y - k / 2) : ℝ) * I))⁻¹ ≠ 0 := by
    rw [exp_add_inv]
    exact mul_ne_zero two_ne_zero (by exact_mod_cast hc)
  have h8 : ((-1) ^ k * X - Y * I : ℂ) ≠ 0 := by
    have h9 : ((-1) ^ k * X - Y * I : ℂ) = ((-1 : ℝ) ^ k * X : ℝ) - (Y : ℝ) * I := by push_cast; rfl
    intro h10
    rw [h9] at h10
    have h11 := congrArg re h10
    have h12 := congrArg im h10
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one,
      sub_zero, zero_re, zero_im, zero_sub, add_zero, sub_self] at h11 h12
    rcases hXY with h13 | h13
    · exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) h13 h11
    · exact h13 (by linarith)
  rw [frameVector, frameVector, ← hk, frameVectorAt, frameVectorAt, h0, h0, h2, h2, map_div₀,
    map_div₀, h4]
  generalize conj ((I * exp (4 * π * x * I) ^ (-1 : ℤ)) ^ k) = A at h5
  generalize conj (4 * (√2 : ℂ) * Real.cos (π * (x + y - k / 2))) = B at h6
  have h9 := exp_ne_zero ((π * (x + y - k / 2) : ℝ) * I)
  generalize exp ((π * (x + y - k / 2) : ℝ) * I) = P at h7 h9
  simp only [Int.cast_neg, Int.cast_one, map_neg, conj_I, one_mul, neg_mul, neg_neg]
  generalize ((-1) ^ k * X : ℂ) = Z at h8 ⊢
  constructor
  · have h10 : -(I * Z) - Y ≠ 0 := fun h11 => h8 (by linear_combination I * h11 + Z * I_sq)
    exact mul_ne_zero (div_ne_zero h5 h6) (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero two_ne_zero I_ne_zero) (inv_ne_zero h9)) h7) h10)
  · have h10 : (Z + Y * I) / (Z - Y * I) * (-(I * Z) - Y) = -I * (Z + Y * I) := by
      rw [div_mul_eq_mul_div, div_eq_iff h8]
      linear_combination (-(Z + Y * I) * Y) * I_sq
    linear_combination (exp (-(8 * π * k * x * I)) * A / B * (2 * I * P⁻¹ * (P + P⁻¹))) *
      (h10 - Y * I_sq)

/-- The matrix of a product of lines, one for each handle. -/
theorem hasMatrix_diagonal {g : ℕ} {F : Type*} [Group F] (B : FreeGroupBasis (Fin g ⊕ Fin g) F)
    {a b : Fin g → F} (ha : ∀ i, B (Sum.inl i) = a i) (hb : ∀ i, B (Sum.inr i) = b i)
    {v : Additive F →+ ℝ} {u : Fin g → ℂ × ℂ} {t : Fin g → ℂ}
    (h₁ : ∀ i, handleForm (exp (4 * π * v (.ofMul (a i)) * I)) (exp (4 * π * v (.ofMul (b i)) * I))
      (u i) (frameVector 1 (v (.ofMul (a i))) (v (.ofMul (b i)))) ≠ 0)
    (h₂ : ∀ i, handleForm (exp (4 * π * v (.ofMul (a i)) * I)) (exp (4 * π * v (.ofMul (b i)) * I))
      (u i) (frameVector (-1) (v (.ofMul (a i))) (v (.ofMul (b i)))) = t i *
        handleForm (exp (4 * π * v (.ofMul (a i)) * I)) (exp (4 * π * v (.ofMul (b i)) * I))
          (u i) (frameVector 1 (v (.ofMul (a i))) (v (.ofMul (b i))))) :
    HasMatrix a b v (Matrix.diagonal t) {z | IsCrossed (character v) z ∧
      ∀ i, ∃ c : ℂ, handleValue a b (character v) z i = c • u i} := by
  obtain rfl : (fun i => B (Sum.inl i)) = a := funext ha
  obtain rfl : (fun i => B (Sum.inr i)) = b := funext hb
  have h (c : ℂ) (u w : ℂ × ℂ) (α β : ℂ) : handleForm α β (c • u) w = c * handleForm α β u w := by
    simpa using handleForm_smul_smul α β c 1 u w
  constructor
  · refine eq_univ_of_forall fun y => ?_
    let w := ofHandleValue B (character v) fun i => (y i / handleForm
      (exp (4 * π * v (.ofMul (B (Sum.inl i))) * I)) (exp (4 * π * v (.ofMul (B (Sum.inr i))) * I))
      (u i) (frameVector 1 (v (.ofMul (B (Sum.inl i)))) (v (.ofMul (B (Sum.inr i)))))) • u i
    refine ⟨w, ⟨isCrossed_ofHandleValue B _ _, fun i => ⟨_, handleValue_ofHandleValue B _ _ i⟩⟩,
      funext fun i => ?_⟩
    simp only [coordinate, LinearMap.coe_mk, AddHom.coe_mk, squareCharacter_character]
    rw [handleValue_ofHandleValue, h]
    exact div_mul_cancel₀ _ (h₁ i)
  · intro z hz
    funext i
    obtain ⟨c, hc⟩ := hz.2 i
    simp only [coordinate, LinearMap.coe_mk, AddHom.coe_mk, squareCharacter_character,
      Matrix.mulVec_diagonal]
    rw [hc, h, h, h₂]
    ring

end ComparisonTheorems.Walker
