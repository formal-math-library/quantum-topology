/-
A majorant for the Verma-type state sum of a braid word at `t = Q ^ N`.

Lemma-level file: no notion of the library is defined here.  Over a normed field, for labels
below `N`, the norm of the weight of a crossing at `t = Q ^ N` is at most a weight
`Crossing.linWeight α β` of a linear substitution (`β ^ l * (l + n choose n) * α ^ n`), with
two real parameters `α`, `β` that bound the factors `1 - Q ^ (N - j)` and the powers of `Q`.
The amplitudes for these weights are coefficients of the substitution of a matrix with
non-negative entries, which for `(α, β)` close to `(0, 1)` and a word whose permutation is a
full cycle contracts a positive vector once the row of the base point is removed.  This gives
a summable bound for the terms of the state sum that depends neither on `N` nor on `Q`.
-/
import Canon.Lemmas.MelvinMorton.Classical
import Canon.Lemmas.Matrix.MacMahonAnalytic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace MelvinMorton

universe u v

open MvPolynomial

/-- A bound for the norm of a Gaussian binomial coefficient in a normed field: the binomial
coefficient times a power of any bound `μ ≥ 1` for the norm of the variable. -/
theorem norm_gaussBinom_le {𝕜 : Type*} [NormedField 𝕜] (Q : 𝕜) (μ : ℝ) (h1 : 1 ≤ μ)
    (hQ : ‖Q‖ ≤ μ) (n k : ℕ) :
    ‖gaussBinom Q n k‖ ≤ (n.choose k : ℝ) * μ ^ (k * (n - k)) := by
  have h0 : (0 : ℝ) ≤ μ := zero_le_one.trans h1
  induction n generalizing k with
  | zero => cases k <;> simp [gaussBinom]
  | succ n ih =>
    cases k with
    | zero => simp [gaussBinom]
    | succ k =>
      rw [gaussBinom, Nat.choose_succ_succ, Nat.cast_add, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (ih k).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        refine pow_le_pow_right₀ h1 ?_
        have : n + 1 - (k + 1) = n - k := by omega
        rw [this]
        exact Nat.mul_le_mul_right _ (Nat.le_succ k)
      · rw [norm_mul, norm_pow]
        rcases Nat.lt_or_ge n (k + 1) with hlt | hge
        · rw [Nat.choose_eq_zero_of_lt hlt]
          have h2 := ih (k + 1)
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul] at h2
          have h3 : ‖gaussBinom Q n (k + 1)‖ = 0 := le_antisymm h2 (norm_nonneg _)
          rw [h3]
          simp
        · calc ‖Q‖ ^ (k + 1) * ‖gaussBinom Q n (k + 1)‖
              ≤ μ ^ (k + 1) * ((n.choose (k + 1) : ℝ) * μ ^ ((k + 1) * (n - (k + 1)))) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hQ _) (ih (k + 1)) (norm_nonneg _)
                  (pow_nonneg h0 _)
            _ = (n.choose (k + 1) : ℝ) * μ ^ ((k + 1) * (n + 1 - (k + 1))) := by
                have : (k + 1) * (n + 1 - (k + 1)) = (k + 1) + (k + 1) * (n - (k + 1)) := by
                  have h4 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
                  rw [h4]
                  ring
                rw [this, pow_add]
                ring

/-! ### The cut matrix of a linear substitution -/

section Model

variable {ι : Type u} [DecidableEq ι] [Fintype ι] {R : Type v} [CommRing R]

/-- The matrix of a word for the substitutions `Crossing.linMatrix α β` of its crossings, with
the row of the base position `o` replaced by zero. -/
def cutLinMatrix (α β : R) (w : List (Crossing ι)) (o : ι) : Matrix ι ι R :=
  Matrix.diagonal (fun i => if i = o then 0 else 1) * wordMatrixOf (fun c => c.linMatrix α β) w

/-- For a labelling with label `0` at the base position, the diagonal coefficient of the cut
matrix is the diagonal amplitude for the weights `Crossing.linWeight α β`. -/
theorem symCoeff_cutLinMatrix (α β : R) (w : List (Crossing ι)) (o : ι) (s : ι → ℕ)
    (hs : s o = 0) :
    Matrix.symCoeff (cutLinMatrix α β w o) (expo s) = ampOf (Crossing.linWeight α β) w s s := by
  rw [cutLinMatrix, Matrix.symCoeff_diagonal_mul,
    ← ampOf_diag_eq_symCoeff (Crossing.linWeight α β) (fun c => c.linMatrix α β)
      (fun c => c.coeff_bind₁_linMatrix α β)]
  have h : ∏ i, (if i = o then (0 : R) else 1) ^ (expo s) i = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i = o
    · subst hi
      simp [hs]
    · simp [hi]
  rw [h, one_mul]

omit [Fintype ι] in
/-- The transposition of a crossing sends the position that loses units to the one that gains
them. -/
theorem Crossing.swap_src (c : Crossing ι) : c.swap c.src = c.tgt := by
  unfold Crossing.src Crossing.tgt
  split_ifs
  · exact c.swap_left
  · exact c.swap_right

omit [Fintype ι] in
/-- The transposition of a crossing sends the position that gains units to the one that loses
them. -/
theorem Crossing.swap_tgt (c : Crossing ι) : c.swap c.tgt = c.src := by
  unfold Crossing.src Crossing.tgt
  split_ifs
  · exact c.swap_right
  · exact c.swap_left

/-- At `(α, β) = (0, 1)` the matrix of a crossing is the substitution by its transposition. -/
theorem Crossing.toMvPolynomial_linMatrix_zero_one (c : Crossing ι) (i : ι) :
    (c.linMatrix (0 : R) 1).toMvPolynomial i = X (c.swap i) := by
  rw [Crossing.linMatrix]
  by_cases hs : i = c.src
  · subst hs
    rw [toMvPolynomial_elemMatrix_left c.src_ne_tgt, Crossing.swap_src]
    simp
  · by_cases ht : i = c.tgt
    · subst ht
      rw [toMvPolynomial_elemMatrix_right c.src_ne_tgt, Crossing.swap_tgt]
    · rw [toMvPolynomial_elemMatrix_of_ne _ _ hs ht]
      have hl : i ≠ c.left := by
        intro h
        unfold Crossing.src at hs
        unfold Crossing.tgt at ht
        split_ifs at hs ht
        · exact hs h
        · exact ht h
      have hr : i ≠ c.right := by
        intro h
        unfold Crossing.src at hs
        unfold Crossing.tgt at ht
        split_ifs at hs ht
        · exact ht h
        · exact hs h
      rw [Crossing.swap_of_ne c hl hr]

/-- At `(α, β) = (0, 1)` the matrix of a word is the substitution by the inverse of its
permutation. -/
theorem toMvPolynomial_wordMatrixOf_linMatrix_zero_one (w : List (Crossing ι)) (i : ι) :
    (wordMatrixOf (fun c => c.linMatrix (0 : R) 1) w).toMvPolynomial i =
      X ((wordPerm w)⁻¹ i) := by
  induction w generalizing i with
  | nil => simp [wordMatrixOf, wordPerm, Matrix.toMvPolynomial_one]
  | cons c w ih =>
    rw [wordMatrixOf, Matrix.toMvPolynomial_mul, ih, bind₁_X_right,
      Crossing.toMvPolynomial_linMatrix_zero_one, wordPerm, mul_inv_rev, Equiv.Perm.mul_apply,
      Crossing.swap, Equiv.swap_inv]

end Model

/-! ### Domination of the weights at `t = Q ^ N` -/

section Bound

variable {ι : Type u}

/-- The weights `Crossing.linWeight α β` with non-negative real parameters are non-negative. -/
theorem Crossing.linWeight_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (c : Crossing ι)
    (s : ι → ℕ) (n : ℕ) : 0 ≤ c.linWeight α β s n := by
  unfold Crossing.linWeight
  positivity

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The norm of the weight of a positive crossing at `t = Q ^ N`, for labels below `N` before
and after the crossing, is at most the weight `Crossing.linWeight α (A ^ 2)`, for any bound
`α` for the factors `1 - Q ^ (N - j)` and any bound `A ≥ 1` for the powers `‖Q‖ ^ j`,
`j ≤ N`. -/
theorem Crossing.norm_weight_le_of_pos (Q : 𝕜ˣ) (N : ℕ) (A α : ℝ) (hA : 1 ≤ A)
    (hQ : ∀ j ≤ N, ‖(Q : 𝕜)‖ ^ j ≤ A)
    (hα : ∀ j ≤ N, ‖1 - (Q : 𝕜) ^ N * ((Q : 𝕜)⁻¹) ^ j‖ ≤ α)
    (c : Crossing ι) (hc : c.pos = true) (s : ι → ℕ) (n : ℕ) (h1 : s c.left < N)
    (h2 : s c.right + n < N) :
    ‖c.weight (Q ^ N) Q s n‖ ≤ c.linWeight α (A ^ 2) s n := by
  have hA0 : (0 : ℝ) ≤ A := zero_le_one.trans hA
  rw [Crossing.linWeight, Crossing.tgt, if_pos hc]
  set k := s c.left with hk
  set l := s c.right with hl
  -- the monomial factor
  have ha : ‖((Q ^ N : 𝕜ˣ) : 𝕜) ^ l * ((Q⁻¹ : 𝕜ˣ) : 𝕜) ^ (l * (k + 1))‖ ≤ A ^ l := by
    have hle : l * (k + 1) ≤ N * l := by
      rw [mul_comm N l]
      exact Nat.mul_le_mul_left _ (by omega)
    have hu : (Q ^ N) ^ l * (Q⁻¹) ^ (l * (k + 1)) = (Q ^ (N - (k + 1))) ^ l := by
      rw [← pow_mul, ← pow_mul, inv_pow, ← pow_sub Q hle, Nat.sub_mul, mul_comm (k + 1) l]
    have hu' := congrArg (Units.val (α := 𝕜)) hu
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hu'
    rw [Units.val_pow_eq_pow_val, hu', norm_pow, norm_pow]
    exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) (hQ _ (Nat.sub_le _ _)) l
  -- the Gaussian binomial coefficient
  have hb : ‖gaussBinom (Q : 𝕜) (l + n) n‖ ≤ ((l + n).choose n : ℝ) * A ^ l := by
    have hμ : (max 1 ‖(Q : 𝕜)‖) ^ n ≤ A := by
      rcases le_total 1 ‖(Q : 𝕜)‖ with h | h
      · rw [max_eq_right h]
        exact hQ n (by omega)
      · rw [max_eq_left h, one_pow]
        exact hA
    refine (norm_gaussBinom_le (Q : 𝕜) (max 1 ‖(Q : 𝕜)‖) (le_max_left _ _) (le_max_right _ _)
      (l + n) n).trans ?_
    rw [Nat.add_sub_cancel, pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) hμ l)
      (Nat.cast_nonneg _)
  -- the product
  have hc' : ‖∏ a ∈ Finset.range n,
      (1 - ((Q ^ N : 𝕜ˣ) : 𝕜) * ((Q⁻¹ : 𝕜ˣ) : 𝕜) ^ (k - a))‖ ≤ α ^ n := by
    rw [norm_prod]
    refine (Finset.prod_le_prod (fun a _ => norm_nonneg _) fun a _ => ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_range])
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    exact hα (k - a) (by omega)
  simp only [Crossing.weight, hc, if_true]
  rw [norm_mul, norm_mul]
  calc ‖((Q ^ N : 𝕜ˣ) : 𝕜) ^ l * ((Q⁻¹ : 𝕜ˣ) : 𝕜) ^ (l * (k + 1))‖ *
        ‖gaussBinom (Q : 𝕜) (l + n) n‖ *
        ‖∏ a ∈ Finset.range n, (1 - ((Q ^ N : 𝕜ˣ) : 𝕜) * ((Q⁻¹ : 𝕜ˣ) : 𝕜) ^ (k - a))‖
      ≤ A ^ l * (((l + n).choose n : ℝ) * A ^ l) * α ^ n :=
        mul_le_mul (mul_le_mul ha hb (norm_nonneg _) (pow_nonneg hA0 _)) hc' (norm_nonneg _)
          (mul_nonneg (pow_nonneg hA0 _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hA0 _)))
    _ = (A ^ 2) ^ l * ((l + n).choose n : ℝ) * α ^ n := by ring

/-- The norm of the weight of a negative crossing at `t = Q ^ N`, for labels below `N` before
and after the crossing, is at most the weight `Crossing.linWeight α (A ^ 2)`. -/
theorem Crossing.norm_weight_le_of_neg (Q : 𝕜ˣ) (N : ℕ) (A α : ℝ) (hA : 1 ≤ A)
    (hQ : ∀ j ≤ N, ‖(Q : 𝕜)‖ ^ j ≤ A) (hQ' : ∀ j ≤ N, ‖(Q : 𝕜)⁻¹‖ ^ j ≤ A)
    (hα' : ∀ j ≤ N, ‖1 - ((Q : 𝕜) ^ N)⁻¹ * (Q : 𝕜) ^ j‖ ≤ α)
    (c : Crossing ι) (hc : c.pos = false) (s : ι → ℕ) (n : ℕ) (h1 : s c.right < N)
    (h2 : s c.left + n < N) :
    ‖c.weight (Q ^ N) Q s n‖ ≤ c.linWeight α (A ^ 2) s n := by
  have hA0 : (0 : ℝ) ≤ A := zero_le_one.trans hA
  rw [Crossing.linWeight, Crossing.tgt, if_neg (by simp [hc])]
  set k := s c.left with hk
  set l := s c.right with hl
  -- the monomial factor
  have ha : ‖(((Q ^ N)⁻¹ : 𝕜ˣ) : 𝕜) ^ k * (Q : 𝕜) ^ (k * (l - n + 1))‖ ≤ A ^ k := by
    have hle : k * (l - n + 1) ≤ N * k := by
      rw [mul_comm N k]
      exact Nat.mul_le_mul_left _ (by omega)
    have hu : ((Q ^ N)⁻¹) ^ k * Q ^ (k * (l - n + 1)) = ((Q⁻¹) ^ (N - (l - n + 1))) ^ k := by
      have hle' : (l - n + 1) * k ≤ N * k := by
        rw [mul_comm (l - n + 1) k]
        exact hle
      rw [← pow_mul, inv_pow, inv_pow, ← pow_mul, Nat.sub_mul, pow_sub Q hle', mul_inv_rev,
        inv_inv, mul_comm (l - n + 1) k]
      exact mul_comm _ _
    have hu' := congrArg (Units.val (α := 𝕜)) hu
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] at hu'
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, hu', norm_pow, norm_pow]
    exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) (hQ' _ (Nat.sub_le _ _)) k
  -- the Gaussian binomial coefficient
  have hb : ‖gaussBinom (Q : 𝕜) (k + n) n‖ ≤ ((k + n).choose n : ℝ) * A ^ k := by
    have hμ : (max 1 ‖(Q : 𝕜)‖) ^ n ≤ A := by
      rcases le_total 1 ‖(Q : 𝕜)‖ with h | h
      · rw [max_eq_right h]
        exact hQ n (by omega)
      · rw [max_eq_left h, one_pow]
        exact hA
    refine (norm_gaussBinom_le (Q : 𝕜) (max 1 ‖(Q : 𝕜)‖) (le_max_left _ _) (le_max_right _ _)
      (k + n) n).trans ?_
    rw [Nat.add_sub_cancel, pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) hμ k)
      (Nat.cast_nonneg _)
  -- the product
  have hc' : ‖∏ a ∈ Finset.range n,
      (1 - (((Q ^ N)⁻¹ : 𝕜ˣ) : 𝕜) * (Q : 𝕜) ^ (l - a))‖ ≤ α ^ n := by
    rw [norm_prod]
    refine (Finset.prod_le_prod (fun a _ => norm_nonneg _) fun a _ => ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_range])
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    exact hα' (l - a) (by omega)
  simp only [Crossing.weight, hc, Bool.false_eq_true, if_false]
  rw [norm_mul, norm_mul]
  calc ‖(((Q ^ N)⁻¹ : 𝕜ˣ) : 𝕜) ^ k * (Q : 𝕜) ^ (k * (l - n + 1))‖ *
        ‖gaussBinom (Q : 𝕜) (k + n) n‖ *
        ‖∏ a ∈ Finset.range n, (1 - (((Q ^ N)⁻¹ : 𝕜ˣ) : 𝕜) * (Q : 𝕜) ^ (l - a))‖
      ≤ A ^ k * (((k + n).choose n : ℝ) * A ^ k) * α ^ n :=
        mul_le_mul (mul_le_mul ha hb (norm_nonneg _) (pow_nonneg hA0 _)) hc' (norm_nonneg _)
          (mul_nonneg (pow_nonneg hA0 _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hA0 _)))
    _ = (A ^ 2) ^ k * ((k + n).choose n : ℝ) * α ^ n := by ring

variable [DecidableEq ι] [Fintype ι]

/-- Amplitudes for non-negative real weights are non-negative. -/
theorem ampOf_nonneg {W : Crossing ι → (ι → ℕ) → ℕ → ℝ}
    (hW : ∀ c s n, 0 ≤ W c s n) (w : List (Crossing ι)) (s s' : ι → ℕ) :
    0 ≤ ampOf W w s s' := by
  induction w generalizing s with
  | nil =>
    rw [ampOf]
    split_ifs <;> norm_num
  | cons c w ih =>
    rw [ampOf]
    exact Finset.sum_nonneg fun n _ => mul_nonneg (hW c s n) (ih _)

/-- Path-wise domination. At `t = Q ^ N`, the norm of an amplitude of a word that ends in a
labelling with all labels below `N` is at most the amplitude for the weights
`Crossing.linWeight α (A ^ 2)`, for any bound `α` for the factors `1 - Q ^ (N - j)` and
`1 - Q ^ (j - N)` and any bound `A ≥ 1` for the powers `‖Q‖ ^ j` and `‖Q⁻¹‖ ^ j`, `j ≤ N`. -/
theorem norm_amp_le (Q : 𝕜ˣ) (N : ℕ) (A α : ℝ) (hA : 1 ≤ A)
    (hQ : ∀ j ≤ N, ‖(Q : 𝕜)‖ ^ j ≤ A) (hQ' : ∀ j ≤ N, ‖(Q : 𝕜)⁻¹‖ ^ j ≤ A)
    (hα : ∀ j ≤ N, ‖1 - (Q : 𝕜) ^ N * ((Q : 𝕜)⁻¹) ^ j‖ ≤ α)
    (hα' : ∀ j ≤ N, ‖1 - ((Q : 𝕜) ^ N)⁻¹ * (Q : 𝕜) ^ j‖ ≤ α)
    (w : List (Crossing ι)) (s s' : ι → ℕ) (hs' : ∀ x, s' x < N) :
    ‖amp (Q ^ N) Q w s s'‖ ≤ ampOf (Crossing.linWeight α (A ^ 2)) w s s' := by
  have hA0 : (0 : ℝ) ≤ A := zero_le_one.trans hA
  have hα0 : 0 ≤ α := (norm_nonneg _).trans (hα 0 (Nat.zero_le _))
  have hW : ∀ (c : Crossing ι) (s : ι → ℕ) (n : ℕ), 0 ≤ c.linWeight α (A ^ 2) s n :=
    fun c s n => Crossing.linWeight_nonneg hα0 (pow_nonneg hA0 2) c s n
  induction w generalizing s with
  | nil =>
    rw [amp_nil, ampOf]
    split_ifs <;> simp
  | cons c w ih =>
    rw [amp_cons, ampOf]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul]
    by_cases h0 : amp (Q ^ N) Q w (c.move s n) s' = 0
    · rw [h0, norm_zero, mul_zero]
      exact mul_nonneg (hW c s n) (ampOf_nonneg hW w _ _)
    · have hmove : ∀ x, c.move s n x < N := by
        intro x
        by_contra hx
        have := le_of_amp_ne_zero Q N w (c.move s n) s' h0 x (not_lt.mp hx)
        exact absurd (hs' _) (not_lt.mpr this)
      by_cases hw0 : c.weight (Q ^ N) Q s n = 0
      · rw [hw0, norm_zero, zero_mul]
        exact mul_nonneg (hW c s n) (ampOf_nonneg hW w _ _)
      · refine mul_le_mul ?_ (ih _) (norm_nonneg _) (hW c s n)
        cases hc : c.pos
        · have h1 : s c.right < N := by
            by_contra h
            refine hw0 (Crossing.weight_eq_zero_of_neg Q N c hc s n (not_lt.mp h) ?_)
            have := hmove c.left
            rwa [Crossing.move_left_of_neg c hc] at this
          have h2 : s c.left + n < N := by
            have := hmove c.right
            rwa [Crossing.move_right_of_neg c hc] at this
          exact Crossing.norm_weight_le_of_neg Q N A α hA hQ hQ' hα' c hc s n h1 h2
        · have h1 : s c.left < N := by
            by_contra h
            refine hw0 (Crossing.weight_eq_zero_of_pos Q N c hc s n (not_lt.mp h) ?_)
            have := hmove c.right
            rwa [Crossing.move_right_of_pos c hc] at this
          have h2 : s c.right + n < N := by
            have := hmove c.left
            rwa [Crossing.move_left_of_pos c hc] at this
          exact Crossing.norm_weight_le_of_pos Q N A α hA hQ hα c hc s n h1 h2

/-- The terms of the state sum at `t = Q ^ N` are dominated by the diagonal coefficients of
the cut matrix `cutLinMatrix α (A ^ 2) w o`. -/
theorem norm_pow_mul_amp_le (Q : 𝕜ˣ) (N : ℕ) (A α : ℝ) (hA : 1 ≤ A)
    (hQ : ∀ j ≤ N, ‖(Q : 𝕜)‖ ^ j ≤ A) (hQ' : ∀ j ≤ N, ‖(Q : 𝕜)⁻¹‖ ^ j ≤ A)
    (hα : ∀ j ≤ N, ‖1 - (Q : 𝕜) ^ N * ((Q : 𝕜)⁻¹) ^ j‖ ≤ α)
    (hα' : ∀ j ≤ N, ‖1 - ((Q : 𝕜) ^ N)⁻¹ * (Q : 𝕜) ^ j‖ ≤ α)
    (w : List (Crossing ι)) (o : ι) (s : ι → ℕ) (hs : ∀ x, s x < N) (hso : s o = 0) :
    ‖(Q : 𝕜) ^ (∑ i, s i) * amp (Q ^ N) Q w s s‖ ≤
      A ^ Fintype.card ι * Matrix.symCoeff (cutLinMatrix α (A ^ 2) w o) (expo s) := by
  have hA0 : (0 : ℝ) ≤ A := zero_le_one.trans hA
  rw [symCoeff_cutLinMatrix α (A ^ 2) w o s hso, norm_mul, norm_pow]
  refine mul_le_mul ?_ (norm_amp_le Q N A α hA hQ hQ' hα hα' w s s hs) (norm_nonneg _)
    (pow_nonneg hA0 _)
  rw [← Finset.prod_pow_eq_pow_sum, Fintype.card, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun i _ => pow_nonneg (norm_nonneg _) _)
    fun i _ => hQ (s i) (hs i).le

end Bound

/-! ### Contraction near `(α, β) = (0, 1)` -/

section Contraction

variable {ι : Type u} [DecidableEq ι] [Fintype ι]

/-- The entries of the matrix of a word for the substitutions `Crossing.linMatrix α β` depend
continuously on the parameters. -/
theorem continuous_wordMatrixOf_linMatrix_apply {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (w : List (Crossing ι)) (i j : ι) :
    Continuous fun x => wordMatrixOf (fun c => c.linMatrix (a x) (b x)) w i j := by
  induction w generalizing i j with
  | nil =>
    simp only [wordMatrixOf]
    exact continuous_const
  | cons c w ih =>
    simp only [wordMatrixOf, Matrix.mul_apply]
    refine continuous_finsetSum _ fun k _ => (ih i k).mul ?_
    unfold Crossing.linMatrix elemMatrix
    simp only [Matrix.of_apply]
    split_ifs <;>
      first
        | exact continuous_const
        | exact ha
        | exact hb

/-- The matrix of a word for the substitutions `Crossing.linMatrix α β` with non-negative real
parameters has non-negative entries. -/
theorem wordMatrixOf_linMatrix_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (w : List (Crossing ι)) (i j : ι) : 0 ≤ wordMatrixOf (fun c => c.linMatrix α β) w i j := by
  induction w generalizing i j with
  | nil =>
    rw [wordMatrixOf, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons c w ih =>
    rw [wordMatrixOf, Matrix.mul_apply]
    refine Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) ?_
    unfold Crossing.linMatrix elemMatrix
    simp only [Matrix.of_apply]
    split_ifs <;>
      first
        | exact hα
        | exact hβ
        | exact zero_le_one
        | exact le_rfl

/-- The cut matrix `cutLinMatrix α β w o` with non-negative real parameters has non-negative
entries. -/
theorem cutLinMatrix_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (w : List (Crossing ι))
    (o i j : ι) : 0 ≤ cutLinMatrix α β w o i j := by
  rw [cutLinMatrix, Matrix.diagonal_mul]
  refine mul_nonneg ?_ (wordMatrixOf_linMatrix_nonneg hα hβ w i j)
  split_ifs <;> norm_num

/-- For a permutation that is a single cycle through all positions there is a positive
vector whose entry at `π⁻¹ i` is at most half of its entry at `i`, for every position `i`
other than a given base position. -/
theorem exists_pos_forall_inv_le_half (π : Equiv.Perm ι) (hπ : π.IsCycleOn (Set.univ : Set ι))
    (o : ι) : ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, i ≠ o → v (π⁻¹ i) ≤ 1 / 2 * v i := by
  classical
  have hex : ∀ j, ∃ n : ℕ, (π ^ n) o = j := fun j =>
    (hπ.2 (Set.mem_univ o) (Set.mem_univ j)).exists_nat_pow_eq
  refine ⟨fun j => 2 ^ Nat.find (hex j), fun i => by positivity, fun i hi => ?_⟩
  have hk := Nat.find_spec (hex i)
  have hk0 : Nat.find (hex i) ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hk
    exact hi hk.symm
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hle : Nat.find (hex (π⁻¹ i)) ≤ n := by
    apply Nat.find_min'
    rw [hn, pow_succ', Equiv.Perm.mul_apply] at hk
    rw [← hk, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  change (2 : ℝ) ^ Nat.find (hex (π⁻¹ i)) ≤ 1 / 2 * 2 ^ Nat.find (hex i)
  rw [hn, pow_succ]
  calc (2 : ℝ) ^ Nat.find (hex (π⁻¹ i)) ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hle
    _ = 1 / 2 * (2 ^ n * 2) := by ring

/-- Contraction. For a word whose permutation is a single cycle through all positions, there
is `ε` with `0 < ε ≤ 1` such that the cut matrix `cutLinMatrix (2 * ε) ((exp ε) ^ 2) w o`
contracts a vector with positive entries by the factor `3 / 4`. -/
theorem exists_cutLinMatrix_contraction (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (o : ι) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      ∀ i, ∑ j, cutLinMatrix (2 * ε) (Real.exp ε ^ 2) w o i j * v j ≤ 3 / 4 * v i := by
  obtain ⟨v, hv, hv2⟩ := exists_pos_forall_inv_le_half (wordPerm w) hw o
  have hcont : ∀ i, Continuous fun x : ℝ =>
      ∑ j, cutLinMatrix (2 * x) (Real.exp x ^ 2) w o i j * v j := by
    intro i
    refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ continuous_const
    simp only [cutLinMatrix, Matrix.diagonal_mul]
    exact continuous_const.mul
      (continuous_wordMatrixOf_linMatrix_apply (by fun_prop) (by fun_prop) w i j)
  have h0 : ∀ i, ∑ j, cutLinMatrix (2 * (0 : ℝ)) (Real.exp 0 ^ 2) w o i j * v j
      < 3 / 4 * v i := by
    intro i
    have hrow : ∑ j, cutLinMatrix (2 * (0 : ℝ)) (Real.exp 0 ^ 2) w o i j * v j
        = (if i = o then 0 else 1) * v ((wordPerm w)⁻¹ i) := by
      have h1 : ∑ j, wordMatrixOf (fun c => c.linMatrix (0 : ℝ) 1) w i j * v j
          = v ((wordPerm w)⁻¹ i) := by
        have h2 := Matrix.toMvPolynomial_eval_eq_apply
          (wordMatrixOf (fun c => c.linMatrix (0 : ℝ) 1) w) i v
        rw [toMvPolynomial_wordMatrixOf_linMatrix_zero_one, eval_X] at h2
        rw [h2]
        rfl
      rw [← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cutLinMatrix, Matrix.diagonal_mul, mul_zero, Real.exp_zero, one_pow, mul_assoc]
    rw [hrow]
    by_cases hi : i = o
    · rw [if_pos hi, zero_mul]
      exact mul_pos (by norm_num) (hv i)
    · rw [if_neg hi, one_mul]
      have := hv i
      exact (hv2 i hi).trans_lt (by linarith)
  have hev : ∀ᶠ x in nhds (0 : ℝ), ∀ i,
      ∑ j, cutLinMatrix (2 * x) (Real.exp x ^ 2) w o i j * v j < 3 / 4 * v i := by
    rw [Filter.eventually_all]
    intro i
    exact (hcont i).continuousAt.eventually_lt continuousAt_const (h0 i)
  have hev' : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i,
      ∑ j, cutLinMatrix (2 * x) (Real.exp x ^ 2) w o i j * v j < 3 / 4 * v i :=
    hev.filter_mono nhdsWithin_le_nhds
  have hIoc : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ∈ Set.Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨ε, hε1, hε2⟩ := (hev'.and hIoc).exists
  exact ⟨ε, hε2.1, hε2.2, v, hv, fun i => (hε1 i).le⟩

end Contraction

end MelvinMorton
