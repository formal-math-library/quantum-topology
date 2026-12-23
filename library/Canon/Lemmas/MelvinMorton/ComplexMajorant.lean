/-
The majorant of the Verma-type state sum for complex values of the parameter `x`.

Lemma-level file: no notion of the library is defined here.
-/
import Canon.Lemmas.MelvinMorton.KnotAnalytic
import Canon.Lemmas.MelvinMorton.LabelSum
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The majorant of the state sum at complex `Q`

At `t = exp θ`, `Q = exp (θ * x)` the term of a labelling of total label `S` is an entire
function of the complex number `x`.  On the disc `‖x‖ * (S + 1) ≤ 1` its norm is bounded by the
same kind of majorant as at the points `x = 1 / N`: the diagonal coefficient of a cut matrix with
non-negative entries.  Unlike the bound at `x = 1 / N` this one needs no vanishing of weights,
because a crossing preserves the sum of the labels, so that all labels stay at most `S`.

## Main results

* `MelvinMorton.differentiable_stateTerm`: the term of a labelling is entire in `x`.
* `MelvinMorton.norm_amp_expU_le`: the majorant of an amplitude on the disc.
* `MelvinMorton.norm_stateTerm_le_of_mem_disc`: the majorant of a term on the disc.
-/

namespace MelvinMorton

universe u

variable {ι : Type u}

/-! ### Entire dependence on `x` -/

section Differentiable

/-- Gaussian binomial coefficients of a differentiable function are differentiable. -/
theorem differentiable_gaussBinom {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n k : ℕ) :
    Differentiable ℂ fun x => gaussBinom (f x) n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp only [gaussBinom] <;> exact differentiable_const _
  | succ n ih =>
    cases k with
    | zero =>
      simp only [gaussBinom]
      exact differentiable_const _
    | succ k =>
      simp only [gaussBinom]
      exact (ih k).add ((hf.pow _).mul (ih (k + 1)))

/-- At `t = exp θ`, `Q = exp (θ * x)` the weight of a crossing is entire in `x`. -/
theorem Crossing.differentiable_weight (θ : ℂ) (c : Crossing ι) (s : ι → ℕ) (n : ℕ) :
    Differentiable ℂ fun x => c.weight (expU θ) (expU (θ * x)) s n := by
  have hq : Differentiable ℂ fun x => ((expU (θ * x) : ℂˣ) : ℂ) := by
    simp only [val_expU]
    fun_prop
  have hq' : Differentiable ℂ fun x => (((expU (θ * x))⁻¹ : ℂˣ) : ℂ) := by
    simp only [Units.val_inv_eq_inv_val, val_expU, ← Complex.exp_neg]
    fun_prop
  unfold Crossing.weight
  split_ifs
  · exact ((((differentiable_const _).pow _).mul (hq'.pow _)).mul
      (differentiable_gaussBinom hq _ _)).mul
      (Differentiable.fun_finsetProd fun a _ =>
        (differentiable_const _).sub ((differentiable_const _).mul (hq'.pow _)))
  · exact ((((differentiable_const _).pow _).mul (hq.pow _)).mul
      (differentiable_gaussBinom hq _ _)).mul
      (Differentiable.fun_finsetProd fun a _ =>
        (differentiable_const _).sub ((differentiable_const _).mul (hq.pow _)))

variable [DecidableEq ι] [Fintype ι]

/-- At `t = exp θ`, `Q = exp (θ * x)` the amplitudes of a word are entire in `x`. -/
theorem differentiable_amp (θ : ℂ) (w : List (Crossing ι)) (s s' : ι → ℕ) :
    Differentiable ℂ fun x => amp (expU θ) (expU (θ * x)) w s s' := by
  induction w generalizing s with
  | nil =>
    simp only [amp_nil]
    exact differentiable_const _
  | cons c w ih =>
    simp only [amp_cons]
    exact Differentiable.fun_sum fun n _ => (c.differentiable_weight θ s n).mul (ih _)

/-- The term of a labelling in the normalised state sum is entire in `x`. -/
theorem differentiable_stateTerm (k : ℤ) (w : List (Crossing ι)) (s : ι → ℕ) (θ : ℂ) :
    Differentiable ℂ fun x => stateTerm k w s x θ := by
  unfold stateTerm
  simp only [val_expU_mul_inv_zpow]
  refine Differentiable.mul (by fun_prop) (Differentiable.mul ?_ (differentiable_amp θ w s s))
  simp only [val_expU]
  fun_prop

end Differentiable

/-! ### The bound on the disc -/

section Bound

/-- A natural multiple of `θ * x` is at most `‖θ‖` in norm when the multiple is at most `D` and
`‖x‖ * D ≤ 1`. -/
theorem norm_natCast_mul_mul_le {θ x : ℂ} {D j : ℕ} (hx : ‖x‖ * D ≤ 1) (hj : j ≤ D) :
    ‖(j : ℂ) * (θ * x)‖ ≤ ‖θ‖ := by
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have hj' : (j : ℝ) ≤ D := by exact_mod_cast hj
  calc (j : ℝ) * (‖θ‖ * ‖x‖) = ‖θ‖ * (‖x‖ * j) := by ring
    _ ≤ ‖θ‖ * 1 := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hj' (norm_nonneg x)).trans hx) (norm_nonneg θ)
    _ = ‖θ‖ := mul_one _

variable {θ x : ℂ} {η : ℝ}

/-- The bounds on `Q = exp (θ * x)` for exponents at most `D`, when `‖x‖ * D ≤ 1`. -/
theorem expU_disc_bounds (hθ : ‖θ‖ ≤ η / 2) (hη : η ≤ 1) {D : ℕ} (hx : ‖x‖ * D ≤ 1) :
    (∀ j ≤ D, ‖((expU (θ * x) : ℂˣ) : ℂ)‖ ^ j ≤ Real.exp (η / 2)) ∧
    (∀ j ≤ D, ‖((expU (θ * x) : ℂˣ) : ℂ)⁻¹‖ ^ j ≤ Real.exp (η / 2)) ∧
    (∀ j ≤ D, ‖1 - ((expU θ : ℂˣ) : ℂ) * (((expU (θ * x))⁻¹ : ℂˣ) : ℂ) ^ j‖ ≤ 2 * η) ∧
    (∀ j ≤ D, ‖1 - (((expU θ)⁻¹ : ℂˣ) : ℂ) * ((expU (θ * x) : ℂˣ) : ℂ) ^ j‖ ≤ 2 * η) := by
  have hjz : ∀ j ≤ D, ‖(j : ℂ) * (θ * x)‖ ≤ η / 2 := fun j hj =>
    (norm_natCast_mul_mul_le hx hj).trans hθ
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [val_expU, ← norm_pow, ← Complex.exp_nat_mul]
    exact norm_exp_le_of_norm_le (hjz j hj)
  · rw [val_expU, ← Complex.exp_neg, ← norm_pow, ← Complex.exp_nat_mul]
    refine norm_exp_le_of_norm_le ?_
    rw [mul_neg, norm_neg]
    exact hjz j hj
  · rw [Units.val_inv_eq_inv_val, val_expU, val_expU, ← Complex.exp_neg, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    refine norm_one_sub_exp_le ((norm_add_le _ _).trans ?_) hη
    rw [mul_neg, norm_neg]
    linarith [hjz j hj]
  · rw [Units.val_inv_eq_inv_val, val_expU, val_expU, ← Complex.exp_neg, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    refine norm_one_sub_exp_le ((norm_add_le _ _).trans ?_) hη
    rw [norm_neg]
    linarith [hjz j hj]

/-- The norms of `exp θ` and of its inverse are at most `exp (η / 2)`. -/
theorem norm_expU_le (hθ : ‖θ‖ ≤ η / 2) :
    ‖((expU θ : ℂˣ) : ℂ)‖ ≤ Real.exp (η / 2) ∧
      ‖(((expU θ)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (η / 2) := by
  refine ⟨norm_exp_le_of_norm_le hθ, ?_⟩
  rw [Units.val_inv_eq_inv_val, val_expU, ← Complex.exp_neg]
  exact norm_exp_le_of_norm_le (by rwa [norm_neg])

/-- A bound for a Gaussian binomial coefficient at `Q = exp (θ * x)`. -/
theorem norm_gaussBinom_expU_le (hθ : ‖θ‖ ≤ η / 2) {D : ℕ} (hx : ‖x‖ * D ≤ 1) (l : ℕ) {n : ℕ}
    (hn : n ≤ D) :
    ‖gaussBinom ((expU (θ * x) : ℂˣ) : ℂ) (l + n) n‖ ≤
      ((l + n).choose n : ℝ) * Real.exp (η / 2) ^ l := by
  have hμ : ‖((expU (θ * x) : ℂˣ) : ℂ)‖ ≤ Real.exp ‖θ * x‖ := norm_exp_le_of_norm_le le_rfl
  refine (norm_gaussBinom_le _ _ (Real.one_le_exp (norm_nonneg _)) hμ (l + n) n).trans ?_
  rw [Nat.add_sub_cancel, pow_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ l) (Nat.cast_nonneg _)
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have h := norm_natCast_mul_mul_le (θ := θ) hx hn
  rw [norm_mul, Complex.norm_natCast] at h
  exact h.trans hθ

/-- The weight of a crossing at `t = exp θ`, `Q = exp (θ * x)` on the disc `‖x‖ * D ≤ 1`, for
labels below `D`: at most the weight of the linear substitution with parameters `2 * η` and
`exp η ^ 2`. -/
theorem Crossing.norm_weight_expU_le (hθ : ‖θ‖ ≤ η / 2) (hη : η ≤ 1) {D : ℕ}
    (hx : ‖x‖ * D ≤ 1) (c : Crossing ι) (s : ι → ℕ) {n : ℕ} (hn : n ≤ c.bound s)
    (hD : s c.left + s c.right < D) :
    ‖c.weight (expU θ) (expU (θ * x)) s n‖ ≤ c.linWeight (2 * η) (Real.exp η ^ 2) s n := by
  have hη0 : 0 ≤ η := by linarith [norm_nonneg θ]
  obtain ⟨hQ, hQ', hα, hα'⟩ := expU_disc_bounds hθ hη hx
  obtain ⟨ht, ht'⟩ := norm_expU_le hθ
  have hexp : ∀ l : ℕ, Real.exp (η / 2) ^ l * Real.exp (η / 2) ^ l * Real.exp (η / 2) ^ l ≤
      (Real.exp η ^ 2) ^ l := by
    intro l
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ l
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    linarith
  unfold Crossing.bound at hn
  cases hc : c.pos
  · simp only [hc, Bool.false_eq_true, if_false] at hn
    have hl : s c.right - n + 1 ≤ D := by omega
    simp only [Crossing.weight, Crossing.linWeight, Crossing.tgt, hc, Bool.false_eq_true, if_false]
    rw [norm_mul, norm_mul, norm_mul, norm_prod, norm_pow, norm_pow, mul_comm (s c.left) _,
      pow_mul]
    calc ‖(((expU θ)⁻¹ : ℂˣ) : ℂ)‖ ^ s c.left *
          (‖((expU (θ * x) : ℂˣ) : ℂ)‖ ^ (s c.right - n + 1)) ^ s c.left *
          ‖gaussBinom ((expU (θ * x) : ℂˣ) : ℂ) (s c.left + n) n‖ *
          ∏ a ∈ Finset.range n,
            ‖1 - (((expU θ)⁻¹ : ℂˣ) : ℂ) * ((expU (θ * x) : ℂˣ) : ℂ) ^ (s c.right - a)‖
        ≤ Real.exp (η / 2) ^ s c.left * Real.exp (η / 2) ^ s c.left *
          (((s c.left + n).choose n : ℝ) * Real.exp (η / 2) ^ s c.left) * (2 * η) ^ n := by
          refine mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht' _)
            (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) (hQ _ hl) _) (by positivity)
            (by positivity)) (norm_gaussBinom_expU_le hθ hx _ (by omega)) (norm_nonneg _)
            (by positivity)) ?_ (Finset.prod_nonneg fun a _ => norm_nonneg _) (by positivity)
          refine (Finset.prod_le_prod (fun a _ => norm_nonneg _)
            fun a _ => hα' _ (by omega)).trans_eq ?_
          rw [Finset.prod_const, Finset.card_range]
      _ = (Real.exp (η / 2) ^ s c.left * Real.exp (η / 2) ^ s c.left *
            Real.exp (η / 2) ^ s c.left) * ((s c.left + n).choose n : ℝ) * (2 * η) ^ n := by ring
      _ ≤ _ := by
          gcongr
          exact hexp _
  · simp only [hc, if_true] at hn
    simp only [Crossing.weight, Crossing.linWeight, Crossing.tgt, hc, if_true]
    rw [norm_mul, norm_mul, norm_mul, norm_prod, norm_pow, norm_pow, mul_comm (s c.right) _,
      pow_mul]
    calc ‖((expU θ : ℂˣ) : ℂ)‖ ^ s c.right *
          (‖(((expU (θ * x))⁻¹ : ℂˣ) : ℂ)‖ ^ (s c.left + 1)) ^ s c.right *
          ‖gaussBinom ((expU (θ * x) : ℂˣ) : ℂ) (s c.right + n) n‖ *
          ∏ a ∈ Finset.range n,
            ‖1 - ((expU θ : ℂˣ) : ℂ) * (((expU (θ * x))⁻¹ : ℂˣ) : ℂ) ^ (s c.left - a)‖
        ≤ Real.exp (η / 2) ^ s c.right * Real.exp (η / 2) ^ s c.right *
          (((s c.right + n).choose n : ℝ) * Real.exp (η / 2) ^ s c.right) * (2 * η) ^ n := by
          refine mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht _)
            (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ((Units.val_inv_eq_inv_val (expU (θ * x))).symm ▸ hQ' _ (by omega)) _) (by positivity)
            (by positivity)) (norm_gaussBinom_expU_le hθ hx _ (by omega)) (norm_nonneg _)
            (by positivity)) ?_ (Finset.prod_nonneg fun a _ => norm_nonneg _) (by positivity)
          refine (Finset.prod_le_prod (fun a _ => norm_nonneg _)
            fun a _ => hα _ (by omega)).trans_eq ?_
          rw [Finset.prod_const, Finset.card_range]
      _ = (Real.exp (η / 2) ^ s c.right * Real.exp (η / 2) ^ s c.right *
            Real.exp (η / 2) ^ s c.right) * ((s c.right + n).choose n : ℝ) * (2 * η) ^ n := by ring
      _ ≤ _ := by
          gcongr
          exact hexp _

variable [DecidableEq ι] [Fintype ι]

/-- On the disc `‖x‖ * D ≤ 1` the amplitude of a word, from a labelling of total label below
`D`, is dominated by the amplitude for the weights of the linear substitutions. -/
theorem norm_amp_expU_le (hθ : ‖θ‖ ≤ η / 2) (hη : η ≤ 1) {D : ℕ} (hx : ‖x‖ * D ≤ 1)
    (w : List (Crossing ι)) (s s' : ι → ℕ) (hD : ∑ i, s i < D) :
    ‖amp (expU θ) (expU (θ * x)) w s s'‖ ≤
      ampOf (Crossing.linWeight (2 * η) (Real.exp η ^ 2)) w s s' := by
  have hη0 : 0 ≤ η := by linarith [norm_nonneg θ]
  have hW : ∀ (c : Crossing ι) (s : ι → ℕ) (n : ℕ),
      0 ≤ c.linWeight (2 * η) (Real.exp η ^ 2) s n :=
    fun c s n => Crossing.linWeight_nonneg (by linarith) (by positivity) c s n
  induction w generalizing s with
  | nil =>
    rw [amp_nil, ampOf]
    split_ifs <;> simp
  | cons c w ih =>
    rw [amp_cons, ampOf]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn' : n ≤ c.bound s := Finset.mem_range_succ_iff.mp hn
    rw [norm_mul]
    exact mul_le_mul
      (c.norm_weight_expU_le hθ hη hx s hn' ((c.add_le_sum s).trans_lt hD))
      (ih _ (by rwa [c.sum_move s hn'])) (norm_nonneg _) (hW c s n)

/-- On the disc `‖x‖ * (S + 1) ≤ 1`, `S` the sum of the labels, the term of a labelling with
label `0` at the base position is bounded by a constant times the diagonal coefficient of the cut
matrix. -/
theorem norm_stateTerm_le_of_mem_disc (k : ℤ) (w : List (Crossing ι)) (o : ι) (hθ : ‖θ‖ ≤ η / 2)
    (hη : η ≤ 1) (s : ι → ℕ) (hso : s o = 0)
    (hx : ‖x‖ * ((∑ i, s i) + 1 : ℕ) ≤ 1) :
    ‖stateTerm k w s x θ‖ ≤ Real.exp (|(k : ℝ)| * η) * (Real.exp η *
      Matrix.symCoeff (cutLinMatrix (2 * η) (Real.exp η ^ 2) w o) (expo s)) := by
  have hη0 : 0 ≤ η := by linarith [norm_nonneg θ]
  obtain ⟨hQ, -, -, -⟩ := expU_disc_bounds hθ hη hx
  rw [symCoeff_cutLinMatrix _ _ w o s hso]
  unfold stateTerm
  rw [norm_mul, norm_mul, norm_pow]
  refine mul_le_mul ?_ (mul_le_mul ?_
    (norm_amp_expU_le hθ hη hx w s s (Nat.lt_succ_self _)) (norm_nonneg _) (Real.exp_nonneg _))
    (by positivity) (Real.exp_nonneg _)
  · rw [val_expU_mul_inv_zpow]
    refine norm_exp_le_of_norm_le ?_
    rw [norm_mul, Complex.norm_intCast]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
    have h := norm_natCast_mul_mul_le (θ := θ) (j := 1) hx (Nat.le_add_left 1 _)
    rw [Nat.cast_one, one_mul] at h
    linarith
  · exact (hQ _ (Nat.le_succ _)).trans (Real.exp_le_exp.mpr (by linarith))

end Bound

end MelvinMorton
