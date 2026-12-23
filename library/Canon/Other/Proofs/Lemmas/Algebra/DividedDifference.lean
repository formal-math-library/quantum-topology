import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.LinearCombination

/-!
# Divided differences of polynomials

For two variables `a` and `b` the divided difference `∂` sends `f` to `(f - σ f) / (X a - X b)`,
where `σ` interchanges the variables. It is read off from the algebra map `f ↦ σ f + ∂ f η` into
the quadratic algebra with `η² = (X a - X b) η`.
-/

noncomputable section

namespace Canon.DividedDifference

open MvPolynomial

variable {k : Type*} [CommRing k] {ι : Type*} [DecidableEq ι] (a b : ι)

/-- The algebra map `f ↦ σ f + ∂ f η`. -/
def pairHom : MvPolynomial ι k →ₐ[k]
    QuadraticAlgebra (MvPolynomial ι k) 0 (X a - X b) :=
  aeval fun i => ⟨X (Equiv.swap a b i), if i = a then 1 else if i = b then -1 else 0⟩

/-- The interchange of two variables. -/
def swapVars : MvPolynomial ι k →ₐ[k] MvPolynomial ι k := rename (Equiv.swap a b)

/-- The divided difference `(f - σ f) / (X a - X b)`. -/
def del : MvPolynomial ι k →ₗ[k] MvPolynomial ι k where
  toFun f := (pairHom a b f).im
  map_add' f g := by simp
  map_smul' c f := by simp

@[simp] lemma swapVars_X (i : ι) : swapVars (k := k) a b (X i) = X (Equiv.swap a b i) :=
  rename_X _ _

lemma pairHom_re (f : MvPolynomial ι k) : (pairHom a b f).re = swapVars a b f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [pairHom, swapVars]; rfl
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]; simp [pairHom]

lemma pairHom_im_C (r : k) : (pairHom a b (C r)).im = 0 := by
  rw [pairHom, aeval_C]
  rfl

lemma del_apply (f : MvPolynomial ι k) : del a b f = (pairHom a b f).im := rfl

lemma del_mul_X (f : MvPolynomial ι k) (i : ι) :
    del a b (f * X i) = swapVars a b f * (if i = a then 1 else if i = b then -1 else 0) +
      del a b f * X (Equiv.swap a b i) + (X a - X b) * del a b f *
        (if i = a then 1 else if i = b then -1 else 0) := by
  simp [del_apply, pairHom_re]
  simp [pairHom]

/-- The defining property `f = σ f + (X a - X b) * ∂ f`. -/
lemma eq_swapVars_add (g : MvPolynomial ι k) :
    g = swapVars a b g + (X a - X b) * del a b g := by
  induction g using MvPolynomial.induction_on with
  | C r =>
    rw [del_apply, pairHom_im_C]
    simp [swapVars]
  | add f g hf hg =>
    conv_lhs => rw [hf, hg]
    simp only [map_add]
    ring
  | mul_X f i hf =>
    rw [del_mul_X, map_mul, swapVars_X]
    conv_lhs => rw [hf]
    by_cases h : i = a
    · subst h; simp; ring
    by_cases h' : i = b
    · subst h'; simp [h]; ring
    simp [h, h', Equiv.swap_apply_of_ne_of_ne h h']
    ring

/-- The Leibniz rule. -/
lemma del_mul (f g : MvPolynomial ι k) :
    del a b (f * g) = swapVars a b f * del a b g + del a b f * g := by
  have h : del a b (f * g) = swapVars a b f * del a b g + del a b f * swapVars a b g +
      (X a - X b) * del a b f * del a b g := by
    simp [del_apply, pairHom_re]
  rw [h]
  linear_combination (-del a b f) * eq_swapVars_add a b g

lemma del_X (i : ι) :
    del (k := k) a b (X i) = if i = a then 1 else if i = b then -1 else 0 := by
  simp [del, pairHom]

lemma del_C (r : k) : del a b (C r) = 0 := by
  exact pairHom_im_C a b r

@[simp] lemma del_one : del (k := k) a b 1 = 0 := by
  rw [← map_one (C : k →+* MvPolynomial ι k)]
  exact pairHom_im_C a b 1

variable {a b}

/-- `∂ (X a * f) = X b * ∂ f + f`. -/
lemma del_X_left_mul (f : MvPolynomial ι k) :
    del a b (X a * f) = X b * del a b f + f := by
  simp [del_mul, del_X]

lemma del_X_right_mul (h : a ≠ b) (f : MvPolynomial ι k) :
    del a b (X b * f) = X a * del a b f - f := by
  simp [del_mul, del_X, h.symm]
  ring

lemma del_X_mul_of_ne {i : ι} (ha : i ≠ a) (hb : i ≠ b) (f : MvPolynomial ι k) :
    del a b (X i * f) = X i * del a b f := by
  simp [del_mul, del_X, ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]

lemma swapVars_swapVars (f : MvPolynomial ι k) : swapVars a b (swapVars a b f) = f := by
  simp [swapVars, rename_rename, show Equiv.swap a b ∘ Equiv.swap a b = id from
    funext (Equiv.swap_apply_self a b)]

lemma swapVars_del (h : a ≠ b) (f : MvPolynomial ι k) :
    swapVars a b (del a b f) = del a b f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [del_C]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    have key := eq_swapVars_add a b f
    rcases eq_or_ne i a with rfl | ha
    · simp [mul_comm f, del_X_left_mul, hf]
      linear_combination -key
    rcases eq_or_ne i b with rfl | hb
    · simp [mul_comm f, del_X_right_mul h, hf]
      linear_combination key
    · simp [mul_comm f, del_X_mul_of_ne ha hb, hf, Equiv.swap_apply_of_ne_of_ne ha hb]

/-- A divided difference squares to zero. -/
lemma del_del (h : a ≠ b) (f : MvPolynomial ι k) : del a b (del a b f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [del_C]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    rw [mul_comm]
    rcases eq_or_ne i a with rfl | ha
    · simp [del_X_left_mul, map_add, del_X_right_mul h, hf]
    rcases eq_or_ne i b with rfl | hb
    · simp [del_X_right_mul h, map_sub, del_X_left_mul, hf]
    · simp [del_X_mul_of_ne ha hb, hf]

/-- Renaming the variables moves a divided difference. -/
lemma rename_del (e : ι ≃ ι) (f : MvPolynomial ι k) :
    rename e (del a b f) = del (e a) (e b) (rename e f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [del_C]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    rw [del_mul, map_add, map_mul, map_mul, map_mul, rename_X, del_mul, hf]
    congr 1
    congr 1
    · rw [swapVars, swapVars, rename_rename, rename_rename, Function.comp_def, Function.comp_def]
      refine congrArg (fun g => rename g f) (funext fun j => ?_)
      simp only [Equiv.swap_apply_def, e.injective.eq_iff, apply_ite e]
    · simp only [del_X, apply_ite (rename e), map_one, map_neg, map_zero, e.injective.eq_iff]

lemma del_swap (h : a ≠ b) (f : MvPolynomial ι k) : del b a f = -del a b f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [del_C]
  | add f g hf hg => simp [hf, hg]; ring
  | mul_X f i hf =>
    rw [mul_comm]
    rcases eq_or_ne i a with rfl | ha
    · simp [del_X_left_mul, del_X_right_mul h.symm, hf]; ring
    rcases eq_or_ne i b with rfl | hb
    · simp [del_X_left_mul, del_X_right_mul h, hf]; ring
    · simp [del_X_mul_of_ne ha hb, del_X_mul_of_ne hb ha, hf]

lemma del_swapVars (h : a ≠ b) (f : MvPolynomial ι k) :
    del a b (swapVars a b f) = -del a b f := by
  have e := rename_del (a := a) (b := b) (Equiv.swap a b) f
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right, del_swap h] at e
  have e' := swapVars_del h f
  rw [swapVars] at e' ⊢
  rw [e] at e'
  linear_combination -e'

/-- A product of a polynomial with its interchange passes through a divided difference. -/
lemma del_mul_swapVars_mul (h : a ≠ b) (g f : MvPolynomial ι k) :
    del a b (g * swapVars a b g * f) = g * swapVars a b g * del a b f := by
  rw [del_mul, del_mul, del_swapVars h, map_mul, swapVars_swapVars]
  ring

/-- Divided differences satisfy the braid relation. -/
lemma del_braid {c : ι} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (f : MvPolynomial ι k) :
    del a b (del b c (del a b f)) = del b c (del a b (del b c f)) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [del_C]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    rw [mul_comm]
    rcases eq_or_ne i a with rfl | ha
    · simp [del_X_left_mul, map_add, del_X_mul_of_ne hab hac,
        del_X_mul_of_ne hac.symm hbc.symm, hf, del_del hab]
      simp [del_del hbc]
    rcases eq_or_ne i b with rfl | hb
    · simp [del_X_left_mul, del_X_right_mul hab, map_add, map_sub, del_X_mul_of_ne hab hac,
        del_X_mul_of_ne hac.symm hbc.symm, del_X_right_mul hbc, hf]
      ring
    rcases eq_or_ne i c with rfl | hc
    · simp [del_X_right_mul hbc, del_X_right_mul hab, map_sub, del_X_mul_of_ne hab hac,
        del_X_mul_of_ne hac.symm hbc.symm, hf, del_del hbc]
      simp [del_del hab]
    · simp [del_X_mul_of_ne ha hb, del_X_mul_of_ne hb hc, hf]

/-- Divided differences in disjoint pairs of variables commute. -/
lemma del_comm {c d : ι} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (h : a ≠ b)
    (h' : c ≠ d) (f : MvPolynomial ι k) :
    del a b (del c d f) = del c d (del a b f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [del_C]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    rw [mul_comm]
    rcases eq_or_ne i a with rfl | ha
    · simp [del_X_left_mul, del_X_mul_of_ne hac had, del_X_mul_of_ne hbc hbd, hf]
    rcases eq_or_ne i b with rfl | hb
    · simp [del_X_right_mul h, del_X_mul_of_ne hbc hbd, del_X_mul_of_ne hac had, hf]
    rcases eq_or_ne i c with rfl | hc
    · simp [del_X_left_mul, del_X_mul_of_ne had.symm hbd.symm, del_X_mul_of_ne ha hb, hf]
    rcases eq_or_ne i d with rfl | hd
    · simp [del_X_right_mul h', del_X_mul_of_ne ha hb, del_X_mul_of_ne hac.symm hbc.symm, hf]
    · simp [del_X_mul_of_ne ha hb, del_X_mul_of_ne hc hd, hf]

lemma del_X_pow (n : ℕ) :
    del (k := k) a b (X a ^ n) = ∑ m ∈ Finset.range n, X a ^ m * X b ^ (n - 1 - m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', del_X_left_mul, ih, Finset.sum_range_succ, Finset.mul_sum, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [mul_left_comm, ← pow_succ', show n - 1 - m + 1 = n - m by omega]

end Canon.DividedDifference
