import Canon.Lemmas.Published5.FlatStrings
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Matrices between paths

Rules for the matrices `Published5.amplify`, which act on the first part of a path with one more
edge, and `Published5.whisker`, which act on the last edge.

## Main results

* `Links5.mul_whisker_apply`, `Links5.matrix_trace_whisker`
* `Links5.amplify_single`, `Links5.trace_amplify_single`: matrix units with one more edge.
-/

open scoped Matrix

namespace Links5

open Published5

section Whisker

variable {V W : Type} {P : V → Type} [DecidableEq V] [∀ v, DecidableEq (P v)] {E F : V → W → Type}

theorem whisker_add (c d : ∀ v w, Matrix (E v w) (F v w) ℂ) (w : W) :
    whisker P (c + d) w = whisker P c w + whisker P d w := by
  simp only [whisker, Pi.add_apply, Matrix.kronecker_add]
  exact Matrix.blockDiagonal'_add _ _

theorem whisker_smul (r : ℂ) (c : ∀ v w, Matrix (E v w) (F v w) ℂ) (w : W) :
    whisker P (r • c) w = r • whisker P c w := by
  simp only [whisker, Pi.smul_apply, Matrix.kronecker_smul]
  exact Matrix.blockDiagonal'_smul r fun v => Matrix.kronecker (1 : Matrix (P v) (P v) ℂ) (c v w)

theorem whisker_eq_zero {c : ∀ v w, Matrix (E v w) (F v w) ℂ} {w : W} (h : ∀ v, P v → c v w = 0) :
    whisker P c w = 0 := by
  ext ⟨v, p, e⟩ ⟨v', q, f⟩
  by_cases hv : v = v'
  · subst hv
    rw [whisker_apply, h v p, Matrix.zero_apply, ite_self, Matrix.zero_apply]
  · exact whisker_apply_of_ne c w hv _ _

variable [Fintype V] [∀ v, Fintype (P v)]

theorem mul_whisker_apply [∀ v w, Fintype (E v w)] {Y : Type*}
    (c : ∀ v w, Matrix (E v w) (F v w) ℂ) (w : W) (y : Matrix Y (Prolong P E w) ℂ) (j : Y) (v : V)
    (p : P v) (f : F v w) : (y * whisker P c w) j ⟨v, p, f⟩ = ∑ e, y j ⟨v, p, e⟩ * c v w e f := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single v, Fintype.sum_prod_type,
    Finset.sum_eq_single p]
  · exact Finset.sum_congr rfl fun e _ => by rw [whisker_apply, if_pos rfl]
  · exact fun q _ h => Finset.sum_eq_zero fun e _ => by rw [whisker_apply, if_neg h, mul_zero]
  · exact fun h => absurd (Finset.mem_univ p) h
  · exact fun v' _ h => Finset.sum_eq_zero fun q _ => by rw [whisker_apply_of_ne c w h, mul_zero]
  · exact fun h => absurd (Finset.mem_univ v) h

theorem matrix_trace_whisker [∀ v w, Fintype (E v w)] (c : ∀ v w, Matrix (E v w) (E v w) ℂ)
    (w : W) : (whisker P c w).trace = ∑ v, Fintype.card (P v) * (c v w).trace := by
  rw [whisker, Matrix.trace_blockDiagonal']
  simp only [Matrix.trace_kronecker, Matrix.trace_one]

end Whisker

section MatrixUnit

variable {V W : Type} [DecidableEq V] {P Q N : V → Type} [∀ v, DecidableEq (P v)]
  [∀ v, DecidableEq (Q v)] [∀ v, DecidableEq (N v)] {E : V → W → Type} [∀ v w, DecidableEq (E v w)]
  [∀ v w, Fintype (E v w)]

/-- A matrix unit with one more edge is a sum of matrix units. -/
theorem amplify_single (v : V) (q : Q v) (p : P v) (w : W) :
    amplify E (Pi.single v (Matrix.single q p 1)) w =
      ∑ e, Matrix.single (⟨v, q, e⟩ : Prolong Q E w) (⟨v, p, e⟩ : Prolong P E w) 1 := by
  ext ⟨v₁, p₁, e₁⟩ ⟨v₂, p₂, e₂⟩
  rw [Matrix.sum_apply]
  by_cases h₁ : v = v₁
  · subst h₁
    by_cases h₂ : v = v₂
    · subst h₂
      rw [amplify_apply, Pi.single_eq_same]
      simp only [Matrix.single_apply, Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq]
      by_cases he : e₁ = e₂
      · subst he
        rw [if_pos rfl, Finset.sum_eq_single e₁]
        · simp
        · exact fun e _ h => if_neg fun h2 => h h2.1.2
        · exact fun h => absurd (Finset.mem_univ _) h
      · rw [if_neg he, Finset.sum_eq_zero]
        exact fun e _ => if_neg fun h2 => he (h2.1.2.symm.trans h2.2.2)
    · rw [amplify_apply_of_ne _ _ h₂, Finset.sum_eq_zero]
      exact fun e _ => Matrix.single_apply_of_ne _ _ _ _ _ fun h => h₂ (congrArg Sigma.fst h.2)
  · rw [Finset.sum_eq_zero fun e _ => Matrix.single_apply_of_ne _ _ _ _ _ fun h =>
      h₁ (congrArg Sigma.fst h.1)]
    by_cases h₂ : v₁ = v₂
    · subst h₂
      rw [amplify_apply, Pi.single_eq_of_ne (Ne.symm h₁), Matrix.zero_apply, ite_self]
    · exact amplify_apply_of_ne _ _ h₂ _ _

theorem trace_amplify_single [Fintype V] [∀ v, Fintype (P v)] [∀ v, Fintype (Q v)]
    [∀ v, Fintype (N v)] (v : V) (p : P v) (q : Q v) (η : N v) (w : W)
    (A : Matrix (Prolong P E w) (Prolong Q E w) ℂ) :
    ((amplify E (Pi.single v (Matrix.single p η 1)) w)ᴴ *
        (A * amplify E (Pi.single v (Matrix.single q η 1)) w)).trace =
      ∑ e, A ⟨v, p, e⟩ ⟨v, q, e⟩ := by
  rw [amplify_single, amplify_single, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single e]
  · rw [Matrix.conjTranspose_single, star_one, ← Matrix.mul_assoc, Matrix.single_mul_mul_single,
      Matrix.trace_single_eq_same, one_mul, mul_one]
  · intro e' _ h
    rw [Matrix.conjTranspose_single, ← Matrix.mul_assoc, Matrix.single_mul_mul_single,
      Matrix.trace_single_eq_of_ne]
    exact fun h' => h (by simpa using h'.symm)
  · exact fun h => absurd (Finset.mem_univ e) h

end MatrixUnit

end Links5
