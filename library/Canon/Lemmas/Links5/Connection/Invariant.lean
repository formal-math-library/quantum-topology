import Canon.Lemmas.Links5.Connection.PathMatrix
import Mathlib.Algebra.Star.Module

/-!
# Invariant forms of open strings

An open string is a path of the form "initial part, middle edge" together with a final part. A
sesquilinear form of combinations of open strings that is invariant under matrices between the
initial parts and under matrices between the final parts is given by a matrix between the middle
edges.

## Main results

* `Links5.exists_whisker_of_invariant`: the matrix of an invariant form.
-/

open scoped Matrix

namespace Links5

open Published5

theorem conjTranspose_single {ι : Type*} [DecidableEq ι] {M : ι → Type*} (i : ι)
    (A : Matrix (M i) (M i) ℂ) (j : ι) : ((Pi.single i A : ∀ i, Matrix (M i) (M i) ℂ) j)ᴴ =
      (Pi.single i Aᴴ : ∀ i, Matrix (M i) (M i) ℂ) j :=
  Pi.apply_single (fun i (A : Matrix (M i) (M i) ℂ) => Aᴴ)
    (fun _ => Matrix.conjTranspose_zero) i A j

/-- A family of matrices is a combination of matrix units. -/
theorem eq_sum_single {W : Type*} [Fintype W] [DecidableEq W] {M N : W → Type*}
    [∀ w, Fintype (M w)] [∀ w, DecidableEq (M w)] [∀ w, Fintype (N w)] [∀ w, DecidableEq (N w)]
    (y : ∀ w, Matrix (M w) (N w) ℂ) : y = ∑ w, ∑ i, ∑ η, y w i η •
      (Pi.single w (Matrix.single i η 1) : ∀ w, Matrix (M w) (N w) ℂ) := by
  funext w
  rw [Finset.sum_apply, Finset.sum_eq_single w]
  · simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same, Matrix.smul_single, smul_eq_mul,
      mul_one]
    exact Matrix.matrix_eq_sum_single (y w)
  · intro w' _ h
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_of_ne h.symm, smul_zero,
      Finset.sum_const_zero]
  · exact fun h => absurd (Finset.mem_univ w) h

variable {V W : Type} [DecidableEq V] [Fintype V] [DecidableEq W] {P : V → Type}
  [∀ v, DecidableEq (P v)] [∀ v, Fintype (P v)] {N : W → Type} [∀ w, DecidableEq (N w)]
  [∀ w, Fintype (N w)] {E F : V → W → Type} [∀ v w, DecidableEq (E v w)] [∀ v w, Fintype (E v w)]
  [∀ v w, DecidableEq (F v w)] [∀ v w, Fintype (F v w)]

theorem amplify_single_mul_single (x : ∀ w, Matrix (Prolong P E w) (N w) ℂ) (v : V) (w : W)
    (p q : P v) (η θ : N w) : (fun w' => amplify E (Pi.single v (Matrix.single q p 1)) w' * x w' *
      (Pi.single w (Matrix.single η θ 1) : ∀ w, Matrix (N w) (N w) ℂ) w') =
    ∑ e, x w ⟨v, p, e⟩ η • (Pi.single w (Matrix.single ⟨v, q, e⟩ θ 1) :
      ∀ w, Matrix (Prolong P E w) (N w) ℂ) := by
  funext w'
  rw [Finset.sum_apply]
  by_cases hw : w' = w
  · subst hw
    simp only [Pi.smul_apply, Pi.single_eq_same, amplify_single, Matrix.sum_mul,
      Matrix.single_mul_mul_single, one_mul, mul_one, Matrix.smul_single, smul_eq_mul]
  · simp only [Pi.smul_apply, Pi.single_eq_of_ne hw, Matrix.mul_zero, smul_zero,
      Finset.sum_const_zero]

/-- **A sesquilinear form of open strings that is invariant under matrices between the initial parts
and between the final parts is given by a matrix between the edges in the middle.** -/
theorem exists_whisker_of_invariant [Fintype W] (B : (∀ w, Matrix (Prolong P F w) (N w) ℂ) →ₗ⋆[ℂ]
      (∀ w, Matrix (Prolong P E w) (N w) ℂ) →ₗ[ℂ] ℂ)
    (hl : ∀ (a : ∀ v, Matrix (P v) (P v) ℂ) y x, B y (fun w => amplify E a w * x w) =
      B (fun w => amplify F (fun v => (a v)ᴴ) w * y w) x)
    (hr : ∀ (b : ∀ w, Matrix (N w) (N w) ℂ) y x, B y (fun w => x w * b w) =
      B (fun w => y w * (b w)ᴴ) x) :
    ∃ c : ∀ v w, Matrix (F v w) (E v w) ℂ, (∀ v w, (P v → N w → False) → c v w = 0) ∧
      ∀ y x, B y x = ∑ w, ((y w)ᴴ * (whisker P c w * x w)).trace := by
  classical
  let c : ∀ v w, Matrix (F v w) (E v w) ℂ := fun v w => if h : Nonempty (P v) ∧ Nonempty (N w) then
    Matrix.of fun f e => B (Pi.single w (Matrix.single ⟨v, h.1.some, f⟩ h.2.some 1))
      (Pi.single w (Matrix.single ⟨v, h.1.some, e⟩ h.2.some 1)) else 0
  have hc : ∀ v w p η f x, B (Pi.single w (Matrix.single ⟨v, p, f⟩ η 1)) x =
      ∑ e, c v w f e * x w ⟨v, p, e⟩ η := fun v w p η f x => by
    have h : Nonempty (P v) ∧ Nonempty (N w) := ⟨⟨p⟩, ⟨η⟩⟩
    have h1 : c v w = Matrix.of fun f e =>
      B (Pi.single w (Matrix.single ⟨v, h.1.some, f⟩ h.2.some 1))
        (Pi.single w (Matrix.single ⟨v, h.1.some, e⟩ h.2.some 1)) := dif_pos h
    rw [h1]
    generalize h.1.some = q
    generalize h.2.some = θ
    have h2 := amplify_single_mul_single x v w p q η θ
    have h3 := amplify_single_mul_single (Pi.single w (Matrix.single ⟨v, q, f⟩ θ 1) :
      ∀ w, Matrix (Prolong P F w) (N w) ℂ) v w q p θ η
    rw [Finset.sum_eq_single f] at h3
    · rw [Pi.single_eq_same, Matrix.single_apply_same, one_smul] at h3
      rw [← h3]
      have h4 := hr (Pi.single w (Matrix.single η θ 1)) (fun w' =>
        amplify F (Pi.single v (Matrix.single p q 1)) w' *
          (Pi.single w (Matrix.single ⟨v, q, f⟩ θ 1) : ∀ w, Matrix (Prolong P F w) (N w) ℂ) w') x
      have h5 := hl (Pi.single v (Matrix.single q p 1))
        (Pi.single w (Matrix.single ⟨v, q, f⟩ θ 1))
        (fun w' => x w' * (Pi.single w (Matrix.single η θ 1) : ∀ w, Matrix (N w) (N w) ℂ) w')
      simp only [conjTranspose_single, Matrix.conjTranspose_single, star_one] at h4 h5
      simp only [← Matrix.mul_assoc] at h5
      rw [← h4, ← h5, h2, map_sum]
      exact Finset.sum_congr rfl fun e _ => (map_smul _ _ _).trans (mul_comm _ _)
    · intro e _ h
      rw [Pi.single_eq_same, Matrix.single_apply_of_row_ne, zero_smul]
      exact fun h' => h (by simpa using h'.symm)
    · exact fun h => absurd (Finset.mem_univ f) h
  refine ⟨c, fun v w h => dif_neg fun h' => h h'.1.some h'.2.some, fun y x => ?_⟩
  conv_lhs => rw [eq_sum_single y]
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ⟨v, p, f⟩ _ => ?_
  rw [hc, whisker_mul_apply]
  rfl

end Links5
