import Canon.Other.Proofs.Braid.LawrenceKrammer.Matrix
import Mathlib.Tactic.Module

/-!
# Relations between the Lawrence–Krammer matrices

Values of the matrices on basis vectors, the braid relations and the cubic equation.
-/

namespace Canon

open Matrix

namespace StrandPair

variable {n : ℕ} {R : Type*} [Zero R] [One R]

theorem basisVector_eq_single (p : StrandPair n) :
    (basisVector (p.1.1 : ℕ) (p.1.2 : ℕ) : StrandPair n → R) = Pi.single p 1 := by
  funext r
  rcases eq_or_ne r p with rfl | h
  · simp [basisVector]
  · rw [Pi.single_eq_of_ne h, basisVector, if_neg]
    exact fun h' => h (Subtype.ext (Prod.ext (Fin.ext h'.1) (Fin.ext h'.2)))

end StrandPair

namespace LawrenceKrammer

open StrandPair

variable {n : ℕ} {R : Type*} [CommRing R]

variable (q t : R)

theorem generatorMatrix_mulVec {i : ℕ} (hi : i < n - 1) {j k : ℕ} (hjk : j < k) (hk : k < n) :
    generatorMatrix q t ⟨i, hi⟩ *ᵥ (basisVector j k : StrandPair n → R) =
      generatorImage q t i j k := by
  obtain ⟨p, rfl, rfl⟩ : ∃ p : StrandPair n, (p.1.1 : ℕ) = j ∧ (p.1.2 : ℕ) = k :=
    ⟨⟨(⟨j, by omega⟩, ⟨k, hk⟩), hjk⟩, rfl, rfl⟩
  rw [basisVector_eq_single, mulVec_single_one]
  rfl

section

variable {i j k : ℕ} (hi : i < n - 1) (hjk : j < k) (hk : k < n)
include hjk hk

theorem mulVec_far (h : i ≠ j) (h' : i ≠ k) (h₁ : i + 1 ≠ j) (h₂ : i + 1 ≠ k) :
    generatorMatrix q t ⟨i, hi⟩ *ᵥ basisVector j k = (basisVector j k : StrandPair n → R) := by
  rw [generatorMatrix_mulVec q t hi hjk hk, generatorImage, if_neg (by omega), if_neg h₁, if_neg h,
    if_neg h₂, if_neg h']

theorem mulVec_loop (h : i = j) (h' : i + 1 = k) :
    generatorMatrix q t ⟨i, hi⟩ *ᵥ basisVector j k =
      (-(t * q ^ 2)) • (basisVector j k : StrandPair n → R) := by
  rw [generatorMatrix_mulVec q t hi hjk hk, generatorImage, if_pos ⟨h, h'⟩]

theorem mulVec_right_fst (h : i + 1 = j) :
    generatorMatrix q t ⟨i, hi⟩ *ᵥ basisVector j k =
      q • (basisVector i k : StrandPair n → R) + (q ^ 2 - q) • basisVector i j +
        (1 - q) • basisVector j k := by
  rw [generatorMatrix_mulVec q t hi hjk hk, generatorImage, if_neg (by omega), if_pos h]

theorem mulVec_left_fst (h : i = j) (h' : i + 1 ≠ k) :
    generatorMatrix q t ⟨i, hi⟩ *ᵥ basisVector j k =
      (basisVector (j + 1) k : StrandPair n → R) := by
  rw [generatorMatrix_mulVec q t hi hjk hk, generatorImage, if_neg (by omega), if_neg (by omega),
    if_pos h]

theorem mulVec_right_snd (h : i + 1 = k) (h' : i ≠ j) :
    generatorMatrix q t ⟨i, hi⟩ *ᵥ basisVector j k =
      q • (basisVector j i : StrandPair n → R) + (1 - q) • basisVector j k -
        ((q ^ 2 - q) * t) • basisVector i k := by
  rw [generatorMatrix_mulVec q t hi hjk hk, generatorImage, if_neg (by omega), if_neg (by omega),
    if_neg h', if_pos h]

theorem mulVec_left_snd (h : i = k) :
    generatorMatrix q t ⟨i, hi⟩ *ᵥ basisVector j k =
      (basisVector j (k + 1) : StrandPair n → R) := by
  rw [generatorMatrix_mulVec q t hi hjk hk, generatorImage, if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos h]

end

theorem ext_of_basisVector {A B : Matrix (StrandPair n) (StrandPair n) R}
    (h : ∀ j k : ℕ, j < k → k < n → A *ᵥ basisVector j k = B *ᵥ basisVector j k) : A = B :=
  Matrix.ext_of_mulVec_single fun p => by
    simpa [basisVector_eq_single] using h p.1.1 p.1.2 p.2 p.1.2.isLt

theorem generatorMatrix_comm {i i' : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ i') :
    generatorMatrix q t i * generatorMatrix q t i' =
      generatorMatrix q t i' * generatorMatrix q t i := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨i', hi'⟩ := i'
  simp only at h
  refine ext_of_basisVector fun j k hjk hk => ?_
  simp only [← mulVec_mulVec]
  rcases (show j < i ∨ j = i ∨ j = i + 1 ∨ (i + 1 < j ∧ j < i') ∨ j = i' ∨ j = i' + 1 ∨ i' + 1 < j
    by omega) with hj | hj | hj | hj | hj | hj | hj <;>
  rcases (show k < i ∨ k = i ∨ k = i + 1 ∨ (i + 1 < k ∧ k < i') ∨ k = i' ∨ k = i' + 1 ∨ i' + 1 < k
    by omega) with hk' | hk' | hk' | hk' | hk' | hk' | hk' <;>
  (try subst j) <;> (try subst k) <;>
  first
    | omega
    | (simp (disch := omega) only [mulVec_add, mulVec_sub, mulVec_smul, mulVec_far, mulVec_loop,
        mulVec_right_fst, mulVec_left_fst, mulVec_right_snd, mulVec_left_snd]
       try module)

theorem generatorMatrix_braid {i i' : Fin (n - 1)} (h : (i : ℕ) + 1 = i') :
    generatorMatrix q t i * generatorMatrix q t i' * generatorMatrix q t i =
      generatorMatrix q t i' * generatorMatrix q t i * generatorMatrix q t i' := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨i', hi'⟩ := i'
  simp only at h
  subst h
  refine ext_of_basisVector fun j k hjk hk => ?_
  simp only [← mulVec_mulVec]
  rcases (show j < i ∨ j = i ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ i + 1 + 1 < j by omega)
    with hj | hj | hj | hj | hj <;>
  rcases (show k < i ∨ k = i ∨ k = i + 1 ∨ k = i + 1 + 1 ∨ i + 1 + 1 < k by omega)
    with hk' | hk' | hk' | hk' | hk' <;>
  (try subst j) <;> (try subst k) <;>
  first
    | omega
    | (simp (disch := omega) only [mulVec_add, mulVec_sub, mulVec_smul, mulVec_far, mulVec_loop,
        mulVec_right_fst, mulVec_left_fst, mulVec_right_snd, mulVec_left_snd]
       try module)

/-- The matrix of a generator satisfies the cubic equation with roots `1`, `-q`, `-t q²`. -/
theorem generatorMatrix_cubic (i : Fin (n - 1)) :
    generatorMatrix q t i * (generatorMatrix q t i * generatorMatrix q t i +
        (q + t * q ^ 2 - 1) • generatorMatrix q t i + (t * q ^ 3 - q - t * q ^ 2) • 1) =
      (t * q ^ 3) • 1 := by
  obtain ⟨i, hi⟩ := i
  refine ext_of_basisVector fun j k hjk hk => ?_
  simp only [← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec]
  rcases (show j < i ∨ j = i ∨ j = i + 1 ∨ i + 1 < j by omega) with hj | hj | hj | hj <;>
  rcases (show k < i ∨ k = i ∨ k = i + 1 ∨ i + 1 < k by omega) with hk' | hk' | hk' | hk' <;>
  (try subst j) <;> (try subst k) <;>
  first
    | omega
    | (simp (disch := omega) only [mulVec_add, mulVec_sub, mulVec_smul, mulVec_far, mulVec_loop,
        mulVec_right_fst, mulVec_left_fst, mulVec_right_snd, mulVec_left_snd]
       try module)

theorem generatorMatrix_mul_inverse (q t : Rˣ) (i : Fin (n - 1)) :
    generatorMatrix (q : R) t i * ((↑(t * q ^ 3)⁻¹ : R) •
        (generatorMatrix (q : R) t i * generatorMatrix (q : R) t i +
          ((q : R) + t * (q : R) ^ 2 - 1) • generatorMatrix (q : R) t i +
          ((t : R) * (q : R) ^ 3 - q - t * (q : R) ^ 2) • 1)) = 1 := by
  rw [mul_smul_comm, generatorMatrix_cubic, smul_smul, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, Units.inv_mul, one_smul]

end LawrenceKrammer

end Canon
