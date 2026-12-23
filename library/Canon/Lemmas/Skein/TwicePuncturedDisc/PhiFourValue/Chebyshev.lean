/-
The values on Chebyshev polynomials of a linear map which satisfies a recursion.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# A recursion and the Chebyshev polynomials

A linear map from the polynomials in one variable which satisfies a recursion of degree two over
the polynomials in an element `x` is determined by its values at `1` and `X`.  This file gives its
values at the Chebyshev polynomials `C k`, with `C k (t + t⁻¹) = t ^ k + t⁻ᵏ`.

## Main results

* `Skein.TwicePuncturedDisc.apply_chebyshev_of_cubic`: the values.
-/

open Polynomial

namespace Skein.TwicePuncturedDisc

variable {R : Type*} [CommRing R]

/-- The recursion is satisfied by the polynomials `a ^ k * S (k + s)`. -/
theorem chebyshev_S_recursion {a b : R} (hab : a * b = 1) (s : ℤ) (k : ℕ) :
    C (a ^ (k + 4)) * Chebyshev.S R (k + 4 + s) + C (a ^ k) * Chebyshev.S R (k + s) +
        (C (a ^ 2) + C (b ^ 2) + X ^ 2) * (C (a ^ (k + 2)) * Chebyshev.S R (k + 2 + s)) =
      C (a + b) * (X * (C (a ^ (k + 3)) * Chebyshev.S R (k + 3 + s) +
        C (a ^ (k + 1)) * Chebyshev.S R (k + 1 + s))) := by
  have h2 := Chebyshev.S_add_two R (k + s)
  have h3 := Chebyshev.S_add_two R (k + 1 + s)
  have h4 := Chebyshev.S_add_two R (k + 2 + s)
  rw [show (k : ℤ) + s + 2 = k + 2 + s by ring, show (k : ℤ) + s + 1 = k + 1 + s by ring] at h2
  rw [show (k : ℤ) + 1 + s + 2 = k + 3 + s by ring, show (k : ℤ) + 1 + s + 1 = k + 2 + s by ring]
    at h3
  rw [show (k : ℤ) + 2 + s + 2 = k + 4 + s by ring, show (k : ℤ) + 2 + s + 1 = k + 3 + s by ring]
    at h4
  have hab' : (C a * C b : R[X]) = 1 := by rw [← C_mul, hab, C_1]
  rw [h4, h3, h2]
  simp only [C_pow, C_add]
  linear_combination (C a ^ k * ((C a * C b + 1) *
      (X * Chebyshev.S R (k + 1 + s) - Chebyshev.S R (k + s)) -
    X * C a ^ 2 * (X * (X * Chebyshev.S R (k + 1 + s) - Chebyshev.S R (k + s)) -
      Chebyshev.S R (k + 1 + s)) - X * Chebyshev.S R (k + 1 + s))) * hab'

/-- **The values at the Chebyshev polynomials.**  Let `x`, `x₁`, `y` be elements of an algebra such
that `x` commutes with the others, let `a b = 1`, and let `f` be a linear map with
`f (p X²) + x² f p + (a - b)² f p = (a + b) x f (p X)` for every polynomial `p`, with `f 1 = x₁`
and `f X = (1 - a²) y + b x₁ x`.  Then
`f (C k) = a (bᵏ - aᵏ) y S (k - 1) (x) + x₁ (bᵏ S k (x) - aᵏ S (k - 2) (x))`. -/
theorem apply_chebyshev_of_cubic {S : Type*} [Ring S] [Algebra R S] {x x₁ y : S}
    (h₁ : Commute x x₁) (hy : Commute x y) {a b : R} (hab : a * b = 1) (f : R[X] →ₗ[R] S)
    (hcub : ∀ p, f (p * X ^ 2) + x ^ 2 * f p + (a - b) ^ 2 • f p = (a + b) • (x * f (p * X)))
    (h0 : f 1 = x₁) (hX : f X = (1 - a ^ 2) • y + b • (x₁ * x)) (k : ℕ) :
    f (Chebyshev.C R k) = (a * (b ^ k - a ^ k)) • (y * aeval x (Chebyshev.S R (k - 1))) +
      x₁ * (b ^ k • aeval x (Chebyshev.S R k) - a ^ k • aeval x (Chebyshev.S R (k - 2))) := by
  -- the two polynomials in `x` in the value
  obtain ⟨G, hG⟩ : ∃ G : R[X] → R[X] → S, G = fun u v => y * aeval x u + x₁ * aeval x v := ⟨_, rfl⟩
  have hGadd : ∀ u v u' v', G u v + G u' v' = G (u + u') (v + v') := fun u v u' v' => by
    simp only [hG, map_add, mul_add]
    abel
  have hGsub : ∀ u v u' v', G u v - G u' v' = G (u - u') (v - v') := fun u v u' v' => by
    simp only [hG, map_sub, mul_sub]
    abel
  have hGsmul : ∀ (c : R) u v, c • G u v = G (C c * u) (C c * v) := fun c u v => by
    simp only [hG, map_mul, aeval_C, smul_add, ← Algebra.smul_def, mul_smul_comm]
  have hGX : ∀ u v, x * G u v = G (X * u) (X * v) := fun u v => by
    simp only [hG, map_mul, aeval_X, mul_add, ← mul_assoc, h₁.eq, hy.eq]
  obtain ⟨α, hα⟩ : ∃ α : ℕ → R[X], α = fun k : ℕ =>
      C a * (C (b ^ k) * Chebyshev.S R (k - 1) - C (a ^ k) * Chebyshev.S R (k - 1)) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → R[X], β = fun k : ℕ =>
      C (b ^ k) * Chebyshev.S R k - C (a ^ k) * Chebyshev.S R (k - 2) := ⟨_, rfl⟩
  have hba : b * a = 1 := (mul_comm b a).trans hab
  have hαrec : ∀ k : ℕ, α (k + 4) + α k + (C (a ^ 2) + C (b ^ 2) + X ^ 2) * α (k + 2) =
      C (a + b) * (X * (α (k + 3) + α (k + 1))) := fun k => by
    have e1 := chebyshev_S_recursion hab (-1) k
    have e2 := chebyshev_S_recursion hba (-1) k
    simp only [hα]
    push_cast
    simp only [sub_eq_add_neg] at e1 e2 ⊢
    rw [add_comm b a] at e2
    linear_combination C a * (e2 - e1)
  have hβrec : ∀ k : ℕ, β (k + 4) + β k + (C (a ^ 2) + C (b ^ 2) + X ^ 2) * β (k + 2) =
      C (a + b) * (X * (β (k + 3) + β (k + 1))) := fun k => by
    have e1 := chebyshev_S_recursion hab (-2) k
    have e2 := chebyshev_S_recursion hba 0 k
    simp only [hβ]
    push_cast
    simp only [sub_eq_add_neg, add_zero] at e1 e2 ⊢
    rw [add_comm b a] at e2
    linear_combination e2 - e1
  have hXX : ∀ p, f (p * X ^ 2) = (a + b) • (x * f (p * X)) - x ^ 2 * f p - (a - b) ^ 2 • f p :=
    fun p => by
      rw [← hcub p]
      abel
  have hab' : (C a * C b : R[X]) = 1 := by rw [← C_mul, hab, C_1]
  -- the recursion and the first values in terms of the two polynomials
  have hstep : ∀ {p : R[X]} {u v u' v' : R[X]}, f p = G u v → f (p * X) = G u' v' →
      f (p * X ^ 2) = G (C (a + b) * (X * u') - X ^ 2 * u - C ((a - b) ^ 2) * u)
        (C (a + b) * (X * v') - X ^ 2 * v - C ((a - b) ^ 2) * v) := by
    intro p u v u' v' h h'
    have e : G (C (a + b) * (X * u')) (C (a + b) * (X * v')) =
        G (C (a + b) * (X * u') - X ^ 2 * u - C ((a - b) ^ 2) * u)
          (C (a + b) * (X * v') - X ^ 2 * v - C ((a - b) ^ 2) * v) + x ^ 2 * G u v +
            (a - b) ^ 2 • G u v := by
      rw [pow_two x, mul_assoc, hGX, hGX, hGsmul, hGadd, hGadd]
      congr 1 <;> ring
    rw [hXX, h, h', hGX, hGsmul, e]
    abel
  have f0 : f 1 = G 0 1 := by simp [hG, h0]
  have f1 : f X = G (C (1 - a ^ 2)) (C b * X) := by
    simp only [hG, hX, map_mul, aeval_C, aeval_X, ← Algebra.smul_def]
    rw [mul_smul_comm, ← Algebra.commutes, ← Algebra.smul_def]
  have f2 := hstep f0 (u' := C (1 - a ^ 2)) (v' := C b * X) (by rw [one_mul, f1])
  have hb0 : f (Chebyshev.C R 0) = G (α 0) (β 0) := by
    rw [Chebyshev.C_zero, ← one_add_one_eq_two, map_add, f0, hGadd]
    congr 1
    · simp [hα]
    · simp [hβ, one_add_one_eq_two]
  have hb1 : f (Chebyshev.C R 1) = G (α 1) (β 1) := by
    rw [Chebyshev.C_one, f1]
    congr 1
    · simp [hα]
      linear_combination -hab'
    · simp [hβ]
  have hb2 : f (Chebyshev.C R 2) = G (α 2) (β 2) := by
    rw [Chebyshev.C_two, show (X ^ 2 - 2 : R[X]) = 1 * X ^ 2 - 1 - 1 by ring, map_sub, map_sub, f2,
      f0, hGsub, hGsub]
    congr 1
    · simp [hα]
      linear_combination (-X * (C a + C b)) * hab'
    · simp [hβ, Chebyshev.S_two]
      linear_combination (X ^ 2 + 2) * hab'
  have hb3 : f (Chebyshev.C R 3) = G (α 3) (β 3) := by
    have e3 : Chebyshev.C R 3 = X * X ^ 2 - X - X - X := by
      have h := Chebyshev.C_add_two R 1
      norm_num [Chebyshev.C_two] at h
      rw [h]
      ring
    have f2' := f2
    rw [one_mul, pow_two] at f2'
    rw [e3, map_sub, map_sub, map_sub, hstep f1 f2', f1, hGsub, hGsub, hGsub]
    have hS : Chebyshev.S R 3 = X ^ 3 - 2 * X := by
      have h := Chebyshev.S_add_two R 1
      norm_num [Chebyshev.S_two] at h
      rw [h]
      ring
    congr 1
    · simp [hα, Chebyshev.S_two]
      linear_combination (2 * (1 - C a ^ 2) * (X ^ 2 + 1) - (C a * C b + 1) * (X ^ 2 - 1) -
        C b ^ 2 * (X ^ 2 - 1)) * hab'
    · simp [hβ, hS]
      linear_combination ((C a + 2 * C b) * X ^ 3 + 3 * C b * X) * hab'
  have key : ∀ k : ℕ, f (Chebyshev.C R k) = G (α k) (β k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k, ih with
      | 0, _ => exact hb0
      | 1, _ => exact hb1
      | 2, _ => exact hb2
      | 3, _ => exact hb3
      | k + 4, ih =>
        have h2 := Chebyshev.C_add_two R k
        have h3 := Chebyshev.C_add_two R (k + 1)
        have h4 := Chebyshev.C_add_two R (k + 2)
        rw [show (k : ℤ) + 1 + 2 = k + 3 by ring, show (k : ℤ) + 1 + 1 = k + 2 by ring] at h3
        rw [show (k : ℤ) + 2 + 2 = k + 4 by ring, show (k : ℤ) + 2 + 1 = k + 3 by ring] at h4
        have i0 := ih k (by omega)
        have i1 := ih (k + 1) (by omega)
        have i2 := ih (k + 2) (by omega)
        have i3 := ih (k + 3) (by omega)
        push_cast at i0 i1 i2 i3 ⊢
        have e1 : Chebyshev.C R (k + 2) * X = Chebyshev.C R (k + 3) + Chebyshev.C R (k + 1) := by
          linear_combination -h3
        have e2 : Chebyshev.C R (k + 4) = Chebyshev.C R (k + 2) * X ^ 2 - (2 : R) •
            Chebyshev.C R (k + 2) - Chebyshev.C R k := by
          rw [ofNat_smul_eq_nsmul, two_nsmul]
          linear_combination h4 + X * h3 + h2
        have hab2 : (a - b) ^ 2 + 2 = a ^ 2 + b ^ 2 := by linear_combination (-2) * hab
        have e3 : G ((C (a ^ 2) + C (b ^ 2) + X ^ 2) * α (k + 2))
            ((C (a ^ 2) + C (b ^ 2) + X ^ 2) * β (k + 2)) =
              (a ^ 2 + b ^ 2) • G (α (k + 2)) (β (k + 2)) +
                x ^ 2 * G (α (k + 2)) (β (k + 2)) := by
          rw [pow_two x, mul_assoc, hGX, hGX, hGsmul, hGadd]
          congr 1 <;> rw [C_add] <;> ring
        rw [e2, map_sub, map_sub, map_smul, hXX, e1, map_add, i0, i1, i2, i3, hGadd, hGX, hGsmul,
          ← hαrec, ← hβrec, ← hGadd, ← hGadd, e3, ← hab2]
        module
  rw [key, hG, hα, hβ]
  simp only [map_mul, map_sub, aeval_C, ← Algebra.smul_def]
  rw [mul_smul_comm, mul_sub, mul_smul_comm, mul_smul_comm, ← sub_smul, smul_smul]

end Skein.TwicePuncturedDisc
