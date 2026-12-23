import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.SlopeTrace
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The traces next to three half twists

The slopes `(3 k + 1, k)` differ by the slope `(3, 1)` of three half twists. With `u = y - 1` and
`r = y + 2 - c` the trace at `(6 j + 1, 2 j)` is two plus `u - 1` times the square of
`S j + S (j - 1) * (1 + u * r)`, the Chebyshev polynomials taken at `t = r * u ^ 2 - 2`: a
polynomial in `t` and linear in `u * r`.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.slopeTrace_threeTwists`
-/

noncomputable section

open Polynomial

namespace Canon.UnorientedVirtualTangleDiagram

variable {R : Type*} [CommRing R]

/-- The square root of the trace at `(6 j + 1, 2 j)` less two, over the abelian form. -/
def threeTwistRoot (u r : R) (j : ℤ) : R :=
  (Chebyshev.S R j).eval (r * u ^ 2 - 2) +
    (Chebyshev.S R (j - 1)).eval (r * u ^ 2 - 2) * (1 + u * r)

variable (u r : R)

theorem threeTwistRoot_zero : threeTwistRoot u r 0 = 1 := by simp [threeTwistRoot]

theorem threeTwistRoot_recurrence (j : ℤ) :
    threeTwistRoot u r (j + 1) + threeTwistRoot u r (j - 1) =
      (r * u ^ 2 - 2) * threeTwistRoot u r j := by
  have h : ∀ n : ℤ, (Chebyshev.S R (n + 1)).eval (r * u ^ 2 - 2) +
      (Chebyshev.S R (n - 1)).eval (r * u ^ 2 - 2) =
        (r * u ^ 2 - 2) * (Chebyshev.S R n).eval (r * u ^ 2 - 2) := fun n => by
    rw [Chebyshev.S_sub_one, eval_sub, eval_mul, eval_X]
    ring
  have h₁ := h j
  have h₂ := h (j - 1)
  rw [sub_add_cancel] at h₂
  rw [threeTwistRoot, threeTwistRoot, threeTwistRoot, add_sub_cancel_right]
  linear_combination h₁ + (1 + u * r) * h₂

theorem threeTwistRoot_invariant (j : ℤ) :
    threeTwistRoot u r j ^ 2 + threeTwistRoot u r (j + 1) ^ 2 -
        (r * u ^ 2 - 2) * threeTwistRoot u r j * threeTwistRoot u r (j + 1) =
      u ^ 2 * r * (1 + r + u * r) := by
  have h := congrArg (eval (r * u ^ 2 - 2)) (Chebyshev.S_sq_add_S_sq R (j - 1))
  simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_X, eval_one, sub_add_cancel] at h
  have h' : (Chebyshev.S R (j + 1)).eval (r * u ^ 2 - 2) =
      (r * u ^ 2 - 2) * (Chebyshev.S R j).eval (r * u ^ 2 - 2) -
        (Chebyshev.S R (j - 1)).eval (r * u ^ 2 - 2) := by
    rw [Chebyshev.S_sub_one R j, eval_sub, eval_mul, eval_X]
    ring
  simp only [threeTwistRoot, add_sub_cancel_right, h']
  linear_combination u ^ 2 * r * (1 + r + u * r) * h

/-- The trace at the slope `(6 j + 1, 2 j)`. -/
theorem slopeTrace_threeTwists (j : ℤ) :
    slopeTrace (u + 3 - r) (u + 1) (1 + 6 * j, 2 * j) =
      2 + (u - 1) * threeTwistRoot u r j ^ 2 := by
  set F := slopeTrace (u + 3 - r) (u + 1)
  set t := r * u ^ 2 - 2
  set K := (u + 1) * (r * (u - 1) + 1)
  set ρ := threeTwistRoot u r
  have h10 : F (1, 0) = u + 1 := by simp [F, slopeTrace_of_natAbs_le_one]
  have h11 : F (1, 1) = 2 - r := by
    simp only [F, slopeTrace_of_natAbs_le_one (v := ((1, 1) : ℤ × ℤ)) _ _ le_rfl]
    simp only [one_ne_zero, if_false, Int.not_even_one]
    ring
  have h01 : F (0, 1) = 2 := by simp [F, slopeTrace_of_natAbs_le_one]
  have h21 : F (2, 1) = 2 + u * r - r := by
    have h := slopeTrace_add_add_sub (u + 3 - r) (u + 1) (v := ((1, 1) : ℤ × ℤ)) (w := (1, 0))
      (by simp [slopeDet])
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk] at h
    norm_num at h
    simp only [F] at h10 h11 h01 ⊢
    rw [h10, h11, h01] at h
    linear_combination h
  have h31 : F (3, 1) = -t := by
    have h := slopeTrace_add_add_sub (u + 3 - r) (u + 1) (v := ((2, 1) : ℤ × ℤ)) (w := (1, 0))
      (by simp [slopeDet])
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk] at h
    norm_num at h
    simp only [F] at h10 h11 h21 ⊢
    rw [h10, h11, h21] at h
    linear_combination h
  have hstep : ∀ k : ℤ, F (1 + 3 * (k + 1), k + 1) + F (1 + 3 * (k - 1), k - 1) =
      2 * (u + 3 - r) + t * F (1 + 3 * k, k) := by
    intro k
    have h := slopeTrace_add_add_sub (u + 3 - r) (u + 1) (v := (1 + 3 * k, k)) (w := (3, 1))
      (by simp [slopeDet])
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk] at h
    simp only [F] at h31 ⊢
    rw [show 1 + 3 * k + 3 = 1 + 3 * (k + 1) by ring, show 1 + 3 * k - 3 = 1 + 3 * (k - 1) by ring,
      h31] at h
    linear_combination h
  have hinv : ∀ j, ρ j ^ 2 + ρ (j + 1) ^ 2 - t * ρ j * ρ (j + 1) = u ^ 2 * r * (1 + r + u * r) :=
    threeTwistRoot_invariant u r
  suffices hall : ∀ j : ℤ, F (1 + 3 * (2 * j), 2 * j) = 2 + (u - 1) * ρ j ^ 2 ∧
      F (1 + 3 * (2 * j + 1), 2 * j + 1) = K + (u - 1) * (ρ j * ρ (j + 1)) by
    rw [show 1 + 6 * j = 1 + 3 * (2 * j) by ring]
    exact (hall j).1
  intro j
  induction j using Int.induction_on with
  | zero =>
    have h := hstep 0
    have hm : F (1 + 3 * (0 - 1), 0 - 1) = F (2, 1) := slopeTrace_neg _ _ (2, 1)
    have hρ : ρ 0 = 1 := threeTwistRoot_zero u r
    have hρ1 : ρ (0 + 1) = t + (1 + u * r) := by simp [ρ, threeTwistRoot, t]
    rw [hm, h21] at h
    simp only [mul_zero, add_zero, zero_add] at h ⊢
    rw [h10] at h ⊢
    refine ⟨by rw [hρ]; ring, ?_⟩
    rw [zero_add] at hρ1
    simp only [mul_one] at h ⊢
    rw [hρ, hρ1]
    simp only [K, t] at h ⊢
    linear_combination h
  | succ i ih =>
    obtain ⟨hA, hB⟩ := ih
    have h₁ := hstep (2 * i + 1)
    have h₂ := hstep (2 * (i + 1))
    have hr := threeTwistRoot_recurrence u r (i + 1)
    rw [add_sub_cancel_right] at h₁ hr
    rw [show (2 * ((i : ℤ) + 1) - 1) = 2 * i + 1 by ring] at h₂
    rw [show (2 * (i : ℤ) + 1 + 1) = 2 * (i + 1) by ring, hA, hB] at h₁
    have hA' : F (1 + 3 * (2 * ((i : ℤ) + 1)), 2 * (i + 1)) = 2 + (u - 1) * ρ (i + 1) ^ 2 := by
      simp only [K, t] at h₁ ⊢
      linear_combination h₁ - (u - 1) * hinv i
    refine ⟨hA', ?_⟩
    rw [hA', hB] at h₂
    simp only [K, t] at h₂ ⊢
    linear_combination h₂ - (u - 1) * ρ (i + 1) * hr
  | pred i ih =>
    obtain ⟨hA, hB⟩ := ih
    have h₁ := hstep (2 * -(i : ℤ))
    have h₂ := hstep (2 * -(i : ℤ) - 1)
    have hr := threeTwistRoot_recurrence u r (-(i : ℤ))
    rw [sub_add_cancel] at h₂
    rw [hA, hB, show (2 * -(i : ℤ) - 1) = 2 * (-i - 1) + 1 by ring] at h₁
    have hB' : F (1 + 3 * (2 * (-(i : ℤ) - 1) + 1), 2 * (-i - 1) + 1) =
        K + (u - 1) * (ρ (-i - 1) * ρ (-i - 1 + 1)) := by
      rw [sub_add_cancel]
      simp only [K, t] at h₁ ⊢
      linear_combination h₁ - (u - 1) * ρ (-i) * hr
    refine ⟨?_, hB'⟩
    rw [sub_add_cancel] at hB'
    rw [show (2 * -(i : ℤ) - 1 - 1) = 2 * (-i - 1) by ring, hA,
      show (2 * -(i : ℤ) - 1) = 2 * (-i - 1) + 1 by ring, hB'] at h₂
    have hi := hinv (-i - 1)
    rw [sub_add_cancel] at hi
    simp only [K, t] at h₂ hi ⊢
    linear_combination h₂ - (u - 1) * hi

end Canon.UnorientedVirtualTangleDiagram

end
