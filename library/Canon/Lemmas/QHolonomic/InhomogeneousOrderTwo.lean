import Canon.QHolonomic.RecurrencePolynomial
import Canon.QHolonomic.MEssentialEquality
import Canon.Lemmas.QHolonomic.RecurrenceGenerators
import Canon.Lemmas.QHolonomic.RecurrenceCriteria

/-!
# Recurrence polynomials from inhomogeneous recurrences of order two

Let `f : ℤ → R` satisfy an inhomogeneous recurrence
`e (b₂(M) f(n + 2) + b₁(M) f(n + 1) + b₀(M) f(n)) = b(M)` at `M = t ^ (2 * n)`, with polynomials
`b₀`, `b₁`, `b₂`, `b` in `M` and a constant `e ≠ 0`. Writing `B = b₂(M) L² + b₁(M) L + b₀(M)` and
`σ` for the substitution of `t² M` for `M`, the operator `b(M) σ(B) L - σ(b)(M) B` of order three
annihilates `f`. This file shows that it is, up to a factor in `M`, the recurrence polynomial of
`f` as soon as `f` is not a rational function of `t ^ (2 * n)` and, after a specialisation `φ` of
the ground ring with `φ(t)² = 1` whose kernel is contained in a proper principal ideal, the
polynomials `b` and `b₂` do not vanish and the discriminant `b₁² - 4 b₂ b₀` is not a square. The
case of interest is `R = ℂ[t, t⁻¹]` with `φ` the evaluation at `t = -1`.

## Main results

* `QHolonomic.polyOp_inhomogeneousAnnihilator_mem`: the operator of order three annihilates `f`.
* `QHolonomic.eq_zero_of_inhomogeneous_firstOrder`: `f` satisfies no inhomogeneous recurrence of
  order one.
* `QHolonomic.eq_zero_of_polyOp_mem_of_inhomogeneous`: no nonzero operator of order at most two
  annihilates `f`.
* `QHolonomic.exists_isRecurrencePolynomial_of_inhomogeneous_of_ringHom`: `f` has a recurrence
  polynomial whose image under `φ` is `M`-essentially equal to `(L - 1) (b₂ L² + b₁ L + b₀)`.
* `QHolonomic.exists_isRecurrencePolynomial_of_inhomogeneous`: the case of `ℂ[t, t⁻¹]` and the
  evaluation at `t = -1`.
-/

open Polynomial
open scoped LaurentPolynomial

namespace QHolonomic

section Operator

variable {R : Type*} [CommRing R]

/-- `scalePoly t` substitutes `t² M` for `M`. -/
theorem scalePoly_eq_comp (t : Rˣ) (p : R[X]) :
    scalePoly t p = p.comp (C ((t ^ 2 : Rˣ) : R) * X) := by
  simp [scalePoly, algEquivOfCompEqX, Polynomial.aeval_def, Polynomial.comp]

/-- `scalePoly t` fixes the constants. -/
theorem scalePoly_C (t : Rˣ) (r : R) : scalePoly t (C r) = C r := by
  rw [scalePoly_eq_comp, C_comp]

/-- The value of `scalePoly t p` at `t ^ (2 * n)` is the value of `p` at `t ^ (2 * (n + 1))`. -/
theorem eval_scalePoly (t : Rˣ) (p : R[X]) (n : ℤ) :
    (scalePoly t p).eval ((t ^ (2 * n) : Rˣ) : R) = p.eval ((t ^ (2 * (n + 1)) : Rˣ) : R) := by
  rw [scalePoly_eq_comp, eval_comp, eval_mul, eval_C, eval_X, ← Units.val_mul, ← zpow_natCast t 2,
    ← zpow_add]
  congr 3
  push_cast
  ring

/-- The action of an operator `∑ γ_j(M) L^j` of order at most three. -/
theorem torusAction_polyOp_of_natDegree_lt_four (t : Rˣ) {γ : R[X][X]} (hγ : γ.natDegree < 4)
    (f : ℤ → R) (n : ℤ) :
    torusAction t (polyOp t γ) f n =
      (γ.coeff 0).eval ((t ^ (2 * n) : Rˣ) : R) * f n +
        (γ.coeff 1).eval ((t ^ (2 * n) : Rˣ) : R) * f (n + 1) +
        (γ.coeff 2).eval ((t ^ (2 * n) : Rˣ) : R) * f (n + 2) +
        (γ.coeff 3).eval ((t ^ (2 * n) : Rˣ) : R) * f (n + 3) := by
  rw [torusAction_polyOp_range t γ f n 4 hγ]
  simp [Finset.sum_range_succ]

/-- The operator `b(M) σ(B) L - σ(b)(M) B` of order three attached to the operator
`B = b₂(M) L² + b₁(M) L + b₀(M)` and to a polynomial `b` in `M`, where `σ` substitutes `t² M` for
`M`: it annihilates the functions `f` with `B f = b / e` for a constant `e`. -/
noncomputable def inhomogeneousAnnihilator (t : Rˣ) (b₀ b₁ b₂ b : R[X]) : R[X][X] :=
  C (b * scalePoly t b₂) * X ^ 3 + C (b * scalePoly t b₁ - scalePoly t b * b₂) * X ^ 2 +
    C (b * scalePoly t b₀ - scalePoly t b * b₁) * X + C (-(scalePoly t b * b₀))

/-- The operator `inhomogeneousAnnihilator t b₀ b₁ b₂ b` has degree at most three in `L`. -/
theorem natDegree_inhomogeneousAnnihilator_le (t : Rˣ) (b₀ b₁ b₂ b : R[X]) :
    (inhomogeneousAnnihilator t b₀ b₁ b₂ b).natDegree ≤ 3 :=
  natDegree_cubic_le

/-- The coefficient `-σ(b) b₀` of `L⁰` in `inhomogeneousAnnihilator t b₀ b₁ b₂ b`. -/
theorem inhomogeneousAnnihilator_coeff_zero (t : Rˣ) (b₀ b₁ b₂ b : R[X]) :
    (inhomogeneousAnnihilator t b₀ b₁ b₂ b).coeff 0 = -(scalePoly t b * b₀) := by
  simp only [inhomogeneousAnnihilator, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  simp

/-- The coefficient `b σ(b₀) - σ(b) b₁` of `L` in `inhomogeneousAnnihilator t b₀ b₁ b₂ b`. -/
theorem inhomogeneousAnnihilator_coeff_one (t : Rˣ) (b₀ b₁ b₂ b : R[X]) :
    (inhomogeneousAnnihilator t b₀ b₁ b₂ b).coeff 1 = b * scalePoly t b₀ - scalePoly t b * b₁ := by
  simp only [inhomogeneousAnnihilator, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  simp

/-- The coefficient `b σ(b₁) - σ(b) b₂` of `L²` in `inhomogeneousAnnihilator t b₀ b₁ b₂ b`. -/
theorem inhomogeneousAnnihilator_coeff_two (t : Rˣ) (b₀ b₁ b₂ b : R[X]) :
    (inhomogeneousAnnihilator t b₀ b₁ b₂ b).coeff 2 = b * scalePoly t b₁ - scalePoly t b * b₂ := by
  simp only [inhomogeneousAnnihilator, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  simp

/-- The coefficient `b σ(b₂)` of `L³` in `inhomogeneousAnnihilator t b₀ b₁ b₂ b`. -/
theorem inhomogeneousAnnihilator_coeff_three (t : Rˣ) (b₀ b₁ b₂ b : R[X]) :
    (inhomogeneousAnnihilator t b₀ b₁ b₂ b).coeff 3 = b * scalePoly t b₂ := by
  simp only [inhomogeneousAnnihilator, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  simp

/-- A solution `f` of the inhomogeneous recurrence
`e (b₂(M) f(n + 2) + b₁(M) f(n + 1) + b₀(M) f(n)) = b(M)` at `M = t ^ (2 * n)`, with `e ≠ 0`, is
annihilated by the operator `inhomogeneousAnnihilator t b₀ b₁ b₂ b` of order three. -/
theorem polyOp_inhomogeneousAnnihilator_mem [IsDomain R] (t : Rˣ) (f : ℤ → R)
    (b₀ b₁ b₂ b : R[X]) {e : R} (he : e ≠ 0)
    (hrec : ∀ n : ℤ, e * (b₂.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + 2) +
        b₁.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + 1) + b₀.eval ((t ^ (2 * n) : Rˣ) : R) * f n) =
      b.eval ((t ^ (2 * n) : Rˣ) : R)) :
    polyOp t (inhomogeneousAnnihilator t b₀ b₁ b₂ b) ∈ recurrenceIdeal t f := by
  rw [mem_recurrenceIdeal]
  funext n
  have h1 := hrec n
  have h2 := hrec (n + 1)
  rw [show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring] at h2
  rw [torusAction_polyOp_of_natDegree_lt_four t
    (Nat.lt_succ_of_le (natDegree_inhomogeneousAnnihilator_le t b₀ b₁ b₂ b)),
    inhomogeneousAnnihilator_coeff_zero, inhomogeneousAnnihilator_coeff_one,
    inhomogeneousAnnihilator_coeff_two, inhomogeneousAnnihilator_coeff_three]
  simp only [eval_mul, eval_sub, eval_neg, eval_scalePoly, Pi.zero_apply]
  apply mul_left_cancel₀ he
  linear_combination b.eval ((t ^ (2 * n) : Rˣ) : R) * h2 -
    b.eval ((t ^ (2 * (n + 1)) : Rˣ) : R) * h1

end Operator

section Algebra

/-- In a monoid with well-founded divisibility, a common power of a non-unit `x` can be split
off an element `c₁ ≠ 0` and a second element `c₀` so that `x` does not divide both of the
cofactors. -/
theorem exists_pow_mul_not_dvd {A : Type*} [CommMonoidWithZero A] [WfDvdMonoid A] {x : A}
    (hx : ¬IsUnit x) {c₁ : A} (hc₁ : c₁ ≠ 0) (c₀ : A) :
    ∃ (k : ℕ) (g₁ g₀ : A), c₁ = x ^ k * g₁ ∧ c₀ = x ^ k * g₀ ∧ ¬(x ∣ g₁ ∧ x ∣ g₀) := by
  obtain ⟨n, a, hna, rfl⟩ := WfDvdMonoid.max_power_factor' hc₁ hx
  clear hc₁
  induction n generalizing c₀ with
  | zero => exact ⟨0, a, c₀, by rw [pow_zero], by rw [pow_zero, one_mul], fun h => hna h.1⟩
  | succ n ih =>
    by_cases hc : x ∣ c₀
    · obtain ⟨c, rfl⟩ := hc
      obtain ⟨k, g₁, g₀, h1, h2, h3⟩ := ih c
      exact ⟨k + 1, g₁, g₀, by rw [pow_succ', mul_assoc, h1, pow_succ', mul_assoc],
        by rw [h2, pow_succ', mul_assoc], h3⟩
    · exact ⟨0, x ^ (n + 1) * a, c₀, by rw [pow_zero, one_mul], by rw [pow_zero, one_mul],
        fun h => hc h.2⟩

/-- Over a unique factorisation domain, a binary quadratic form `a₂ x² - a₁ x y + a₀ y²` with
`a₂ ≠ 0` whose discriminant `a₁² - 4 a₂ a₀` is not a square has no zero besides `(0, 0)`. -/
theorem eq_zero_of_quadratic_form_eq_zero {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {a₂ a₁ a₀ g₀ g₁ : A} (ha₂ : a₂ ≠ 0)
    (hdisc : ¬IsSquare (a₁ ^ 2 - 4 * a₂ * a₀))
    (h : a₂ * g₀ ^ 2 - a₁ * g₀ * g₁ + a₀ * g₁ ^ 2 = 0) : g₁ = 0 ∧ g₀ = 0 := by
  have hg₁ : g₁ = 0 := by
    by_contra hg₁
    have h1 : (2 * a₂ * g₀ - a₁ * g₁) ^ 2 = (a₁ ^ 2 - 4 * a₂ * a₀) * g₁ ^ 2 := by
      linear_combination 4 * a₂ * h
    obtain ⟨w, hw⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp
      (Dvd.intro_left _ h1.symm)
    refine hdisc ⟨w, mul_right_cancel₀ (pow_ne_zero 2 hg₁) ?_⟩
    rw [← h1, hw]
    ring
  refine ⟨hg₁, ?_⟩
  rw [hg₁] at h
  simpa [ha₂] using h

end Algebra

section Specialization

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A ring homomorphism `φ` that sends `t` to a square root of `1` does not see the substitution
of `t² M` for `M`. -/
theorem map_scalePoly (t : Rˣ) (φ : R →+* S) (hφ : φ t * φ t = 1) (p : R[X]) :
    (scalePoly t p).map φ = p.map φ := by
  rw [scalePoly_eq_comp, map_comp, Polynomial.map_mul, map_C, map_X, Units.val_pow_eq_pow_val,
    map_pow, sq, hφ, C_1, one_mul, comp_X]

/-- A ring homomorphism `φ` that sends `t` to a square root of `1` sends the operator
`inhomogeneousAnnihilator t b₀ b₁ b₂ b` to `b (L - 1) (b₂ L² + b₁ L + b₀)`. -/
theorem map_inhomogeneousAnnihilator (t : Rˣ) (φ : R →+* S) (hφ : φ t * φ t = 1)
    (b₀ b₁ b₂ b : R[X]) :
    (inhomogeneousAnnihilator t b₀ b₁ b₂ b).map (mapRingHom φ) =
      C (b.map φ) * ((X - 1) * (C (b₂.map φ) * X ^ 2 + C (b₁.map φ) * X + C (b₀.map φ))) := by
  simp only [inhomogeneousAnnihilator, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    map_C, map_X, coe_mapRingHom, Polynomial.map_sub, Polynomial.map_neg, map_scalePoly t φ hφ,
    C_mul, C_sub, C_neg]
  ring

/-- If the kernel of `φ` consists of multiples of `x`, a polynomial whose coefficients are killed
by `φ` is a multiple of `x`. -/
theorem C_dvd_of_map_eq_zero {φ : R →+* S} {x : R} (hker : ∀ r : R, φ r = 0 → x ∣ r) {p : R[X]}
    (hp : p.map φ = 0) : C x ∣ p := by
  refine (C_dvd_iff_dvd_coeff _ _).mpr fun j => hker _ ?_
  rw [← coeff_map, hp, coeff_zero]

variable [IsDomain R] [UniqueFactorizationMonoid R] [IsDomain S] [UniqueFactorizationMonoid S]

/-- Let `φ` send `t` to a square root of `1`, with a kernel consisting of multiples of a
non-unit `x`. If the twisted quadratic form `b₂ c₀ σ(c₀) - b₁ c₀ σ(c₁) + b₀ c₁ σ(c₁)` vanishes,
where `σ` substitutes `t² M` for `M`, while the image of `b₂` under `φ` is not zero and the
discriminant `b₁² - 4 b₂ b₀` of the images is not a square, then `c₁ = 0`. -/
theorem eq_zero_of_twisted_quadratic_form (t : Rˣ) (φ : R →+* S) (hφ : φ t * φ t = 1) {x : R}
    (hx : ¬IsUnit x) (hker : ∀ r : R, φ r = 0 → x ∣ r) {b₀ b₁ b₂ c₁ c₀ : R[X]}
    (hb₂ : b₂.map φ ≠ 0) (hdisc : ¬IsSquare ((b₁.map φ) ^ 2 - 4 * b₂.map φ * b₀.map φ))
    (h : b₂ * c₀ * scalePoly t c₀ - b₁ * c₀ * scalePoly t c₁ + b₀ * c₁ * scalePoly t c₁ = 0) :
    c₁ = 0 := by
  by_contra hc₁
  obtain ⟨k, g₁, g₀, rfl, rfl, hg⟩ :=
    exists_pow_mul_not_dvd (fun hu => hx (isUnit_C.mp hu) : ¬IsUnit (C x)) hc₁ c₀
  have hx0 : C x ^ k ≠ 0 := left_ne_zero_of_mul hc₁
  have h1 : b₂ * g₀ * scalePoly t g₀ - b₁ * g₀ * scalePoly t g₁ + b₀ * g₁ * scalePoly t g₁ =
      0 := by
    apply mul_left_cancel₀ (mul_ne_zero hx0 hx0)
    rw [mul_zero, ← h]
    simp only [map_mul, map_pow, scalePoly_C]
    ring
  have h2 := congrArg (Polynomial.map φ) h1
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, map_scalePoly t φ hφ,
    Polynomial.map_zero] at h2
  obtain ⟨h3, h4⟩ := eq_zero_of_quadratic_form_eq_zero hb₂ hdisc
    (g₀ := g₀.map φ) (g₁ := g₁.map φ) (by linear_combination h2)
  exact hg ⟨C_dvd_of_map_eq_zero hker h3, C_dvd_of_map_eq_zero hker h4⟩

/-- Let `φ` send `t` to a square root of `1`, with a kernel consisting of multiples of a
non-unit `x`. Let `f` satisfy the inhomogeneous recurrence
`e (b₂(M) f(n + 2) + b₁(M) f(n + 1) + b₀(M) f(n)) = b(M)` at `M = t ^ (2 * n)`, where the image of
`b₂` under `φ` is not zero and the discriminant `b₁² - 4 b₂ b₀` of the images is not a square,
and let `f` satisfy no relation `c(M) f(n) = d(M)` with `c ≠ 0`. Then `f` satisfies no
inhomogeneous recurrence `c₁(M) f(n + 1) + c₀(M) f(n) = d(M)` of order one other than
`c₁ = c₀ = 0`. -/
theorem eq_zero_of_inhomogeneous_firstOrder (t : Rˣ) (φ : R →+* S) (hφ : φ t * φ t = 1) {x : R}
    (hx : ¬IsUnit x) (hker : ∀ r : R, φ r = 0 → x ∣ r) (f : ℤ → R) (b₀ b₁ b₂ b : R[X]) (e : R)
    (he : e ≠ 0)
    (hrec : ∀ n : ℤ, e * (b₂.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + 2) +
        b₁.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + 1) + b₀.eval ((t ^ (2 * n) : Rˣ) : R) * f n) =
      b.eval ((t ^ (2 * n) : Rˣ) : R))
    (hb₂ : b₂.map φ ≠ 0) (hdisc : ¬IsSquare ((b₁.map φ) ^ 2 - 4 * b₂.map φ * b₀.map φ))
    (hrat : ∀ (c d : R[X]) (n₀ : ℤ),
      (∀ n : ℤ, n₀ ≤ n → c.eval ((t ^ (2 * n) : Rˣ) : R) * f n =
        d.eval ((t ^ (2 * n) : Rˣ) : R)) → c = 0)
    {c₁ c₀ d : R[X]}
    (h : ∀ n : ℤ, c₁.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + 1) +
        c₀.eval ((t ^ (2 * n) : Rˣ) : R) * f n = d.eval ((t ^ (2 * n) : Rˣ) : R)) :
    c₁ = 0 ∧ c₀ = 0 := by
  have hc₁ : c₁ = 0 := by
    refine eq_zero_of_twisted_quadratic_form t φ hφ hx hker hb₂ hdisc (b₀ := b₀) (b₁ := b₁)
      (c₀ := c₀) ?_
    have h1 := hrat
      (C e * (b₂ * c₀ * scalePoly t c₀ - b₁ * c₀ * scalePoly t c₁ + b₀ * c₁ * scalePoly t c₁))
      (b * c₁ * scalePoly t c₁ -
        C e * (b₂ * (c₁ * scalePoly t d - scalePoly t c₀ * d) + b₁ * scalePoly t c₁ * d)) 0
      (fun n _ => ?_)
    · exact (mul_eq_zero.mp h1).resolve_left (C_ne_zero.mpr he)
    · have h1 := h n
      have h2 := h (n + 1)
      have h3 := hrec n
      rw [show n + 1 + 1 = n + 2 by ring] at h2
      simp only [eval_mul, eval_sub, eval_add, eval_C, eval_scalePoly]
      linear_combination e * (b₂.eval ((t ^ (2 * n) : Rˣ) : R) *
          c₀.eval ((t ^ (2 * (n + 1)) : Rˣ) : R) - b₁.eval ((t ^ (2 * n) : Rˣ) : R) *
          c₁.eval ((t ^ (2 * (n + 1)) : Rˣ) : R)) * h1 -
        e * b₂.eval ((t ^ (2 * n) : Rˣ) : R) * c₁.eval ((t ^ (2 * n) : Rˣ) : R) * h2 +
        c₁.eval ((t ^ (2 * n) : Rˣ) : R) * c₁.eval ((t ^ (2 * (n + 1)) : Rˣ) : R) * h3
  refine ⟨hc₁, hrat c₀ d 0 fun n _ => ?_⟩
  have h1 := h n
  rw [hc₁, eval_zero, zero_mul, zero_add] at h1
  exact h1

/-- Under the hypotheses of `eq_zero_of_inhomogeneous_firstOrder`, and if moreover the image of
`b` under `φ` is not zero, no nonzero operator `γ₂(M) L² + γ₁(M) L + γ₀(M)` of order at most two
annihilates `f`. -/
theorem eq_zero_of_polyOp_mem_of_inhomogeneous (t : Rˣ) (φ : R →+* S) (hφ : φ t * φ t = 1) {x : R}
    (hx : ¬IsUnit x) (hker : ∀ r : R, φ r = 0 → x ∣ r) (f : ℤ → R) (b₀ b₁ b₂ b : R[X]) (e : R)
    (he : e ≠ 0)
    (hrec : ∀ n : ℤ, e * (b₂.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + 2) +
        b₁.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + 1) + b₀.eval ((t ^ (2 * n) : Rˣ) : R) * f n) =
      b.eval ((t ^ (2 * n) : Rˣ) : R))
    (hb : b.map φ ≠ 0) (hb₂ : b₂.map φ ≠ 0)
    (hdisc : ¬IsSquare ((b₁.map φ) ^ 2 - 4 * b₂.map φ * b₀.map φ))
    (hrat : ∀ (c d : R[X]) (n₀ : ℤ),
      (∀ n : ℤ, n₀ ≤ n → c.eval ((t ^ (2 * n) : Rˣ) : R) * f n =
        d.eval ((t ^ (2 * n) : Rˣ) : R)) → c = 0)
    {γ : R[X][X]} (hdeg : γ.natDegree < 3) (hγ : polyOp t γ ∈ recurrenceIdeal t f) : γ = 0 := by
  have hb0 : b ≠ 0 := fun h => hb (by rw [h, Polynomial.map_zero])
  have hb₂0 : b₂ ≠ 0 := fun h => hb₂ (by rw [h, Polynomial.map_zero])
  have hC : (C e : R[X]) ≠ 0 := C_ne_zero.mpr he
  have hγ' : ∀ n : ℤ, (γ.coeff 0).eval ((t ^ (2 * n) : Rˣ) : R) * f n +
      (γ.coeff 1).eval ((t ^ (2 * n) : Rˣ) : R) * f (n + 1) +
      (γ.coeff 2).eval ((t ^ (2 * n) : Rˣ) : R) * f (n + 2) = 0 := by
    intro n
    have h1 := congrFun ((mem_recurrenceIdeal t f _).mp hγ) n
    rw [torusAction_polyOp_of_natDegree_lt_four t (hdeg.trans (Nat.lt_succ_self 3)),
      coeff_eq_zero_of_natDegree_lt hdeg, eval_zero, zero_mul, add_zero] at h1
    exact h1
  have hrel : ∀ n : ℤ,
      (C e * (γ.coeff 2 * b₁ - b₂ * γ.coeff 1)).eval ((t ^ (2 * n) : Rˣ) : R) * f (n + 1) +
        (C e * (γ.coeff 2 * b₀ - b₂ * γ.coeff 0)).eval ((t ^ (2 * n) : Rˣ) : R) * f n =
      (γ.coeff 2 * b).eval ((t ^ (2 * n) : Rˣ) : R) := by
    intro n
    simp only [eval_mul, eval_sub, eval_C]
    linear_combination (γ.coeff 2).eval ((t ^ (2 * n) : Rˣ) : R) * hrec n -
      e * b₂.eval ((t ^ (2 * n) : Rˣ) : R) * hγ' n
  obtain ⟨h1, h0⟩ := eq_zero_of_inhomogeneous_firstOrder t φ hφ hx hker f b₀ b₁ b₂ b e he hrec
    hb₂ hdisc hrat hrel
  have h2 : γ.coeff 2 = 0 := by
    refine (mul_eq_zero.mp (hrat (γ.coeff 2 * b) 0 0 fun n _ => ?_)).resolve_right hb0
    have h3 := hrel n
    rw [h1, h0, eval_zero, zero_mul, zero_mul, add_zero] at h3
    rw [← h3, zero_mul, eval_zero]
  have h1' := (mul_eq_zero.mp h1).resolve_left hC
  have h0' := (mul_eq_zero.mp h0).resolve_left hC
  rw [h2, zero_mul, zero_sub, neg_eq_zero] at h1' h0'
  have h1'' : γ.coeff 1 = 0 := (mul_eq_zero.mp h1').resolve_left hb₂0
  have h0'' : γ.coeff 0 = 0 := (mul_eq_zero.mp h0').resolve_left hb₂0
  refine Polynomial.ext fun j => ?_
  rw [coeff_zero]
  by_cases hj : j < 3
  · interval_cases j <;> assumption
  · exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (not_lt.mp hj))

/-- **Minimal order three from an inhomogeneous recurrence of order two.** Let `φ` be a ring
homomorphism from a unique factorisation domain `R` with a unit `t` to a unique factorisation
domain that sends `t` to a square root of `1` and whose kernel consists of multiples of a
non-unit `x`. Let `f : ℤ → R` satisfy the inhomogeneous recurrence
`e (b₂(M) f(n + 2) + b₁(M) f(n + 1) + b₀(M) f(n)) = b(M)` at `M = t ^ (2 * n)` with a constant
`e ≠ 0`, where the images of `b` and `b₂` under `φ` are not zero and the discriminant
`b₁² - 4 b₂ b₀` of the images is not a square, and let `f` satisfy no relation
`c(M) f(n) = d(M)` for large `n` with `c ≠ 0`. Then `f` has a recurrence polynomial whose image
under `φ` is `M`-essentially equal to `(L - 1) (b₂ L² + b₁ L + b₀)`. -/
theorem exists_isRecurrencePolynomial_of_inhomogeneous_of_ringHom (t : Rˣ) (φ : R →+* S)
    (hφ : φ t * φ t = 1) {x : R} (hx : ¬IsUnit x) (hker : ∀ r : R, φ r = 0 → x ∣ r) (f : ℤ → R)
    (b₀ b₁ b₂ b : R[X]) (e : R) (he : e ≠ 0)
    (hrec : ∀ n : ℤ, e * (b₂.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + 2) +
        b₁.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + 1) + b₀.eval ((t ^ (2 * n) : Rˣ) : R) * f n) =
      b.eval ((t ^ (2 * n) : Rˣ) : R))
    (hb : b.map φ ≠ 0) (hb₂ : b₂.map φ ≠ 0)
    (hdisc : ¬IsSquare ((b₁.map φ) ^ 2 - 4 * b₂.map φ * b₀.map φ))
    (hrat : ∀ (c d : R[X]) (n₀ : ℤ),
      (∀ n : ℤ, n₀ ≤ n → c.eval ((t ^ (2 * n) : Rˣ) : R) * f n =
        d.eval ((t ^ (2 * n) : Rˣ) : R)) → c = 0) :
    ∃ β : R[X][X], IsRecurrencePolynomial t f β ∧
      IsMEssentiallyEqual (β.map (mapRingHom φ))
        ((X - 1) * (C (b₂.map φ) * X ^ 2 + C (b₁.map φ) * X + C (b₀.map φ))) := by
  have hb0 : b ≠ 0 := fun h => hb (by rw [h, Polynomial.map_zero])
  have hb₀0 : b₀ ≠ 0 := by
    rintro rfl
    exact hdisc ⟨b₁.map φ, by rw [Polynomial.map_zero, mul_zero, sub_zero, sq]⟩
  have hmem : polyOp t (inhomogeneousAnnihilator t b₀ b₁ b₂ b) ∈ recurrenceIdeal t f :=
    polyOp_inhomogeneousAnnihilator_mem t f b₀ b₁ b₂ b he hrec
  have h0 : (inhomogeneousAnnihilator t b₀ b₁ b₂ b).coeff 0 ≠ 0 := by
    rw [inhomogeneousAnnihilator_coeff_zero, neg_ne_zero]
    exact mul_ne_zero ((EmbeddingLike.map_ne_zero_iff (f := scalePoly t)).mpr hb0) hb₀0
  have hgen₀ := span_ofPolynomial_eq_map t (recurrenceIdeal t f) hmem h0 fun γ hγ hdeg hγI =>
    hγ (eq_zero_of_polyOp_mem_of_inhomogeneous t φ hφ hx hker f b₀ b₁ b₂ b e he hrec hb hb₂ hdisc
      hrat (hdeg.trans_le (natDegree_inhomogeneousAnnihilator_le t b₀ b₁ b₂ b)) hγI)
  have hI : recurrenceIdeal t f ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hmem
    have h1 := ofTorus_polyOp t (inhomogeneousAnnihilator t b₀ b₁ b₂ b)
    rw [hmem, map_zero] at h1
    rw [(ofPolynomial_eq_zero_iff t _).mp h1.symm, coeff_zero] at h0
    exact h0 rfl
  obtain ⟨α, hprim, hα0, hgen⟩ := exists_primitive_generator t (recurrenceIdeal t f) hI
  have hα : IsRecurrencePolynomial t f α :=
    (isRecurrencePolynomial_iff_generatesRecurrence t f α).mpr
      ⟨(generatesRecurrence_iff_span_ofPolynomial t f α).mpr hgen, hprim, fun β hβ =>
        natDegree_le_of_span_eq t hα0
          (hgen.trans ((generatesRecurrence_iff_span_ofPolynomial t f β).mp hβ).symm)⟩
  refine ⟨α, hα, ?_⟩
  obtain ⟨c, -, hc⟩ := exists_coeff_eq_mul_of_span_eq t hα0 h0 (hgen.trans hgen₀.symm)
  have key : C (α.coeff 3) * inhomogeneousAnnihilator t b₀ b₁ b₂ b =
      C ((inhomogeneousAnnihilator t b₀ b₁ b₂ b).coeff 3) * α := by
    refine Polynomial.ext fun j => ?_
    rw [coeff_C_mul, coeff_C_mul]
    apply IsFractionRing.injective R[X] (ScaledField R t)
    rw [map_mul, map_mul, hc j, hc 3]
    ring
  have key' := congrArg (Polynomial.map (mapRingHom φ)) key
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, coe_mapRingHom,
    map_inhomogeneousAnnihilator t φ hφ, inhomogeneousAnnihilator_coeff_three, Polynomial.map_mul,
    map_scalePoly t φ hφ] at key'
  have hl : b.map φ * b₂.map φ ≠ 0 := mul_ne_zero hb hb₂
  have ha : (α.coeff 3).map φ ≠ 0 := by
    intro h
    rw [h, C_0, zero_mul] at key'
    have h1 : α.map (mapRingHom φ) = 0 :=
      (mul_eq_zero.mp key'.symm).resolve_left (C_ne_zero.mpr hl)
    have h2 : C (C x) ∣ α :=
      (C_dvd_iff_dvd_coeff _ _).mpr fun j => C_dvd_of_map_eq_zero hker (by
        rw [← coe_mapRingHom, ← coeff_map, h1, coeff_zero])
    exact hx (isUnit_C.mp (hprim _ h2))
  refine ⟨b.map φ * b₂.map φ, (α.coeff 3).map φ * b.map φ, hl, mul_ne_zero ha hb, ?_⟩
  rw [← key', C_mul]
  ring

end Specialization

section Laurent

/-- A complex Laurent polynomial vanishing at `t = -1` is divisible by `t + 1`. -/
theorem T_add_one_dvd_of_eval₂_eq_zero {r : ℂ[T;T⁻¹]}
    (hr : LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1) r = 0) :
    (LaurentPolynomial.T 1 + 1 : ℂ[T;T⁻¹]) ∣ r := by
  obtain ⟨n, q, hq⟩ := r.exists_T_pow
  have h1 : q.IsRoot (-1) := by
    have h2 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1)) hq
    rw [LaurentPolynomial.eval₂_toLaurent, map_mul, hr, zero_mul] at h2
    simpa [Polynomial.IsRoot, Polynomial.eval₂_id] using h2
  obtain ⟨q', rfl⟩ := dvd_iff_isRoot.mpr h1
  have h3 : (LaurentPolynomial.T 1 + 1 : ℂ[T;T⁻¹]) ∣ r * LaurentPolynomial.T n := by
    rw [← hq, map_mul]
    refine Dvd.intro _ (congrArg (· * toLaurent q') ?_)
    simp
  exact (LaurentPolynomial.isUnit_T (n : ℤ)).dvd_mul_right.mp h3

/-- `t + 1` is not a unit of the complex Laurent polynomials in `t`. -/
theorem not_isUnit_T_add_one : ¬IsUnit (LaurentPolynomial.T 1 + 1 : ℂ[T;T⁻¹]) := by
  intro h
  have h1 := h.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1))
  simp at h1

/-- **Minimal order three from an inhomogeneous recurrence of order two.** Let `f` be a function
with values in the complex Laurent polynomials in `t` that satisfies the inhomogeneous
recurrence `e (b₂(M) f(n + 2) + b₁(M) f(n + 1) + b₀(M) f(n)) = b(M)` at `M = t ^ (2 * n)` with a
constant `e ≠ 0`, where at `t = -1` the polynomials `b` and `b₂` are not zero and the
discriminant `b₁² - 4 b₂ b₀` is not a square, and that satisfies no relation `c(M) f(n) = d(M)`
for large `n` with `c ≠ 0`. Then `f` has a recurrence polynomial which at `t = -1` is
`M`-essentially equal to `(L - 1) (b₂ L² + b₁ L + b₀)`. -/
theorem exists_isRecurrencePolynomial_of_inhomogeneous (t : ℂ[T;T⁻¹]ˣ)
    (ht : (t : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1) (f : ℤ → ℂ[T;T⁻¹])
    (b₀ b₁ b₂ b : Polynomial ℂ[T;T⁻¹]) (e : ℂ[T;T⁻¹]) (he : e ≠ 0)
    (hrec : ∀ n : ℤ, e * (b₂.eval ((t ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) * f (n + 2) +
        b₁.eval ((t ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) * f (n + 1) +
        b₀.eval ((t ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) * f n) =
      b.eval ((t ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]))
    (hb : b.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1)) ≠ 0)
    (hb₂ : b₂.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1)) ≠ 0)
    (hdisc : ¬IsSquare ((b₁.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1))) ^ 2 -
      4 * b₂.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1)) *
        b₀.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1))))
    (hrat : ∀ (c d : Polynomial ℂ[T;T⁻¹]) (n₀ : ℤ),
      (∀ n : ℤ, n₀ ≤ n → c.eval ((t ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) * f n =
        d.eval ((t ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) → c = 0) :
    ∃ β : Polynomial (Polynomial ℂ[T;T⁻¹]), IsRecurrencePolynomial t f β ∧
      IsMEssentiallyEqual
        (β.map (Polynomial.mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1))))
        ((Polynomial.X - 1) *
          (Polynomial.C (b₂.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1))) * Polynomial.X ^ 2 +
            Polynomial.C (b₁.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1))) * Polynomial.X +
            Polynomial.C (b₀.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1))))) := by
  have : UniqueFactorizationMonoid ℂ[T;T⁻¹] :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (X : ℂ[X])) _
  refine exists_isRecurrencePolynomial_of_inhomogeneous_of_ringHom t _ ?_ not_isUnit_T_add_one
    (fun r => T_add_one_dvd_of_eval₂_eq_zero) f b₀ b₁ b₂ b e he hrec hb hb₂ hdisc hrat
  rw [ht, LaurentPolynomial.eval₂_T]
  simp

end Laurent

end QHolonomic
