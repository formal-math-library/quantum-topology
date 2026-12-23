/-
The figure-eight sequence satisfies no inhomogeneous recurrence of order one.
-/
import Canon.Lemmas.QHolonomic.FigureEightJones
import Canon.Lemmas.QHolonomic.FigureEightDegree

/-!
# No recurrence of order one for the figure-eight sequence

The discriminant of the recurrence of order two of `QHolonomic.figureEightSeq` at `t = -1` is not a
square and the sequence is not rational in `M = t ^ (2 n)`, so it satisfies no inhomogeneous
recurrence of order one with coefficients polynomial or Laurent polynomial in `-M`.

* `QHolonomic.figureEightSeq_eq_zero_of_firstOrder`
* `QHolonomic.figureEightSeq_eq_zero_of_laurent_firstOrder`
-/

open Polynomial
open scoped LaurentPolynomial

namespace QHolonomic

/-- The figure-eight sequence satisfies no inhomogeneous recurrence of order one. -/
theorem figureEightSeq_eq_zero_of_firstOrder (t : ℂ[T;T⁻¹]ˣ)
    (ht : (t : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1) {c₁ c₀ d : Polynomial ℂ[T;T⁻¹]}
    (h : ∀ n : ℤ, c₁.eval ((t ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) * figureEightSeq t (n + 1) +
      c₀.eval ((t ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) * figureEightSeq t n =
      d.eval ((t ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) :
    c₁ = 0 ∧ c₀ = 0 ∧ d = 0 := by
  have : UniqueFactorizationMonoid ℂ[T;T⁻¹] :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (X : ℂ[X])) _
  obtain ⟨u, hu⟩ : ∃ u : ℂ[T;T⁻¹], (t : ℂ[T;T⁻¹]) = u := ⟨_, rfl⟩
  have hφ : (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1) : ℂ[T;T⁻¹] →+* ℂ) u = -1 := by
    rw [← hu, ht, LaurentPolynomial.eval₂_T]
    simp
  have he : u ^ 4 - 1 ≠ 0 := by
    intro h
    have h1 : t ^ (4 : ℤ) = 1 := by
      apply Units.ext
      rw [zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_one, hu]
      exact sub_eq_zero.mp h
    have := laurent_zpow_eq_one t ht h1
    omega
  have hX2 : (X ^ 2 - 1 : ℂ[X]) ≠ 0 := fun h => by simpa using congrArg (eval 0) h
  have hX4 : (X ^ 4 - 1 : ℂ[X]) ≠ 0 := fun h => by simpa using congrArg (eval 0) h
  obtain ⟨h1, h0⟩ := eq_zero_of_inhomogeneous_firstOrder t
    (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1)) (by rw [hu, hφ]; norm_num)
    not_isUnit_T_add_one (fun r => T_add_one_dvd_of_eval₂_eq_zero) (figureEightSeq t)
    ((C (u ^ 4) * X ^ 2 - 1) * C (u ^ 8) * X ^ 4 * (C (u ^ 12) * X ^ 4 - 1))
    (-((C (u ^ 4) * X ^ 2 - 1) * C (u ^ 2) *
      ((C (u ^ 4) * X ^ 4 - 1) * (C (u ^ 8) * X ^ 4 - 1) * (C (u ^ 12) * X ^ 4 - 1) -
        C (u ^ 4) * X ^ 2 * (C (u ^ 16) * X ^ 8 - 1))))
    ((C (u ^ 4) * X ^ 2 - 1) * C (u ^ 12) * X ^ 4 * (C (u ^ 4) * X ^ 4 - 1))
    (C (u ^ 6) * X * (C (u ^ 4) * X ^ 4 - 1) * (C (u ^ 8) * X ^ 4 - 1) * (C (u ^ 12) * X ^ 4 - 1))
    (u ^ 4 - 1) he
    (fun n => by
      have h := figureEightSeq_recurrence t n
      rw [hu] at h
      simp only [eval_mul, eval_sub, eval_neg, eval_pow, eval_C, eval_X, eval_one]
      exact h)
    (by
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, Polynomial.map_one, map_pow, hφ]
      norm_num
      exact ⟨hX2, hX4⟩)
    (by
      convert not_isSquare_figureEight_discriminant using 3
      all_goals
        simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_pow,
          Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, map_pow, hφ]
        norm_num
        ring)
    (figureEightSeq_not_rational t ht) h
  refine ⟨h1, h0, Polynomial.eq_zero_of_infinite_isRoot d ?_⟩
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => ((t ^ (2 * (k : ℤ)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) (fun a b hab => ?_) fun k => ?_
  · have h2 : t ^ (2 * (a : ℤ) - 2 * (b : ℤ)) = 1 := by
      rw [zpow_sub, Units.ext hab, mul_inv_cancel]
    have := laurent_zpow_eq_one t ht h2
    omega
  · have h2 := h k
    rw [h1, h0, eval_zero, zero_mul, zero_mul, add_zero] at h2
    exact h2.symm

/-- The figure-eight sequence satisfies no inhomogeneous recurrence of order one with
coefficients Laurent polynomials in `-t ^ (2 n)`. -/
theorem figureEightSeq_eq_zero_of_laurent_firstOrder (t : ℂ[T;T⁻¹]ˣ)
    (ht : (t : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1) {c₁ c₀ d : ℂ[T;T⁻¹][T;T⁻¹]}
    (h : ∀ n : ℤ,
      LaurentPolynomial.eval₂ (RingHom.id _) (-t ^ (2 * n)) c₁ * figureEightSeq t (n + 1) +
      LaurentPolynomial.eval₂ (RingHom.id _) (-t ^ (2 * n)) c₀ * figureEightSeq t n =
      LaurentPolynomial.eval₂ (RingHom.id _) (-t ^ (2 * n)) d) :
    c₁ = 0 ∧ c₀ = 0 ∧ d = 0 := by
  obtain ⟨a, p, hp⟩ := c₁.exists_T_pow
  obtain ⟨b, r, hr⟩ := c₀.exists_T_pow
  obtain ⟨c, s, hs⟩ := d.exists_T_pow
  let x : Polynomial ℂ[T;T⁻¹] := -X
  have hev : ∀ (f : ℂ[T;T⁻¹][T;T⁻¹]) (N : ℕ) (P : Polynomial ℂ[T;T⁻¹]) (n : ℤ),
      P.toLaurent = f * LaurentPolynomial.T N →
      (P.comp x).eval ((t ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) =
        LaurentPolynomial.eval₂ (RingHom.id _) (-t ^ (2 * n)) f *
          (-((t ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) ^ N := by
    intro f N P n hP
    have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id _) (-t ^ (2 * n))) hP
    rw [LaurentPolynomial.eval₂_toLaurent, map_mul, LaurentPolynomial.eval₂_T_n] at h1
    rw [eval_comp, eval_neg, eval_X]
    simpa [Polynomial.eval₂_id] using h1
  obtain ⟨e1, e0, ed⟩ := figureEightSeq_eq_zero_of_firstOrder t ht
    (c₁ := p.comp x * (-X) ^ (b + c)) (c₀ := r.comp x * (-X) ^ (a + c))
    (d := s.comp x * (-X) ^ (a + b)) fun n => by
      simp only [eval_mul, eval_pow, eval_neg, eval_X, hev _ _ _ n hp, hev _ _ _ n hr,
        hev _ _ _ n hs, ← h n]
      ring
  have key : ∀ (f : ℂ[T;T⁻¹][T;T⁻¹]) (N k : ℕ) (P : Polynomial ℂ[T;T⁻¹]),
      P.toLaurent = f * LaurentPolynomial.T N → P.comp x * (-X) ^ k = 0 → f = 0 := by
    intro f N k P hP h0
    have h1 : P.comp x = 0 :=
      (mul_eq_zero.1 h0).resolve_right (pow_ne_zero _ (neg_ne_zero.2 X_ne_zero))
    have h2 : P = 0 := by
      have h3 := congrArg (fun Q => Q.comp x) h1
      simpa [x, comp_assoc] using h3
    rw [h2, map_zero] at hP
    exact (IsUnit.mul_left_eq_zero (LaurentPolynomial.isUnit_T _)).1 hP.symm
  exact ⟨key _ _ _ _ hp e1, key _ _ _ _ hr e0, key _ _ _ _ hs ed⟩

end QHolonomic
