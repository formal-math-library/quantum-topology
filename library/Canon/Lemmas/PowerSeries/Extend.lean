import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Extending a ring homomorphism into a power series ring to power series

A ring homomorphism `θ : A →+* B⟦X⟧` extends to `A⟦X⟧ →+* B⟦X⟧`, sending `∑ aₙ Xⁿ` to
`∑ θ(aₙ) Xⁿ`; the coefficient of `X^N` of the image is the finite sum of the coefficients of
`X^m` in `θ (aₙ)` over `n + m = N`.
-/

open Finset

namespace PowerSeries

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The image of `∑ aₙ Xⁿ` under the extension of `θ : A →+* B⟦X⟧`, as a plain function. -/
noncomputable def extendFun (θ : A →+* PowerSeries B) (φ : PowerSeries A) : PowerSeries B :=
  PowerSeries.mk fun N => ∑ p ∈ antidiagonal N, coeff p.2 (θ (coeff p.1 φ))

theorem coeff_extendFun (θ : A →+* PowerSeries B) (φ : PowerSeries A) (N : ℕ) :
    coeff N (extendFun θ φ) = ∑ p ∈ antidiagonal N, coeff p.2 (θ (coeff p.1 φ)) := by
  simp [extendFun]

theorem extendFun_mul (θ : A →+* PowerSeries B) (φ ψ : PowerSeries A) :
    extendFun θ (φ * ψ) = extendFun θ φ * extendFun θ ψ := by
  ext N
  simp only [coeff_extendFun, coeff_mul, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun x => ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2), (x.2.1.2, x.2.2.2), (x.2.1.1, x.2.2.1)⟩)
    (fun x => ⟨(x.2.2.1 + x.2.1.1, x.2.2.2 + x.2.1.2), (x.2.2.1, x.2.1.1), (x.2.2.2, x.2.1.2)⟩)
  · rintro ⟨⟨n, m⟩, ⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨by omega, trivial, trivial⟩
  · rintro ⟨⟨p, q⟩, ⟨b, d⟩, ⟨a, c⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨by omega, trivial, trivial⟩
  · rintro ⟨⟨n, m⟩, ⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h2 h3
    rfl
  · rintro ⟨⟨p, q⟩, ⟨b, d⟩, ⟨a, c⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h2 h3
    rfl
  · rintro ⟨⟨n, m⟩, ⟨a, b⟩, ⟨c, d⟩⟩ h
    rfl

/-- The extension of a ring homomorphism `θ : A →+* B⟦X⟧` to `A⟦X⟧ →+* B⟦X⟧`: the series
`∑ aₙ Xⁿ` goes to `∑ θ(aₙ) Xⁿ`. -/
noncomputable def extend (θ : A →+* PowerSeries B) : PowerSeries A →+* PowerSeries B where
  toFun := extendFun θ
  map_one' := by
    ext N
    rw [coeff_extendFun]
    rw [Finset.sum_eq_single (0, N)]
    · simp
    · rintro ⟨n, m⟩ h hne
      have hn : n ≠ 0 := by
        rintro rfl
        simp only [mem_antidiagonal, zero_add] at h
        exact hne (by rw [h])
      simp [coeff_one, hn]
    · intro h
      simp at h
  map_mul' := extendFun_mul θ
  map_zero' := by
    ext N
    simp [coeff_extendFun]
  map_add' φ ψ := by
    ext N
    simp [coeff_extendFun, Finset.sum_add_distrib]

theorem coeff_extend (θ : A →+* PowerSeries B) (φ : PowerSeries A) (N : ℕ) :
    coeff N (extend θ φ) = ∑ p ∈ antidiagonal N, coeff p.2 (θ (coeff p.1 φ)) :=
  coeff_extendFun θ φ N

/-- On constant series the extension is the given homomorphism. -/
@[simp]
theorem extend_C (θ : A →+* PowerSeries B) (a : A) : extend θ (C a) = θ a := by
  ext N
  rw [coeff_extend, Finset.sum_eq_single (0, N)]
  · simp
  · rintro ⟨n, m⟩ h hne
    have hn : n ≠ 0 := by
      rintro rfl
      simp only [mem_antidiagonal, zero_add] at h
      exact hne (by rw [h])
    simp [coeff_C, hn]
  · intro h
    simp at h

/-- The extension fixes the variable. -/
@[simp]
theorem extend_X (θ : A →+* PowerSeries B) : extend θ (X : PowerSeries A) = X := by
  ext N
  rw [coeff_extend]
  rcases N with _ | N
  · simp [coeff_X]
  · rw [Finset.sum_eq_single (1, N)]
    · simp [coeff_X, coeff_one]
    · rintro ⟨n, m⟩ h hne
      have hn : n ≠ 1 := by
        rintro rfl
        simp only [mem_antidiagonal] at h
        exact hne (by congr 1; omega)
      simp [coeff_X, hn]
    · intro h
      exact absurd (by simp [mem_antidiagonal]; omega) h

/-- The image of a series whose coefficients commute with `d` commutes with the image of `d`. -/
theorem extend_commute (θ : A →+* PowerSeries B) {φ : PowerSeries A} {d : A}
    (h : ∀ n, d * coeff n φ = coeff n φ * d) : Commute (extend θ φ) (θ d) := by
  rw [← extend_C θ d]
  refine Commute.map ?_ (extend θ)
  ext n
  simp [coeff_mul_C, coeff_C_mul, h n]

end PowerSeries
