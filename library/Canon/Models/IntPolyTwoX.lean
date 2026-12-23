import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.Basic

namespace IntPolyTwoX

open Polynomial

/-- The ideal `(2, X)` of `ℤ[X]`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
noncomputable abbrev I₀ : Ideal ℤ[X] := Ideal.span {2, X}

/-- The map `ℤ[X] → ℤ[X]`, `X ↦ 2X`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
noncomputable abbrev φ₀ : ℤ[X] →ₐ[ℤ] ℤ[X] := aeval (2 * X)

/-- The map `ℤ[X] → ℤ[X]`, `X ↦ X + 1`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
noncomputable abbrev χ₀ : ℤ[X] →ₐ[ℤ] ℤ[X] := aeval (X + 1)

/-- The map `ℤ[X] → ℤ/2`, `X ↦ 0`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
-/
noncomputable abbrev ρ₀ : ℤ[X] →+* ZMod 2 := eval₂RingHom (Int.castRingHom (ZMod 2)) 0

/-- The ring `(ℤ[X]_3)_{X+1}`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
-/
noncomputable abbrev A₃₁ : Type :=
  Localization.Away (algebraMap ℤ[X] (Localization.Away (3 : ℤ[X])) (X + 1))

/-- `X ∈ (2, X)`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
theorem X_mem_I₀ : (X : ℤ[X]) ∈ I₀ := Ideal.subset_span (by simp)

/-- `2` is a non-zero-divisor of `ℤ[X]`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
theorem two_mem_nonZeroDivisors : (2 : ℤ[X]) ∈ nonZeroDivisors ℤ[X] :=
  mem_nonZeroDivisors_of_ne_zero two_ne_zero

/-- `2·1` is a non-zero-divisor of `ℤ[X]`, for the structure map `ℤ → ℤ[X]`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
theorem two_nonZeroDivisors_rel : algebraMap ℤ ℤ[X] 2 ∈ nonZeroDivisors ℤ[X] := by
  rw [map_ofNat]
  exact two_mem_nonZeroDivisors

/-- `φ₀` fixes `2`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
theorem φ₀_two : (φ₀ : ℤ[X] →+* ℤ[X]) 2 = 2 := map_ofNat _ 2

/-- The image of `2` under `φ₀` is a non-zero-divisor.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
theorem hφ₀ : (φ₀ : ℤ[X] →+* ℤ[X]) 2 ∈ nonZeroDivisors ℤ[X] := by
  rw [φ₀_two]
  exact two_mem_nonZeroDivisors

/-- `φ₀(I₀) = (2, 2X) ⊆ (2)`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
theorem map_φ₀_le : I₀.map (φ₀ : ℤ[X] →+* ℤ[X]) ≤ Ideal.span {(φ₀ : ℤ[X] →+* ℤ[X]) 2} := by
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨y, hy, rfl⟩
  rcases hy with rfl | rfl
  · exact Ideal.subset_span rfl
  · simp only [RingHom.coe_coe, aeval_X, map_ofNat]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- `φ₀(I₀) ≤ (2·1)`, for the structure map `ℤ → ℤ[X]`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
theorem map_φ₀_le' : I₀.map φ₀ ≤ Ideal.span {algebraMap ℤ ℤ[X] 2} := by
  have h := map_φ₀_le
  rw [φ₀_two] at h
  rw [map_ofNat]
  exact h

/-- `2` does not divide `X` in `ℤ[X]`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
theorem X_not_mem_span_two : (X : ℤ[X]) ∉ Ideal.span {(2 : ℤ[X])} := by
  rw [Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  have h := congrArg (fun p : ℤ[X] => p.coeff 1) hq
  simp only [coeff_X_one] at h
  rw [show (2 : ℤ[X]) = C 2 from rfl, coeff_C_mul] at h
  omega

/-- `ρ₀` sends `3(X + 1)` to `1`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
-/
theorem ρ₀_three_mul : ρ₀ (3 * (X + 1)) = 1 := by
  simp [ρ₀]
  decide

/-- `ρ₀` kills `I₀ = (2, X)`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
-/
theorem map_ρ₀_I₀ : I₀.map ρ₀ = ⊥ := by
  rw [Ideal.map_span, Ideal.span_eq_bot]
  rintro _ ⟨y, hy, rfl⟩
  rcases hy with rfl | rfl
  · simp only [ρ₀, map_ofNat]
    decide
  · simp [ρ₀]

end IntPolyTwoX
