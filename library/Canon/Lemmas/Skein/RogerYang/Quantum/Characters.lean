/-
The characters at `q ^ (1/2) = 1` of the coefficients of the classical limit.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Data.Complex.Basic

/-!
# Characters at `q ^ (1/2) = 1`

The classical limit of the skein algebra of arcs and links reads Laurent polynomials in
`q ^ (1/2)` at `1` and power series in `h` at `0`; the kernels are the multiples of a prime.

## Main results

* `Skein.RogerYang.Quantum.exists_laurentCharacter`: Laurent polynomials at `1`.
* `Skein.RogerYang.Quantum.exists_powerSeriesCharacter`: power series at `0`.
-/

open LaurentPolynomial

noncomputable section

namespace Skein.RogerYang.Quantum

/-- The Laurent polynomials form a Noetherian ring. -/
theorem isNoetherianRing_laurentPolynomial : IsNoetherianRing ℂ[T;T⁻¹] :=
  IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℂ)) _ inferInstance

/-- **Laurent polynomials at `1`.**  There is a character taking `T` to `1`, its kernel is the
multiples of the irreducible `T - 1`. -/
theorem exists_laurentCharacter : ∃ ε : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ, ε (T 1) = 1 ∧
    Irreducible (T 1 - 1 : ℂ[T;T⁻¹]) ∧
    ∀ c, ∃ d, c = algebraMap ℂ ℂ[T;T⁻¹] (ε c) + (T 1 - 1) * d := by
  let e : ℂ[T;T⁻¹] →+* ℂ := eval₂ (RingHom.id ℂ) 1
  have heC : ∀ z, e (C z) = z := fun z => eval₂_C _ _ z
  have heT : ∀ n, e (T n) = 1 := fun n => by simp [e]
  have hpoly : ∀ p : Polynomial ℂ,
      (T 1 - 1 : ℂ[T;T⁻¹]) ∣ Polynomial.toLaurent p - C (e (Polynomial.toLaurent p)) := fun p => by
    obtain ⟨q, hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℂ)) (p := p)
    refine ⟨Polynomial.toLaurent q, ?_⟩
    have h := congrArg Polynomial.toLaurent hq
    simpa [e, eval₂_toLaurent, Polynomial.eval₂_id] using h
  have hdvd : ∀ c, (T 1 - 1 : ℂ[T;T⁻¹]) ∣ c - C (e c) := fun c => by
    obtain ⟨n, p, hp⟩ := exists_T_pow c
    refine ((isUnit_T (n : ℤ)).dvd_mul_right).1 ?_
    have h1 := hpoly p
    have h2 := hpoly (Polynomial.X ^ n)
    rw [hp, map_mul, heT, mul_one] at h1
    rw [Polynomial.toLaurent_X_pow, heT, map_one] at h2
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact ⟨a - C (e c) * b, by linear_combination ha - C (e c) * hb⟩
  have hker : ∀ c, (T 1 - 1 : ℂ[T;T⁻¹]) ∣ c ↔ e c = 0 := fun c =>
    ⟨fun ⟨d, hd⟩ => by rw [hd, map_mul, map_sub, heT, map_one, sub_self, zero_mul],
      fun h => by simpa [h] using hdvd c⟩
  refine ⟨{ e with commutes' := fun z => heC z }, heT 1, ?_, fun c => ?_⟩
  · refine Prime.irreducible ⟨fun h => ?_, fun h => ?_, fun a b h => ?_⟩
    · have := congrArg (fun p => eval₂ (RingHom.id ℂ) (Units.mk0 2 two_ne_zero) p) h
      norm_num at this
    · simpa using (hker 1).1 h.dvd
    · simp only [hker, map_mul, mul_eq_zero] at h ⊢
      exact h
  · obtain ⟨d, hd⟩ := hdvd c
    refine ⟨d, ?_⟩
    show c = C (e c) + _
    linear_combination hd

/-- **Power series at `0`.**  There is a character taking `exp (a X)` to `1`, its kernel is the
multiples of the irreducible `X`. -/
theorem exists_powerSeriesCharacter : ∃ ε : PowerSeries ℂ →ₐ[ℂ] ℂ,
    (∀ a : ℂ, ε (PowerSeries.rescale a (PowerSeries.exp ℂ)) = 1) ∧ ε PowerSeries.X = 0 ∧
    ∀ c, ∃ d, c = algebraMap ℂ (PowerSeries ℂ) (ε c) + PowerSeries.X * d := by
  refine ⟨{ PowerSeries.constantCoeff (R := ℂ) with commutes' := fun z => by simp },
    fun a => ?_, PowerSeries.constantCoeff_X, fun c => ?_⟩
  · show PowerSeries.constantCoeff _ = 1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
    simp
  · obtain ⟨d, hd⟩ := PowerSeries.X_dvd_iff.2
      (show PowerSeries.constantCoeff (c - PowerSeries.C (PowerSeries.constantCoeff c)) = 0 by simp)
    refine ⟨d, ?_⟩
    show c = PowerSeries.C (PowerSeries.constantCoeff c) + _
    rw [← hd, add_sub_cancel]

end Skein.RogerYang.Quantum
