/-
The Frobenius elements of the Gaussian integers.
-/
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Frobenius

/-!
# The Frobenius elements of the Gaussian integers

An automorphism of the Gaussian integers multiplies the imaginary unit by a sign.  It is a Frobenius
element at a prime over an odd number `p` when the sign is `χ₄(p)`, and always at the prime over
`2`, which is ramified.

## Main results

* `GaussianFrobenius.isArithFrobAt_iff_sign`: the Frobenius elements over an odd number.
* `GaussianFrobenius.isArithFrobAt_two`: the Frobenius elements over `2`.
-/

open ZMod

namespace GaussianFrobenius

/-- The automorphisms of the Gaussian integers. -/
abbrev Gal : Type := GaussianInt ≃ₐ[ℤ] GaussianInt

/-- The imaginary unit. -/
abbrev unit : GaussianInt := Zsqrtd.sqrtd

/-- The square of the imaginary unit. -/
theorem unit_mul_unit : unit * unit = -1 := by ext <;> simp

/-- The imaginary unit goes to itself or its negative. -/
theorem apply_unit (σ : Gal) : σ unit = (σ unit).im * unit ∧ (σ unit).im * (σ unit).im = 1 := by
  have h : σ unit * σ unit = -1 := by rw [← map_mul, unit_mul_unit, map_neg, map_one]
  have h1 := congrArg Zsqrtd.re h
  have h2 := congrArg Zsqrtd.im h
  simp at h1 h2
  have h3 : (σ unit).re = 0 := by
    by_contra h3
    have h4 : (σ unit).im = 0 := by
      have : (σ unit).re * (σ unit).im = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left h3
    rw [h4] at h1
    nlinarith [mul_self_nonneg (σ unit).re]
  rw [h3] at h1
  exact ⟨by ext <;> simp [h3], by linarith⟩

/-- The sign by which an automorphism multiplies the imaginary unit. -/
def sign : Gal →* ℤ where
  toFun σ := (σ unit).im
  map_one' := rfl
  map_mul' σ τ := by
    rw [AlgEquiv.mul_apply, (apply_unit τ).1, map_mul, map_intCast, (apply_unit σ).1]
    simp [mul_comm]

/-- An automorphism is determined by its sign. -/
theorem sign_injective : Function.Injective sign := fun σ τ h => by
  have h1 : (σ : GaussianInt →+* GaussianInt) = τ := Zsqrtd.hom_ext _ _ (by
    show σ unit = τ unit
    rw [(apply_unit σ).1, (apply_unit τ).1]
    exact congrArg (fun n : ℤ => (n : GaussianInt) * unit) h)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun h1 x

/-- The complex conjugation. -/
def conj : Gal := (starRingAut (R := GaussianInt)).toIntAlgEquiv

/-- The sign of the complex conjugation. -/
theorem sign_conj : sign conj = -1 := rfl

/-- The automorphisms are the identity and the complex conjugation. -/
theorem eq_one_or_eq_conj (σ : Gal) : σ = 1 ∨ σ = conj :=
  (mul_self_eq_one_iff.1 (apply_unit σ).2).imp (fun h => sign_injective (h.trans (map_one _).symm))
    fun h => sign_injective (h.trans sign_conj.symm)

/-- The complex conjugation is not the identity. -/
theorem conj_ne_one : conj ≠ 1 := fun h => by
  have := congrArg sign h
  rw [sign_conj, map_one] at this
  norm_num at this

instance : Finite Gal :=
  Set.finite_univ_iff.1 ((Set.toFinite {1, conj}).subset fun σ _ => eq_one_or_eq_conj σ)

/-- The integers are the fixed Gaussian integers. -/
instance : Algebra.IsInvariant ℤ GaussianInt Gal :=
  ⟨fun z hz => ⟨z.re, by
    have h : -z.im = z.im := congrArg Zsqrtd.im (hz conj)
    ext
    · simp
    · simp
      omega⟩⟩

/-- The powers of the imaginary unit. -/
theorem unit_pow {p : ℕ} (hp : p % 2 = 1) : unit ^ p = (χ₄ p : ℤ) * unit := by
  rw [χ₄_eq_neg_one_pow hp]
  conv_lhs => rw [← Nat.div_add_mod p 2, hp, pow_succ, pow_mul, sq, unit_mul_unit]
  push_cast
  rfl

/-- The Frobenius elements at a prime. -/
theorem isArithFrobAt_iff {p : ℕ} [Fact p.Prime] {Q : Ideal GaussianInt} [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (σ : Gal) :
    IsArithFrobAt ℤ σ Q ↔ (sign σ : GaussianInt) * unit - unit ^ p ∈ Q := by
  have hu : Q.under ℤ = Ideal.span {(p : ℤ)} := (Ideal.LiesOver.over (P := Q)).symm
  have hc : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [hu, Nat.card_congr (Int.quotientSpanNatEquivZMod _).toEquiv, Nat.card_zmod]
  have hp : (p : GaussianInt ⧸ Q) = 0 := by
    have h : (p : ℤ) ∈ Q.under ℤ := hu ▸ Ideal.mem_span_singleton_self _
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_comap.1 h)
  have : CharP (GaussianInt ⧸ Q) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  have h : IsArithFrobAt ℤ σ Q ↔ (Ideal.Quotient.mk Q).comp (σ : GaussianInt →+* GaussianInt) =
      (frobenius (GaussianInt ⧸ Q) p).comp (Ideal.Quotient.mk Q) := by
    rw [RingHom.ext_iff]
    refine forall_congr' fun x => ?_
    rw [hc, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_pow]
    rfl
  rw [h, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_pow]
  have h1 : (sign σ : GaussianInt) * unit = σ unit := (apply_unit σ).1.symm
  rw [h1]
  exact ⟨fun h => DFunLike.congr_fun h unit, fun h => Zsqrtd.hom_ext _ _ h⟩

/-- The integers in a prime over a number are its multiples. -/
theorem intCast_mem_iff {p : ℕ} {Q : Ideal GaussianInt} [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (n : ℤ) : (n : GaussianInt) ∈ Q ↔ (p : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, Ideal.LiesOver.over (P := Q) (p := Ideal.span {(p : ℤ)}),
    Ideal.under, Ideal.mem_comap]
  rfl

/-- The Frobenius elements at a prime over an odd number. -/
theorem isArithFrobAt_iff_sign {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {Q : Ideal GaussianInt}
    [hQ : Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})] (σ : Gal) :
    IsArithFrobAt ℤ σ Q ↔ sign σ = χ₄ p := by
  have h2 : p % 2 = 1 := (Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.2 hp
  have hu : unit ∉ Q := fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).2 (by
    simpa [unit_mul_unit] using Q.neg_mem (Q.mul_mem_left unit h)))
  rw [isArithFrobAt_iff (p := p), unit_pow h2, ← sub_mul, hQ.mul_mem_iff_mem_or_mem, or_iff_left hu,
    ← Int.cast_sub, intCast_mem_iff (p := p)]
  refine ⟨fun h => ?_, fun h => by rw [h, sub_self]; exact dvd_zero _⟩
  have h3 : ¬ (p : ℤ) ∣ 2 := fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    (by exact_mod_cast h))
  have hσ : sign σ = 1 ∨ sign σ = -1 := mul_self_eq_one_iff.1 (apply_unit σ).2
  rw [χ₄_eq_neg_one_pow h2] at h ⊢
  rcases hσ with hσ | hσ <;> rcases neg_one_pow_eq_or ℤ (p / 2) with hχ | hχ <;>
    rw [hσ, hχ] at h ⊢
  · exact absurd h h3
  · exact absurd (dvd_neg.1 h) h3

/-- At the prime over two every automorphism is a Frobenius element. -/
theorem isArithFrobAt_two {Q : Ideal GaussianInt} [hQ : Q.IsPrime]
    [Q.LiesOver (Ideal.span {((2 : ℕ) : ℤ)})] (σ : Gal) : IsArithFrobAt ℤ σ Q := by
  rw [isArithFrobAt_iff (p := 2), sq, unit_mul_unit]
  have h2 : (2 : GaussianInt) ∈ Q := by
    exact_mod_cast (intCast_mem_iff (p := 2) (Q := Q) 2).2 dvd_rfl
  have h1 : 1 + unit ∈ Q := by
    rw [← or_self_iff (a := 1 + unit ∈ Q), ← hQ.mul_mem_iff_mem_or_mem]
    rw [show (1 + unit) * (1 + unit) = unit * 2 by linear_combination unit_mul_unit]
    exact Q.mul_mem_left unit h2
  rcases eq_one_or_eq_conj σ with rfl | rfl
  · simpa [add_comm] using h1
  · rw [sign_conj]
    convert Q.sub_mem h2 h1 using 1
    push_cast
    ring

end GaussianFrobenius
