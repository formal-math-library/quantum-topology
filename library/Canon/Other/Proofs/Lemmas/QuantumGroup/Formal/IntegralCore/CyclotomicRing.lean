import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Parameter
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.RootExtension
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The ring of the integral core subalgebra

The integral core subalgebra of Habiro and Lê is defined over `ℤ[v, v⁻¹]` with the square roots of
the cyclotomic polynomials in `q = v²` adjoined, inside the series in `t = √ℏ` by
`v = exp (t² / 2)`. We use instead the ring of all series that are integral over `ℤ[v, v⁻¹]`,
which contains it and has the properties that the integrality proof needs: it is closed under
square roots, meets the fractions of `ℤ[v, v⁻¹]` in `ℤ[v, v⁻¹]` only, and every complex
evaluation of `ℤ[v, v⁻¹]` extends to it.

## Main definitions

* `Canon.FormalQuantumGroup.parameterHom`: the embedding of `ℤ[v, v⁻¹]` in the series in `√ℏ`.
* `Canon.FormalQuantumGroup.rootCyclotomicRing`: its integral closure there.

## Main results

* `Canon.FormalQuantumGroup.parameterHom_injective`.
* `Canon.FormalQuantumGroup.mem_of_sq_mem_rootCyclotomicRing`, `exists_sq_eq_one_sub_qPow`.
* `Canon.FormalQuantumGroup.mem_range_of_mul_mem_range`: the intersection with the fractions.
* `Canon.FormalQuantumGroup.exists_eval`: extension of evaluations.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T C)

namespace Canon

namespace FormalQuantumGroup

section Series

open PowerSeries

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A non-zero series without constant term is transcendental over the constants. -/
theorem eval₂_ne_zero_of_constantCoeff_eq_zero {A : Type*} [CommRing A] (f : A →+* R)
    (hf : Function.Injective f) {y : PowerSeries R} (hy : y ≠ 0) (hy0 : constantCoeff y = 0)
    {P : Polynomial A} (hP : P ≠ 0) :
    P.eval₂ ((PowerSeries.C).comp f) y ≠ 0 := by
  obtain ⟨Q, hPQ, hQ⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hQ
  rw [hPQ, map_zero, sub_zero, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  refine mul_ne_zero (pow_ne_zero _ hy) fun h ↦ hQ (hf ?_)
  have h' := congrArg (constantCoeff (R := R)) h
  rw [Polynomial.hom_eval₂, hy0, Polynomial.eval₂_at_zero] at h'
  simpa using h'

/-- A complex series with non-zero constant term is a square. -/
theorem exists_sq_eq_of_constantCoeff_ne_zero {u : PowerSeries ℂ} (hu : constantCoeff u ≠ 0) :
    ∃ y, y ^ 2 = u := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff u) two_pos
  set w := u * PowerSeries.C (constantCoeff u)⁻¹ - 1 with hw
  have hw0 : HasSubst w := HasSubst.of_constantCoeff_zero' (by simp [hw, hu])
  refine ⟨PowerSeries.C s * subst w (binomialSeries ℂ (2⁻¹ : ℂ)), ?_⟩
  have h1 : binomialSeries ℂ (2⁻¹ : ℂ) ^ 2 = 1 + X := by
    rw [pow_two, ← binomialSeries_add, ← two_mul, mul_inv_cancel₀ (two_ne_zero' ℂ)]
    simpa using binomialSeries_nat (R := ℂ) (A := ℂ) 1
  rw [mul_pow, ← subst_pow hw0, h1, subst_add hw0, subst_X hw0, ← map_pow, hs,
    ← coe_substAlgHom hw0, map_one, hw, add_sub_cancel, mul_left_comm, ← map_mul,
    mul_inv_cancel₀ hu, map_one, mul_one]

end Series

open PowerSeries (X constantCoeff)

/-- The embedding of `ℤ[v, v⁻¹]` in the series in `ℏ` with `v = exp (ℏ / 2)`. -/
def formalParameterHom : ℤ[T;T⁻¹] →+* PowerSeries ℂ :=
  LaurentPolynomial.eval₂ (Int.castRingHom _) (QuantumGroup.formalExp (algebraMap ℚ ℂ (1 / 2)))

/-- The embedding of `ℤ[v, v⁻¹]` in the series in `t = √ℏ` with `v = exp (t² / 2)`. -/
def parameterHom : ℤ[T;T⁻¹] →+* PowerSeries ℂ :=
  (HAdic.squareParameter (k := ℂ) (A := ℂ)).toRingHom.comp formalParameterHom

/-- The monomials of `ℤ[v, v⁻¹]` are the exponentials. -/
theorem parameterHom_T (n : ℤ) :
    parameterHom (T n) = HAdic.squareParameter (k := ℂ)
      (QuantumGroup.formalExp ((n : ℂ) * algebraMap ℚ ℂ (1 / 2)) : PowerSeries ℂ) := by
  rw [parameterHom, RingHom.comp_apply, formalParameterHom, LaurentPolynomial.eval₂_T]
  rw [QuantumGroup.formalExp_intCast_mul]
  rfl

/-- The parameter `v` is transcendental: `ℤ[v, v⁻¹]` embeds in the series. -/
theorem parameterHom_injective : Function.Injective parameterHom := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  obtain ⟨n, P, hP⟩ := f.exists_T_pow
  suffices hP0 : P = 0 by
    rw [hP0, map_zero] at hP
    exact (LaurentPolynomial.isUnit_T n).mul_left_eq_zero.1 hP.symm
  by_contra hP0
  have hE := congrArg parameterHom hP
  rw [map_mul, hf, zero_mul, parameterHom, RingHom.comp_apply, formalParameterHom,
    LaurentPolynomial.eval₂_toLaurent, Polynomial.hom_eval₂] at hE
  set e : PowerSeries ℂ := HAdic.squareParameter (k := ℂ)
    (QuantumGroup.formalExp (algebraMap ℚ ℂ (1 / 2)) : PowerSeries ℂ) with he
  have hzero : constantCoeff (e - 1) = 0 := by
    rw [map_sub, map_one, he, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [HAdic.squareParameter, QuantumGroup.formalExp, -PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_rescale]
  have hne : e - 1 ≠ 0 := fun h ↦ by
    have h' := congrArg (PowerSeries.coeff 2) h
    simp [he, HAdic.squareParameter, QuantumGroup.formalExp, PowerSeries.coeff_one] at h'
  refine eval₂_ne_zero_of_constantCoeff_eq_zero (Int.castRingHom ℂ)
    Int.cast_injective hne hzero (P := Polynomial.taylor 1 P)
    (fun h ↦ hP0 ((Polynomial.taylor_eq_zero _ _).1 h)) ?_
  rw [Polynomial.taylor_apply, Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_X,
    Polynomial.eval₂_C, map_one, sub_add_cancel]
  rw [show (PowerSeries.C : ℂ →+* PowerSeries ℂ).comp (Int.castRingHom ℂ) =
    (HAdic.squareParameter (k := ℂ) (A := ℂ)).toRingHom.comp (Int.castRingHom _) from
    RingHom.ext_int _ _]
  exact hE

instance : Algebra ↥parameterHom.range (PowerSeries ℂ) := parameterHom.range.subtype.toAlgebra

/-- The series in `√ℏ` that are integral over `ℤ[v, v⁻¹]`: the ground ring of the integral core
subalgebra. It contains the square roots of the cyclotomic polynomials in `q = v²`. -/
def rootCyclotomicRing : Subring (PowerSeries ℂ) :=
  (integralClosure ↥parameterHom.range (PowerSeries ℂ)).toSubring

/-- `ℤ[v, v⁻¹]` lies in the ring. -/
theorem parameterHom_mem (a : ℤ[T;T⁻¹]) : parameterHom a ∈ rootCyclotomicRing :=
  isIntegral_algebraMap (x := (⟨parameterHom a, a, rfl⟩ : ↥parameterHom.range))

/-- The ring is closed under square roots. -/
theorem mem_of_sq_mem_rootCyclotomicRing {x : PowerSeries ℂ} (h : x ^ 2 ∈ rootCyclotomicRing) :
    x ∈ rootCyclotomicRing :=
  IsIntegral.of_pow two_pos h

/-- The stability principle for scalars: if `f` and `f * a / b` are in the ring, then so is
`f * √a / √b`. -/
theorem mem_of_mul_eq_of_sq {x f g r s a b : PowerSeries ℂ} (hf : f ∈ rootCyclotomicRing)
    (hg : g ∈ rootCyclotomicRing) (hs : s ^ 2 = a) (hr : r ^ 2 = b) (hb : b ≠ 0)
    (h : f * a = g * b) (hx : x * r = f * s) : x ∈ rootCyclotomicRing := by
  refine mem_of_sq_mem_rootCyclotomicRing ?_
  have : x ^ 2 = f * g := mul_right_cancel₀ hb <| by
    rw [← hr, ← mul_pow, hx, mul_pow, hs, hr]
    linear_combination f * h
  rw [this]
  exact mul_mem hf hg

/-- The differences `1 - q ^ N`, with `q = exp t²`, have square roots in the ring. -/
theorem exists_sq_eq_one_sub_qPow {N : ℕ} (hN : N ≠ 0) :
    ∃ s ∈ rootCyclotomicRing, constantCoeff s = 0 ∧ PowerSeries.coeff 1 s ≠ 0 ∧
      s ^ 2 = parameterHom (1 - T (2 * N : ℤ)) := by
  set u := parameterHom (1 - T (2 * N : ℤ)) with hu
  have h0 : ∀ j, PowerSeries.coeff j u =
      if Even j then PowerSeries.coeff (j / 2)
        (1 - (QuantumGroup.formalExp (N : ℂ) : PowerSeries ℂ)) else 0 := fun j ↦ by
    rw [hu, map_sub, map_one, parameterHom_T, ← map_one (HAdic.squareParameter (k := ℂ) (A := ℂ)),
      ← map_sub]
    simp only [HAdic.squareParameter, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, PowerSeries.coeff_mk]
    simp only [map_sub]
    congr 5
    · exact (map_one (HAdic.squareParameter (k := ℂ) (A := ℂ))).symm
    · rw [eq_ratCast]
      push_cast
      ring
  obtain ⟨w, hw⟩ : X ^ 2 ∣ u := PowerSeries.X_pow_dvd_iff.2 fun j hj ↦ by
    rw [h0]
    interval_cases j <;> simp [QuantumGroup.formalExp, PowerSeries.coeff_rescale,
      -PowerSeries.coeff_zero_eq_constantCoeff]
  have hw0 : constantCoeff w = -(N : ℂ) := by
    have h2 := h0 2
    rw [hw, PowerSeries.coeff_X_pow_mul' w 2 2] at h2
    simpa [QuantumGroup.formalExp, PowerSeries.coeff_one] using h2
  obtain ⟨y, hy⟩ := exists_sq_eq_of_constantCoeff_ne_zero (u := w) (by simp [hw0, hN])
  have hy0 : constantCoeff y ≠ 0 := fun h ↦ by
    have := congrArg constantCoeff hy
    simp [h, hw0, eq_comm, hN] at this
  exact ⟨X * y, mem_of_sq_mem_rootCyclotomicRing (by
    rw [mul_pow, hy, ← hw]; exact parameterHom_mem _),
    by simp, by simpa using hy0, by rw [mul_pow, hy, hw]⟩

instance : IsIntegrallyClosed ℤ[T;T⁻¹] :=
  isIntegrallyClosed_of_isLocalization _ (Submonoid.powers (Polynomial.X : Polynomial ℤ))
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)

/-- An element of the ring that is a fraction of `ℤ[v, v⁻¹]` lies in `ℤ[v, v⁻¹]`. -/
theorem mem_range_of_mul_mem_range {x : PowerSeries ℂ} (hx : x ∈ rootCyclotomicRing)
    {a b : ℤ[T;T⁻¹]} (hb : b ≠ 0) (h : x * parameterHom b = parameterHom a) :
    x ∈ parameterHom.range := by
  let K := FractionRing ℤ[T;T⁻¹]
  let φ : K →+* LaurentSeries ℂ := IsFractionRing.lift
    (g := (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).comp parameterHom)
    ((IsFractionRing.injective (PowerSeries ℂ) (LaurentSeries ℂ)).comp parameterHom_injective)
  have hφ : ∀ c, φ (algebraMap ℤ[T;T⁻¹] K c) = algebraMap _ _ (parameterHom c) :=
    fun c ↦ IsFractionRing.lift_algebraMap _ c
  obtain ⟨p, hp, hp0⟩ := hx
  obtain ⟨P, hP, -, hPm⟩ : ∃ P : Polynomial ℤ[T;T⁻¹],
      P.map parameterHom.rangeRestrict = p ∧ P.degree = p.degree ∧ P.Monic :=
    Polynomial.lifts_and_degree_eq_and_monic
      (Polynomial.map_surjective _ parameterHom.rangeRestrict_surjective p) hp
  have hint : IsIntegral ℤ[T;T⁻¹] (algebraMap ℤ[T;T⁻¹] K a / algebraMap _ K b) := by
    refine ⟨P, hPm, φ.injective ?_⟩
    rw [map_zero, Polynomial.hom_eval₂]
    have hq : φ (algebraMap ℤ[T;T⁻¹] K a / algebraMap _ K b) =
        algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) x := by
      rw [map_div₀, hφ, hφ, ← h, map_mul, mul_div_cancel_right₀]
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _),
        map_eq_zero_iff _ parameterHom_injective]
      exact hb
    rw [hq]
    have h0 := congrArg (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)) hp0
    rw [map_zero, ← hP, Polynomial.eval₂_map, Polynomial.hom_eval₂] at h0
    rw [show φ.comp (algebraMap ℤ[T;T⁻¹] K) =
      (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).comp parameterHom from RingHom.ext hφ]
    exact h0
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  refine ⟨c, mul_right_cancel₀ (fun h0 ↦ hb (parameterHom_injective (h0.trans (map_zero _).symm)))
    ?_⟩
  rw [h, ← map_mul]
  congr 1
  refine IsFractionRing.injective ℤ[T;T⁻¹] K ?_
  rw [map_mul, hc, div_mul_cancel₀]
  simpa using hb

/-- Every complex evaluation of `ℤ[v, v⁻¹]`, in particular at a root of unity, extends to the
ring. -/
theorem exists_eval (e : ℤ[T;T⁻¹] →+* ℂ) :
    ∃ φ : rootCyclotomicRing →+* ℂ, ∀ a, φ ⟨parameterHom a, parameterHom_mem a⟩ = e a := by
  let : Algebra ℤ[T;T⁻¹] rootCyclotomicRing :=
    (parameterHom.codRestrict rootCyclotomicRing parameterHom_mem).toAlgebra
  have : Algebra.IsIntegral ℤ[T;T⁻¹] rootCyclotomicRing := ⟨fun x ↦ by
    obtain ⟨p, hp, hp0⟩ := x.2
    obtain ⟨P, hP, -, hPm⟩ : ∃ P : Polynomial ℤ[T;T⁻¹],
        P.map parameterHom.rangeRestrict = p ∧ P.degree = p.degree ∧ P.Monic :=
      Polynomial.lifts_and_degree_eq_and_monic
        (Polynomial.map_surjective _ parameterHom.rangeRestrict_surjective p) hp
    refine ⟨P, hPm, Subtype.ext ?_⟩
    change rootCyclotomicRing.subtype _ = _
    rw [Polynomial.hom_eval₂, ZeroMemClass.coe_zero]
    rw [← hP, Polynomial.eval₂_map] at hp0
    exact hp0⟩
  have : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
  obtain ⟨P, hP, hPe⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (RingHom.ker e)
    (S := rootCyclotomicRing) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 fun a b h ↦
        parameterHom_injective (congrArg Subtype.val h)]
      exact bot_le)
  let A := ℤ[T;T⁻¹] ⧸ P.comap (algebraMap ℤ[T;T⁻¹] rootCyclotomicRing)
  let f : A →+* ℂ := Ideal.Quotient.lift _ e fun a ha ↦ by
    rw [hPe] at ha
    exact ha
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hPe ▸ hx)
  let : Algebra A ℂ := f.toAlgebra
  have : Module.IsTorsionFree A ℂ := Module.isTorsionFree_iff_algebraMap_injective.2 hf
  have : Module.IsTorsionFree A (rootCyclotomicRing ⧸ P) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.algebraMap_quotient_injective
  let ψ : rootCyclotomicRing ⧸ P →ₐ[A] ℂ := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk P), fun a ↦ ψ.commutes (Ideal.Quotient.mk _ a)⟩

end FormalQuantumGroup

end Canon
