import Canon.Other.Proofs.Lemmas.KnotPolynomial.LaurentSpan
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.ZMod.Basic

/-!
# Norms of Laurent polynomials

A Laurent polynomial is a norm when it is a unit times `f * invert f`. In a factorial ring with an
involution `σ`, an element that becomes a norm `a * σ a` after multiplication by a norm `b * σ b`
is already a norm. For integer Laurent polynomials with value `±1` at `1` the constant factors
cancel as well, so it is enough that such a relation holds over the rationals.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial

namespace Canon.NormPolynomial

section Factorial

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  (σ : R ≃+* R) (hσ : ∀ x, σ (σ x) = x)

include hσ in
/-- If `D * (b * σ b)` is associated to `a * σ a` with `a, b ≠ 0`, then `D` is associated to some
`c * σ c`. -/
lemma exists_associated_mul_conj {D b a : R} (hb : b ≠ 0) (ha : a ≠ 0)
    (h : Associated (D * (b * σ b)) (a * σ a)) :
    ∃ c, c ≠ 0 ∧ Associated D (c * σ c) := by
  induction b using UniqueFactorizationMonoid.induction_on_prime generalizing a with
  | h₁ => exact absurd rfl hb
  | h₂ u hu =>
    exact ⟨a, ha, ((associated_mul_unit_right D _ (hu.mul (hu.map σ))).trans h)⟩
  | h₃ b p hb' hp ih =>
    have hσp : σ p ≠ 0 := (map_ne_zero_iff σ σ.injective).2 hp.ne_zero
    have hdvd : p ∣ a * σ a :=
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right p b) _) D).trans h.dvd
    obtain ⟨a', ha'⟩ : ∃ a', a * σ a = p * σ p * (a' * σ a') := by
      rcases hp.dvd_or_dvd hdvd with ⟨a', rfl⟩ | ⟨a', h'⟩
      · exact ⟨a', by rw [map_mul]; ring⟩
      · refine ⟨σ a', ?_⟩
        have e : a = σ p * σ a' := by rw [← map_mul, ← h', hσ]
        rw [h', e, hσ]; ring
    have hne : a' ≠ 0 := fun h0 => mul_ne_zero ha ((map_ne_zero_iff σ σ.injective).2 ha) <| by
      rw [ha', h0]; ring
    refine ih hb' hne (Associated.of_mul_left ?_ (Associated.refl (p * σ p))
      (mul_ne_zero hp.ne_zero hσp))
    rw [← ha', show p * σ p * (D * (b * σ b)) = D * (p * b * σ (p * b)) by rw [map_mul]; ring]
    exact h

end Factorial

/-- The integer Laurent polynomials are factorial. -/
lemma uniqueFactorizationMonoid : UniqueFactorizationMonoid ℤ[T;T⁻¹] :=
  UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial ℤ)) _

/-- A non-zero constant is non-zero as a Laurent polynomial. -/
lemma C_ne_zero {R : Type*} [Semiring R] {r : R} (hr : r ≠ 0) : (C r : R[T;T⁻¹]) ≠ 0 :=
  fun h => hr (by simpa using congrArg (fun f : R[T;T⁻¹] => f.coeff 0) h)

/-- A prime integer is prime as a Laurent polynomial. -/
lemma prime_C {n : ℤ} (hn : Prime n) : Prime (C n : ℤ[T;T⁻¹]) := by
  have hdis : Disjoint (Submonoid.powers (Polynomial.X : Polynomial ℤ) : Set (Polynomial ℤ))
      (Ideal.span {Polynomial.C n} : Ideal (Polynomial ℤ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    have := Polynomial.C_dvd_iff_dvd_coeff _ _ |>.1 (Ideal.mem_span_singleton.1 hk) k
    simp only [Polynomial.coeff_X_pow, if_true] at this
    exact hn.not_isUnit (isUnit_of_dvd_one this)
  have hI : (Ideal.span {Polynomial.C n}).IsPrime :=
    (Ideal.span_singleton_prime (Polynomial.C_ne_zero.2 hn.ne_zero)).2
      (Polynomial.prime_C_iff.2 hn)
  have := IsLocalization.isPrime_of_isPrime_disjoint _ ℤ[T;T⁻¹] _ hI hdis
  rw [Ideal.map_span, Set.image_singleton, algebraMap_eq_toLaurent, Polynomial.toLaurent_C] at this
  exact (Ideal.span_singleton_prime (C_ne_zero hn.ne_zero)).1 this

/-- The value at `1` of an integer Laurent polynomial. -/
def valueAtOne : ℤ[T;T⁻¹] →+* ℤ := eval₂ (RingHom.id ℤ) (1 : ℤˣ)

/-- If `Δ` has value `±1` at `1` and a non-zero integer multiple of it is a norm, then so is
`Δ` itself. -/
lemma exists_norm_of_C_mul {Δ a : ℤ[T;T⁻¹]} (hΔ : IsUnit (valueAtOne Δ)) {m : ℤ} (hm : m ≠ 0)
    (ha : a ≠ 0) (h : Associated (C m * Δ) (a * invert a)) :
    ∃ c, c ≠ 0 ∧ Associated Δ (c * invert c) := by
  induction hn : m.natAbs using Nat.strong_induction_on generalizing m a with
  | _ n ih =>
    subst hn
    by_cases hmu : IsUnit m
    · exact ⟨a, ha, (associated_unit_mul_right Δ _ (hmu.map C)).trans h⟩
    obtain ⟨p, hp, hpm⟩ : ∃ p : ℤ, Prime p ∧ p ∣ m :=
      (WfDvdMonoid.exists_irreducible_factor hmu hm).imp fun _ h => ⟨h.1.prime, h.2⟩
    obtain ⟨m', rfl⟩ := hpm
    have hP := prime_C hp
    have hpa : C p ∣ a := by
      rcases hP.dvd_or_dvd ((dvd_mul_of_dvd_left (by rw [map_mul]; exact dvd_mul_right _ _) Δ).trans
        h.dvd) with h' | h'
      · exact h'
      · obtain ⟨e, he⟩ := h'
        exact ⟨invert e, by rw [← involutive_invert a, he, map_mul, invert_C]⟩
    obtain ⟨a', rfl⟩ := hpa
    have h1 : Associated (C m' * Δ) (C p * (a' * invert a')) := by
      refine Associated.of_mul_left ?_ (Associated.refl (C p)) hP.ne_zero
      rw [show C p * (C m' * Δ) = C (p * m') * Δ by rw [map_mul C]; ring,
        show C p * (C p * (a' * invert a')) = C p * a' * invert (C p * a') by
          rw [map_mul (invert (R := ℤ)), invert_C]; ring]
      exact h
    have hpm' : p ∣ m' := by
      have := map_dvd valueAtOne ((dvd_mul_right (C p) _).trans h1.symm.dvd)
      rw [map_mul] at this
      simp only [valueAtOne, eval₂_C, RingHom.id_apply] at this
      exact (hΔ.dvd_mul_right).1 this
    obtain ⟨m'', rfl⟩ := hpm'
    have hm'' : m'' ≠ 0 := fun e => hm (by simp [e])
    refine ih m''.natAbs ?_ (a := a') hm'' (right_ne_zero_of_mul ha) ?_ rfl
    · have h2 : 2 ≤ p.natAbs := (Int.prime_iff_natAbs_prime.1 hp).two_le
      have hpos : 0 < m''.natAbs := Int.natAbs_pos.2 hm''
      rw [Int.natAbs_mul, Int.natAbs_mul]
      calc m''.natAbs < 2 * (2 * m''.natAbs) := by omega
        _ ≤ _ := Nat.mul_le_mul h2 (Nat.mul_le_mul h2 le_rfl)
    · refine Associated.of_mul_left ?_ (Associated.refl (C p)) hP.ne_zero
      rw [show C p * (C m'' * Δ) = C (p * m'') * Δ by rw [map_mul C]; ring]
      exact h1

/-- Fox–Milnor cancellation: if `Δ` has value `±1` at `1` and `C m * Δ * (b * invert b)` is
associated to `a * invert a` with `m, a, b` non-zero, then `Δ = ± T ^ k * (f * invert f)` for some
`f` with value `±1` at `1`. -/
theorem exists_eq_norm {Δ a b : ℤ[T;T⁻¹]} (hΔ : IsUnit (valueAtOne Δ)) {m : ℤ} (hm : m ≠ 0)
    (hb : b ≠ 0) (ha : a ≠ 0) (h : Associated (C m * Δ * (b * invert b)) (a * invert a)) :
    ∃ (ε : ℤˣ) (k : ℤ) (f : ℤ[T;T⁻¹]),
      IsUnit (valueAtOne f) ∧ Δ = C (ε : ℤ) * T k * (f * invert f) := by
  have := uniqueFactorizationMonoid
  obtain ⟨c, hc, hc'⟩ := exists_associated_mul_conj (invert (R := ℤ)).toRingEquiv
    (fun x => involutive_invert x) hb ha h
  obtain ⟨f, -, hf⟩ := exists_norm_of_C_mul hΔ hm hc hc'
  obtain ⟨u, hu⟩ := hf.symm
  obtain ⟨r, k, hr, hrk⟩ := exists_eq_C_mul_T_of_isUnit u.isUnit
  refine ⟨hr.unit, k, f, ?_, ?_⟩
  · rw [← hu] at hΔ
    simp only [map_mul] at hΔ
    exact (IsUnit.mul_iff.1 (IsUnit.mul_iff.1 hΔ).1).1
  · rw [← hu, hrk, IsUnit.unit_spec]; ring

/-- The same cancellation for a relation over the rational Laurent polynomials. -/
theorem exists_eq_norm_of_rat {Δ : ℤ[T;T⁻¹]} (hΔ : IsUnit (valueAtOne Δ)) {a b : ℚ[T;T⁻¹]}
    (hb : b ≠ 0) (ha : a ≠ 0)
    (h : Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ * (b * invert b)) (a *
        invert a)) :
    ∃ (ε : ℤˣ) (k : ℤ) (f : ℤ[T;T⁻¹]),
      IsUnit (valueAtOne f) ∧ Δ = C (ε : ℤ) * T k * (f * invert f) := by
  set φ : ℤ[T;T⁻¹] →+* ℚ[T;T⁻¹] :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) with hφ
  have hinj : Function.Injective φ := AddMonoidAlgebra.map_injective _ Int.cast_injective
  have hC : ∀ n : ℤ, φ (C n) = C (n : ℚ) := fun n => by simp [hφ]
  have hT : ∀ n : ℤ, φ (T n) = T n := fun n => by
    rw [hφ, T, AddMonoidAlgebra.mapRingHom_single, map_one]; rfl
  have hinv : ∀ f, φ (invert f) = invert (φ f) := fun f => by
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg => simp [map_add, hf, hg]
    | C_mul_T n r => simp [hT]
  have hclear : ∀ f : ℚ[T;T⁻¹], ∃ n : ℤ, n ≠ 0 ∧ ∃ f', φ f' = C (n : ℚ) * f := fun f => by
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨n, hn, f', hf'⟩ := hf
      obtain ⟨m, hm, g', hg'⟩ := hg
      refine ⟨n * m, mul_ne_zero hn hm, C m * f' + C n * g', ?_⟩
      simp only [map_add, map_mul, hC, hf', hg', Int.cast_mul]
      ring
    | C_mul_T k r =>
      refine ⟨r.den, Int.natCast_ne_zero.2 r.den_nz, C r.num * T k, ?_⟩
      rw [map_mul, hC, hT, ← mul_assoc, ← map_mul]
      congr 2
      rw [Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, k, hr, hrk⟩ := exists_eq_C_mul_T_of_isUnit u.isUnit
  obtain ⟨na, hna, a', ha'⟩ := hclear a
  obtain ⟨nb, hnb, b', hb'⟩ := hclear b
  have hq : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
  have key : C (r.num * na * na) * Δ * (b' * invert b') * T k =
      C ((r.den : ℤ) * nb * nb) * (a' * invert a') := hinj <| by
    simp only [map_mul, hC, hT, hinv, ha', hb', invert_C, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num, map_mul]
    have hu' : φ Δ * (b * invert b) * (C r * T k) = a * invert a := by rw [← hrk]; exact hu
    rw [show C (r.den : ℚ) * C (nb : ℚ) * C (nb : ℚ) * (C (na : ℚ) * a * (C (na : ℚ) * invert a))
      = C (r.den : ℚ) * C (nb : ℚ) * C (nb : ℚ) * C (na : ℚ) * C (na : ℚ) * (a * invert a) by
        ring, ← hu']
    ring
  have hnum : r.num ≠ 0 := Rat.num_ne_zero.2 hr.ne_zero
  have hC0 : ∀ n : ℤ, n ≠ 0 → (C n : ℤ[T;T⁻¹]) ≠ 0 := fun n hn =>
    C_ne_zero hn
  have hden : ((r.den : ℤ) * nb * nb) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Int.natCast_ne_zero.2 r.den_nz) hnb) hnb
  have hCQ : ∀ n : ℤ, n ≠ 0 → (C (n : ℚ) : ℚ[T;T⁻¹]) ≠ 0 := fun n hn =>
    C_ne_zero (Int.cast_ne_zero.2 hn)
  have ha0 : a' ≠ 0 := fun e => mul_ne_zero (hCQ na hna) ha <| by rw [← ha', e, map_zero]
  have hb0 : b' ≠ 0 := fun e => mul_ne_zero (hCQ nb hnb) hb <| by rw [← hb', e, map_zero]
  refine exists_eq_norm hΔ (m := ((r.den : ℤ) * nb * nb) * (r.num * na * na)) ?_ hb0
    (mul_ne_zero (hC0 _ hden) ha0) ?_
  · exact mul_ne_zero hden (mul_ne_zero (mul_ne_zero hnum hna) hna)
  · refine (associated_mul_unit_right _ _ (isUnit_T k)).trans (Associated.of_eq ?_)
    rw [map_mul invert, invert_C, map_mul]
    rw [show C ((r.den : ℤ) * nb * nb) * C (r.num * na * na) * Δ * (b' * invert b') * T k =
      C ((r.den : ℤ) * nb * nb) * (C (r.num * na * na) * Δ * (b' * invert b') * T k) by ring, key]
    ring

/-- The Fox–Milnor conclusion from the exact sequence of a pair with duality: `c` is the rational
form of `Δ`, and the polynomials `s₁, s₂` of the pair are those of `t₂, t₁` with the variable
inverted. -/
theorem exists_eq_norm_of_exact {Δ : ℤ[T;T⁻¹]} (hΔ : IsUnit (valueAtOne Δ))
    {c s₁ s₂ t₁ t₂ : ℚ[T;T⁻¹]} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (hc : Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) c)
    (hs₁ : Associated s₁ (invert t₂)) (hs : Associated (s₂ * s₁) (invert (t₂ * t₁)))
    (h : t₂ * c * s₁ = s₂ * t₁) :
    ∃ (ε : ℤˣ) (k : ℤ) (f : ℤ[T;T⁻¹]),
      IsUnit (valueAtOne f) ∧ Δ = C (ε : ℤ) * T k * (f * invert f) := by
  have hne : invert t₂ ≠ 0 := (map_ne_zero_iff _ (invert (R := ℚ)).injective).2 ht₂
  have hs₂ : Associated s₂ (invert t₁) := by
    rw [map_mul, mul_comm (invert t₂)] at hs
    exact hs.of_mul_right hs₁ fun h0 ↦ hne ((associated_zero_iff_eq_zero _).1 (h0 ▸ hs₁.symm))
  refine exists_eq_norm_of_rat hΔ ht₂ ht₁ ((hc.mul_mul
    ((Associated.refl t₂).mul_mul hs₁.symm)).trans (Associated.trans (Associated.of_eq ?_)
    ((hs₂.mul_mul (Associated.refl t₁)).trans (Associated.of_eq (mul_comm _ _)))))
  rw [← h]; ring

/-- The value at `-1` of an integer Laurent polynomial has the parity of the value at `1`. -/
lemma cast_eval_neg_one (f : ℤ[T;T⁻¹]) :
    ((eval₂ (RingHom.id ℤ) (-1 : ℤˣ) f : ℤ) : ZMod 2) = (valueAtOne f : ℤ) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | C_mul_T n r =>
    rcases Int.even_or_odd n with hn | hn <;> simp [valueAtOne, hn.neg_one_zpow]

/-- A norm with value `±1` at `1` has an odd square as the absolute value at `-1`. -/
theorem exists_odd_sq_natAbs {Δ f : ℤ[T;T⁻¹]} {ε : ℤˣ} {k : ℤ} (hf : IsUnit (valueAtOne f))
    (h : Δ = C (ε : ℤ) * T k * (f * invert f)) :
    ∃ m : ℤ, Odd m ∧ ((eval₂ (RingHom.id ℤ) (-1 : ℤˣ) Δ).natAbs : ℤ) = m ^ 2 := by
  refine ⟨eval₂ (RingHom.id ℤ) (-1 : ℤˣ) f, ?_, ?_⟩
  · rw [← ZMod.intCast_eq_one_iff_odd, cast_eval_neg_one]
    rcases Int.isUnit_iff.1 hf with h1 | h1 <;> simp [h1]
  · have hinv : eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (invert f) =
        eval₂ (RingHom.id ℤ) (-1 : ℤˣ) f := by
      clear h hf
      induction f using LaurentPolynomial.induction_on' with
      | add f g hf hg => simp [map_add, hf, hg]
      | C_mul_T n r => simp [Int.units_inv_eq_self]
    rw [h]
    simp only [map_mul, eval₂_C, eval₂_T, hinv, RingHom.id_apply, Int.natAbs_mul,
      Int.units_natAbs, one_mul]
    rw [← Nat.pow_two, Nat.cast_pow, Int.natCast_natAbs, sq_abs]

end Canon.NormPolynomial
