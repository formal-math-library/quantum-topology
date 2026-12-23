import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
import Mathlib.Tactic.LinearCombination

/-!
# Principal ideals of polynomials

Over a ring with factorial local rings an ideal of polynomials that is locally principal, that is a
divisor of the product with the affine line, comes from a divisor of the coefficients. So it is
principal if its restriction to one section of this product is.

## Main results

* `Ideal.exists_span_eq_of_locally_principal`: the case of a factorial ring.
* `Ideal.exists_span_eq_of_eval`: the generator with a given value.
-/

namespace Ideal

/-- A finitely generated ideal of a factorial ring that is principal near every maximal ideal is
principal. -/
theorem exists_span_eq_of_locally_principal {D : Type*} [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] {J : Ideal D} (hJ : J.FG)
    (h : ∀ q : Ideal D, q.IsMaximal → ∃ s ∉ q, ∃ f ∈ J, ∀ x ∈ J, f ∣ s * x) :
    ∃ g, J = span {g} := by
  classical
  let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α := D)
  let _ := UniqueFactorizationMonoid.toStrongNormalizedGCDMonoid D
  obtain ⟨t, rfl⟩ := hJ
  by_cases! ht : ∀ x ∈ t, x = 0
  · exact ⟨0, by rw [span_singleton_eq_bot.2 rfl]; exact span_eq_bot.2 ht⟩
  obtain ⟨x₀, hx₀, hx₀'⟩ := ht
  obtain ⟨b, hb, hb1⟩ := Finset.extract_gcd (s := t) id ⟨x₀, hx₀⟩
  let g := t.gcd id
  have hg0 : g ≠ 0 := fun h0 => hx₀' (Finset.gcd_eq_zero_iff.1 h0 x₀ hx₀)
  have hspan : span (t : Set D) = span {g} * span (b '' (t : Set D)) := by
    rw [span_mul_span', Set.singleton_mul, Set.image_image]
    exact congrArg span ((Set.image_id _).symm.trans (Set.image_congr hb))
  have htop : span (b '' (t : Set D)) = ⊤ := by
    by_contra hne
    obtain ⟨q, hq, hle⟩ := exists_le_maximal _ hne
    obtain ⟨s, hs, f, hf, hdvd⟩ := h q hq
    obtain ⟨c, hc, rfl⟩ := mem_span_singleton_mul.1 (hspan.le hf)
    have hc0 : c ≠ 0 := by
      rintro rfl
      have h1 := hdvd x₀ (subset_span hx₀)
      rw [mul_zero, zero_dvd_iff, mul_eq_zero] at h1
      exact h1.elim (fun h2 => hs (h2 ▸ zero_mem q)) hx₀'
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hc0
    have h1 : (UniqueFactorizationMonoid.factors c).prod ∈ q :=
      (mul_unit_mem_iff_mem q u.isUnit).1 (hu.symm ▸ hle hc)
    obtain ⟨p, hp, hpq⟩ := (hq.isPrime.multiset_prod_mem_iff_exists_mem _).1 h1
    have hpr := UniqueFactorizationMonoid.prime_of_factor p hp
    refine hpr.not_isUnit (isUnit_of_dvd_one (hb1 ▸ Finset.dvd_gcd fun x hx => ?_))
    have h2 : g * c ∣ g * (s * b x) := by
      refine (hdvd x (subset_span hx)).trans (dvd_of_eq ?_)
      rw [mul_left_comm]
      exact congrArg (s * ·) (hb x hx)
    exact (hpr.dvd_or_dvd ((UniqueFactorizationMonoid.dvd_of_mem_factors hp).trans
      ((mul_dvd_mul_iff_left hg0).1 h2))).resolve_left fun h4 => hs (q.mem_of_dvd h4 hpq)
  exact ⟨g, by rw [hspan, htop, mul_top]⟩

open Polynomial

attribute [local instance] Polynomial.algebra Polynomial.isLocalization

variable {A : Type*} [CommRing A] [IsDomain A] {J : Ideal A[X]} {a φ : A}

/-- The generator near a maximal ideal. -/
theorem exists_local_generator (hJ : J.FG)
    (h : ∀ q : Ideal A[X], q.IsPrime → ∃ s ∉ q, ∃ f ∈ J, ∀ x ∈ J, f ∣ s * x)
    (h1 : ∃ j ∈ J, j.eval a = φ) (h2 : ∀ j ∈ J, φ ∣ j.eval a) (hφ : φ ≠ 0) (m : Ideal A)
    [m.IsMaximal] [UniqueFactorizationMonoid (Localization.AtPrime m)] :
    ∃ s ∉ m, ∃ p ∈ J, p.eval a = φ * s ∧ ∃ t ∉ m, ∀ x ∈ J, p ∣ C t * x := by
  let R := Localization.AtPrime m
  have : IsDomain R := IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
  have hinj : Function.Injective (algebraMap A R) :=
    IsLocalization.injective R m.primeCompl_le_nonZeroDivisors
  have hinj' : Function.Injective (algebraMap A[X] R[X]) := Polynomial.map_injective _ hinj
  have hloc : IsLocalization (m.primeCompl.map (C : A →+* A[X])) R[X] := inferInstance
  have heval (x : A[X]) : (algebraMap A[X] R[X] x).eval (algebraMap A R a) =
      algebraMap A R (x.eval a) := eval_map_apply _ _
  obtain ⟨Q, hQ⟩ := exists_span_eq_of_locally_principal (J := J.map (algebraMap A[X] R[X]))
    (hJ.map _) fun q hq => by
      have := hq.isPrime
      obtain ⟨s, hs, f, hf, hdvd⟩ := h (q.comap (algebraMap A[X] R[X])) inferInstance
      refine ⟨algebraMap _ _ s, hs, algebraMap _ _ f, mem_map_of_mem _ hf, fun x hx => ?_⟩
      obtain ⟨⟨⟨y, hy⟩, c⟩, hc⟩ := (IsLocalization.mem_map_algebraMap_iff
        (m.primeCompl.map (C : A →+* A[X])) R[X]).1 hx
      dsimp only at hc
      refine ((IsLocalization.map_units R[X] c).dvd_mul_right (b := algebraMap _ _ s * x)).1 ?_
      rw [mul_assoc, hc, ← map_mul]
      exact _root_.map_dvd _ (hdvd y hy)
  obtain ⟨⟨⟨p, hp⟩, _, s, hs, rfl⟩, hps⟩ := (IsLocalization.mem_map_algebraMap_iff
    (m.primeCompl.map (C : A →+* A[X])) R[X]).1 (hQ.ge (mem_span_singleton_self Q))
  dsimp only at hps
  obtain ⟨d, hd⟩ := h2 p hp
  have hunit : IsUnit (algebraMap A R d) := by
    obtain ⟨j, hj, hja⟩ := h1
    obtain ⟨e, he⟩ := mem_span_singleton.1 (hQ.le (mem_map_of_mem _ hj))
    have h3 := congrArg (eval (algebraMap A R a)) he
    have h4 := congrArg (eval (algebraMap A R a)) hps
    rw [heval, hja, eval_mul] at h3
    rw [eval_mul, heval, heval, hd, map_mul, eval_C] at h4
    refine isUnit_of_mul_isUnit_left (y := e.eval (algebraMap A R a)) ?_
    have h5 : algebraMap A R s = algebraMap A R d * e.eval (algebraMap A R a) := by
      refine mul_left_cancel₀ ((map_ne_zero_iff _ hinj).2 hφ) ?_
      rw [← mul_assoc, ← h4]
      conv_lhs => rw [h3]
      ring
    exact h5 ▸ IsLocalization.map_units R (⟨s, hs⟩ : m.primeCompl)
  refine ⟨d, fun h3 => (IsLocalization.AtPrime.isUnit_to_map_iff R m d).1 hunit h3, p, hp, hd, ?_⟩
  have h3 : ∀ x ∈ J, ∃ t ∉ m, p ∣ C t * x := fun x hx => by
    obtain ⟨e, he⟩ := mem_span_singleton.1 (hQ.le (mem_map_of_mem _ hx))
    obtain ⟨⟨e', _, t, ht, rfl⟩, hte⟩ := IsLocalization.surj
      (m.primeCompl.map (C : A →+* A[X])) e
    dsimp only at hte
    refine ⟨s * t, m.primeCompl.mul_mem hs ht, e', hinj' ?_⟩
    rw [C_mul, map_mul, map_mul, map_mul, he, ← hps, ← hte]
    ring
  obtain ⟨T, rfl⟩ := hJ
  choose! t ht htx using h3
  refine ⟨∏ x ∈ T, t x, m.primeCompl.prod_mem fun x hx => ht x (subset_span hx), fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    refine (htx x (subset_span hx)).trans (mul_dvd_mul_right ?_ x)
    exact _root_.map_dvd C (Finset.dvd_prod_of_mem t hx)
  | zero => rw [mul_zero]; exact dvd_zero p
  | add x y _ _ hx hy => rw [mul_add]; exact dvd_add hx hy
  | smul c x _ hx =>
    rw [smul_eq_mul, mul_left_comm]
    exact hx.mul_left c

/-- **An ideal of polynomials that is locally principal and whose values at one point form a
principal ideal is principal**, if the local rings of the coefficients are factorial. -/
theorem exists_span_eq_of_eval (hJ : J.FG)
    (h : ∀ q : Ideal A[X], q.IsPrime → ∃ s ∉ q, ∃ f ∈ J, ∀ x ∈ J, f ∣ s * x)
    (h1 : ∃ j ∈ J, j.eval a = φ) (h2 : ∀ j ∈ J, φ ∣ j.eval a) (hφ : φ ≠ 0)
    (hufd : ∀ (m : Ideal A) [m.IsMaximal], UniqueFactorizationMonoid (Localization.AtPrime m)) :
    ∃ P : A[X], P.eval a = φ ∧ J = span {P} := by
  have hloc (m : Ideal A) (hm : m.IsMaximal) :=
    have := hufd m
    exists_local_generator hJ h h1 h2 hφ m
  obtain ⟨m₀, hm₀⟩ := exists_maximal A
  obtain ⟨s₀, hs₀, p₀, hp₀, hps₀, t₀, ht₀, hpt₀⟩ := hloc m₀ hm₀
  have hne {b : A} {m : Ideal A} (hb : b ∉ m) : b ≠ 0 := fun h0 => hb (h0 ▸ zero_mem m)
  have huniq {s t : A} {p : A[X]} (hs : s ≠ 0) (hp : p ∈ J) (hps : p.eval a = φ * s) (ht : t ≠ 0)
      (hpt : ∀ x ∈ J, p ∣ C t * x) : C s * p₀ = C s₀ * p := by
    obtain ⟨e, he⟩ := hpt p₀ hp₀
    obtain ⟨e₀, he₀⟩ := hpt₀ p hp
    have hp0 : p₀ ≠ 0 := by
      rintro rfl
      rw [eval_zero, zero_eq_mul] at hps₀
      exact hps₀.elim hφ (hne hs₀)
    have h3 : e * e₀ = C (t * t₀) := by
      refine mul_left_cancel₀ hp0 ?_
      calc p₀ * (e * e₀) = (p₀ * e₀) * e := by ring
        _ = C t₀ * (p * e) := by rw [← he₀]; ring
        _ = p₀ * C (t * t₀) := by rw [← he, C_mul]; ring
    have h4 : e ∣ C (t * t₀) := ⟨e₀, h3.symm⟩
    have h5 : e.natDegree = 0 := by
      refine Nat.le_zero.1 ((natDegree_le_of_dvd h4 ?_).trans (natDegree_C _).le)
      exact C_ne_zero.2 (mul_ne_zero ht (hne ht₀))
    obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 h5
    have h6 := congrArg (eval a) he
    rw [eval_mul, eval_mul, eval_C, eval_C, hps₀, hps] at h6
    have h7 : t * s₀ = s * r := mul_left_cancel₀ hφ (by linear_combination h6)
    refine mul_left_cancel₀ (C_ne_zero.2 ht) ?_
    calc C t * (C s * p₀) = C s * (C t * p₀) := by ring
      _ = C (s * r) * p := by rw [he, C_mul]; ring
      _ = C t * (C s₀ * p) := by rw [← h7, C_mul]; ring
  have hI : comap (C : A →+* A[X]) ((span {C s₀} * J).colon {p₀}) = ⊤ := by
    by_contra hI
    obtain ⟨m, hm, hle⟩ := exists_le_maximal _ hI
    obtain ⟨s, hs, p, hp, hps, t, ht, hpt⟩ := hloc m hm
    refine hs (hle (Submodule.mem_colon_singleton.2 (mem_span_singleton_mul.2 ⟨p, hp, ?_⟩)))
    exact (huniq (hne hs) hp hps (hne ht) hpt).symm
  obtain ⟨P, hPJ, hP⟩ := mem_span_singleton_mul.1 (Submodule.mem_colon_singleton.1
    (show (1 : A) ∈ comap (C : A →+* A[X]) ((span {C s₀} * J).colon {p₀}) from hI ▸ trivial))
  rw [map_one, one_smul] at hP
  refine ⟨P, mul_left_cancel₀ (hne hs₀) ?_, le_antisymm (fun x hx => ?_)
    ((span_singleton_le_iff_mem J).2 hPJ)⟩
  · rw [← eval_C (a := s₀) (x := a), ← eval_mul, hP, eval_C, hps₀, mul_comm]
  have hI' : comap (C : A →+* A[X]) ((span {P}).colon {x}) = ⊤ := by
    by_contra hI'
    obtain ⟨m, hm, hle⟩ := exists_le_maximal _ hI'
    obtain ⟨s, hs, p, hp, hps, t, ht, hpt⟩ := hloc m hm
    refine ht (hle (Submodule.mem_colon_singleton.2 (mem_span_singleton.2 ?_)))
    refine Dvd.dvd.trans ⟨C s, ?_⟩ (hpt x hx)
    refine mul_left_cancel₀ (C_ne_zero.2 (hne hs₀)) ?_
    rw [← huniq (hne hs) hp hps (hne ht) hpt, ← hP]
    ring
  have h3 := Submodule.mem_colon_singleton.1
    (show (1 : A) ∈ comap (C : A →+* A[X]) ((span {P}).colon {x}) from hI' ▸ trivial)
  rwa [map_one, one_smul] at h3

end Ideal
