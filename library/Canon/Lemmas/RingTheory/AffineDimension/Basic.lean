/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RingTheory.AffineDimension.Integral
import Canon.Lemmas.RingTheory.Jacobian.PointDimension
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal

/-!
# Dimension theory of affine domains

For a domain `A` of finite type over a field `k` the Krull dimension is the transcendence degree,
all maximal ideals have that height, and the height of a prime ideal and the dimension of its
quotient add up to the dimension of `A`.

## Main results

* `Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim`
* `Algebra.FiniteType.height_eq_ringKrullDim_of_isMaximal`
* `Algebra.FiniteType.height_add_ringKrullDim_quotient`
-/

open MvPolynomial

namespace Algebra.FiniteType

variable (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A]

/-- A ring that is integral over a polynomial subring in `s` variables has dimension `s`. -/
theorem ringKrullDim_eq_of_integral_inj {s : ℕ} (g : MvPolynomial (Fin s) k →ₐ[k] A)
    (hg : Function.Injective g) (hgi : g.toRingHom.IsIntegral) : ringKrullDim A = s := by
  let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hgi⟩
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hg
  rw [Algebra.IsIntegral.ringKrullDim_eq (R := MvPolynomial (Fin s) k),
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_fin]

/-- A domain that is integral over a polynomial subring in `s` variables has transcendence
degree `s`. -/
theorem trdeg_eq_of_integral_inj [IsDomain A] {s : ℕ} (g : MvPolynomial (Fin s) k →ₐ[k] A)
    (hg : Function.Injective g) (hgi : g.toRingHom.IsIntegral) : Algebra.trdeg k A = s := by
  let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hgi⟩
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hg
  have h := lift_trdeg_add_eq k (MvPolynomial (Fin s) k) A
  rw [trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A := A), MvPolynomial.trdeg_of_isDomain,
    Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_natCast, Cardinal.lift_zero,
    add_zero] at h
  exact Cardinal.lift_eq_nat_iff.1 h.symm

/-- The transcendence degree of an affine domain is a natural number, equal to its Krull
dimension. -/
theorem exists_natCast_eq_trdeg_and_ringKrullDim [IsDomain A] [Algebra.FiniteType k A] :
    ∃ n : ℕ, Algebra.trdeg k A = n ∧ ringKrullDim A = n := by
  obtain ⟨s, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg k A
  exact ⟨s, trdeg_eq_of_integral_inj k g hg hgi, ringKrullDim_eq_of_integral_inj k g hg hgi⟩

/-- An affine domain of transcendence degree `n` has Krull dimension `n`. -/
theorem ringKrullDim_eq_of_trdeg_eq [IsDomain A] [Algebra.FiniteType k A] {n : ℕ}
    (h : Algebra.trdeg k A = n) : ringKrullDim A = n := by
  obtain ⟨m, h1, h2⟩ := exists_natCast_eq_trdeg_and_ringKrullDim k (A := A)
  rw [h1] at h
  rw [h2, Nat.cast_injective h]

/-- An algebra of finite type over a field has finite Krull dimension, unless it is zero. -/
theorem exists_natCast_eq_ringKrullDim [Nontrivial A] [Algebra.FiniteType k A] :
    ∃ n : ℕ, ringKrullDim A = n := by
  obtain ⟨s, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg k A
  exact ⟨s, ringKrullDim_eq_of_integral_inj k g hg hgi⟩

/-- Every maximal ideal of an affine domain has height the dimension of the domain. -/
theorem height_eq_ringKrullDim_of_isMaximal [IsDomain A] [Algebra.FiniteType k A]
    (m : Ideal A) [m.IsMaximal] : (m.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨s, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg k A
  rw [ringKrullDim_eq_of_integral_inj k g hg hgi]
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hgi⟩
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hg
  have : (m.under (MvPolynomial (Fin s) k)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal m
  rw [Ideal.height_eq_height_of_liesOver_of_isIntegral (m.under (MvPolynomial (Fin s) k)) m,
    MvPolynomial.height_eq_natCard_of_isMaximal, Nat.card_fin]
  rfl

/-- A prime of height one in a polynomial ring over a field cuts the dimension down by one. -/
theorem ringKrullDim_quotient_add_one_mvPolynomial {s : ℕ}
    (q : Ideal (MvPolynomial (Fin s) k)) [q.IsPrime] (hq : q.height = 1) :
    ringKrullDim (MvPolynomial (Fin s) k ⧸ q) + 1 = s := by
  obtain ⟨f, hfq, hf⟩ :=
    Ideal.IsPrime.exists_mem_prime_of_ne_bot ‹q.IsPrime› (Ideal.ne_bot_of_height_eq_one hq)
  have hfP : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  obtain rfl : Ideal.span {f} = q := by
    refine Ideal.eq_of_le_of_height_le (I := Ideal.span {f})
      ((Ideal.span_singleton_le_iff_mem q).2 hfq) ?_
    rw [hq, Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot,
      Ideal.span_singleton_eq_bot]
    exact hf.ne_zero
  refine le_antisymm ?_ ?_
  · refine (ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hf.ne_zero)).trans_eq ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
      Nat.card_fin]
  · obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hfP.ne_top
    have h := Ideal.height_le_ringKrullDim_quotient_add_one (p := m)
      (hle (Ideal.mem_span_singleton_self f))
    rwa [MvPolynomial.height_eq_natCard_of_isMaximal, Nat.card_fin] at h

/-- A prime of height one in an affine domain cuts the dimension down by one. -/
theorem ringKrullDim_quotient_add_one [IsDomain A] [Algebra.FiniteType k A]
    (p : Ideal A) [p.IsPrime] (hp : p.height = 1) :
    ringKrullDim (A ⧸ p) + 1 = ringKrullDim A := by
  obtain ⟨s, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg k A
  rw [ringKrullDim_eq_of_integral_inj k g hg hgi]
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hgi⟩
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hg
  rw [Algebra.IsIntegral.ringKrullDim_quotient_eq p (p.under (MvPolynomial (Fin s) k))]
  refine ringKrullDim_quotient_add_one_mvPolynomial k _ ?_
  rw [← Ideal.height_eq_height_of_liesOver_of_isIntegral (p.under (MvPolynomial (Fin s) k)) p, hp]

/-- **Height plus dimension of the quotient is the dimension**, in an affine domain. -/
theorem height_add_ringKrullDim_quotient [IsDomain A] [Algebra.FiniteType k A]
    (p : Ideal A) [p.IsPrime] :
    (p.height : WithBot ℕ∞) + ringKrullDim (A ⧸ p) = ringKrullDim A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (p.height_ne_top (Ideal.IsPrime.ne_top ‹_›))
  rw [← hn]
  induction n generalizing p with
  | zero =>
    obtain rfl : p = ⊥ := Ideal.height_eq_zero_iff_eq_bot.1 hn.symm
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)]
    simp
  | succ n ih =>
    obtain ⟨q, hqP, hqp, hqn⟩ : ∃ q : Ideal A, q.IsPrime ∧ q < p ∧ q.height = n := by
      have h : ¬ p.height ≤ n := by
        rw [← hn]
        exact_mod_cast (by omega : ¬ n + 1 ≤ n)
      rw [Ideal.height_le_iff] at h
      push Not at h
      obtain ⟨q, hqP, hqp, hq⟩ := h
      refine ⟨q, hqP, hqp, le_antisymm ?_ hq⟩
      have h1 := Ideal.height_strict_mono_of_isPrime (I := q) hqp
      rw [← hn] at h1
      rwa [Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (ENat.natCast_ne_top n)] at h1
    have hih := ih q hqn.symm
    have : Algebra.FiniteType k (A ⧸ q) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k q) (Ideal.Quotient.mkₐ_surjective k q)
    have hmapP : (p.map (Ideal.Quotient.mk q)).IsPrime :=
      Ideal.isPrime_map_quotientMk_of_isPrime hqp.le
    have hcomap : (p.map (Ideal.Quotient.mk q)).comap (Ideal.Quotient.mk q) = p := by
      simp [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, hqp.le]
    have hone : (p.map (Ideal.Quotient.mk q)).height = 1 := by
      refine le_antisymm ?_ ?_
      · rw [← Nat.cast_one, Ideal.height_le_iff]
        intro Q hQ hQlt
        rw [Nat.cast_one, Order.lt_one_iff, Ideal.height_eq_zero_iff_eq_bot]
        by_contra hQ0
        have h1 : q < Q.comap (Ideal.Quotient.mk q) := by
          have h1 := (Ideal.orderEmbeddingOfSurjective (Ideal.Quotient.mk q)
            Ideal.Quotient.mk_surjective).strictMono (bot_lt_iff_ne_bot.2 hQ0)
          change (⊥ : Ideal (A ⧸ q)).comap (Ideal.Quotient.mk q) < _ at h1
          rwa [← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h1
        have h2 : Q.comap (Ideal.Quotient.mk q) < p := by
          have h2 := (Ideal.orderEmbeddingOfSurjective (Ideal.Quotient.mk q)
            Ideal.Quotient.mk_surjective).strictMono hQlt
          change _ < (p.map (Ideal.Quotient.mk q)).comap (Ideal.Quotient.mk q) at h2
          rwa [hcomap] at h2
        have h3 := Ideal.height_strict_mono_of_isPrime (I := q) h1
        have h4 := Ideal.height_strict_mono_of_isPrime (I := Q.comap (Ideal.Quotient.mk q)) h2
        rw [hqn] at h3
        rw [← hn] at h4
        have h5 := (Order.add_one_le_of_lt h3).trans_lt h4
        simp at h5
      · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
        intro h0
        rw [h0, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hcomap
        exact hqp.ne hcomap
    have h1 := ringKrullDim_quotient_add_one k _ hone
    rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hqp.le)] at h1
    rw [← hih, ← h1, Nat.cast_add, Nat.cast_one]
    push_cast
    abel

end Algebra.FiniteType
