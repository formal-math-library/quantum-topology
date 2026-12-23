/-
Lemmas only: ideals whose tangent vectors are velocities of formal curves.
-/
import Canon.Lemmas.RingTheory.GenericPrime
import Canon.Lemmas.Unicity.Density
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Tangent vectors and formal curves

An affine scheme over an algebraically closed field of characteristic zero is reduced at the generic
point of a component if, on a dense open part of this component, each tangent vector is the velocity
of a formal curve in the scheme.

## Main definition

* `PowerSeries.firstOrder`: the terms of degree at most one of a power series.

## Main result

* `Ideal.exists_forall_mul_mem_of_powerSeries`
-/

open PowerSeries nonZeroDivisors

/-- The terms of degree at most one of a power series, as a dual number. -/
noncomputable def PowerSeries.firstOrder (k : Type*) [CommRing k] : k⟦X⟧ →ₐ[k] DualNumber k where
  toFun f := .inl (constantCoeff f) + .inr (coeff 1 f)
  map_one' := by simp [coeff_one]
  map_mul' f g := by ext <;> simp [coeff_one_mul, mul_comm, add_comm]
  map_zero' := by simp
  map_add' f g := by ext <;> simp
  commutes' r := by simp [TrivSqZeroExt.algebraMap_eq_inl']

namespace Ideal

/-- **An ideal is prime at a generic point** if the tangent vectors at many points are velocities of
formal curves. -/
theorem exists_forall_mul_mem_of_powerSeries {k A : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {J p : Ideal A} (hp : p ∈ J.minimalPrimes)
    {d : A} (hd : d ∉ p) (h : ∀ F : A →ₐ[k] DualNumber k, J ≤ RingHom.ker F → (F d).fst ≠ 0 →
      ∃ Φ : A →ₐ[k] k⟦X⟧, J ≤ RingHom.ker Φ ∧ (firstOrder k).comp Φ = F) :
    ∃ f ∉ p, ∀ a ∈ p, f * a ∈ J := by
  classical
  have : p.IsPrime := hp.1.1
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let B := A ⧸ p
  let E := FractionRing B
  have hB : Function.Injective (algebraMap B E) := IsFractionRing.injective B E
  have hE (a : A) : algebraMap A E a = algebraMap B E (Quotient.mk p a) := rfl
  -- the component has a part that lies on no other component
  obtain ⟨g, hg, hg'⟩ : ∃ g ∉ p, ∀ q ∈ J.minimalPrimes, q ≠ p → g ∈ q := by
    have h₁ (q : Ideal A) : ∃ g ∉ p, q ∈ J.minimalPrimes → q ≠ p → g ∈ q := by
      by_contra! h₂
      have h₃ := h₂ 1 p.one_notMem
      have h₄ : q ≤ p := fun x hx => by_contra fun hx' => (h₂ x hx').2.2 hx
      exact h₃.2.1 (h₄.antisymm (hp.2 h₃.1.1 h₄))
    choose g hg hg' using h₁
    have hfin := J.finite_minimalPrimes_of_isNoetherianRing A
    exact ⟨∏ q ∈ hfin.toFinset, g q, p.primeCompl.prod_mem fun q _ => hg q, fun q hq hne =>
      q.mem_of_dvd (Finset.dvd_prod_of_mem g (hfin.mem_toFinset.2 hq)) (hg' q hq hne)⟩
  refine exists_forall_mul_mem_of_derivation (k := k) (E := E) ?_ hp.1.2 fun D hD a ha => ?_
  · ext a
    rw [RingHom.mem_ker, hE, map_eq_zero_iff _ hB, Quotient.eq_zero_iff_mem]
  -- the derivation has values in the coordinate ring, up to a denominator
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset B⁰ (s.image D)
  have hmul (x y : A) (v w : B) (hv : algebraMap B E v = b • D x)
      (hw : algebraMap B E w = b • D y) :
      algebraMap B E (Quotient.mk p x * w + Quotient.mk p y * v) = b • D (x * y) := by
    rw [D.leibniz, smul_add, smul_comm b, smul_comm b, ← hv, ← hw, Algebra.smul_def,
      Algebra.smul_def, map_add, map_mul, map_mul, hE, hE]
  have hv (a : A) : ∃ v : B, algebraMap B E v = b • D a := by
    have ha : a ∈ Algebra.adjoin k (s : Set A) := hs ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact hb _ (Finset.mem_image_of_mem D ha)
    | algebraMap r => exact ⟨0, by rw [D.map_algebraMap, smul_zero, map_zero]⟩
    | add a a' _ _ h h' =>
      obtain ⟨v, hv⟩ := h
      obtain ⟨v', hv'⟩ := h'
      exact ⟨v + v', by rw [map_add, hv, hv', map_add, smul_add]⟩
    | mul a a' _ _ h h' =>
      obtain ⟨v, hv⟩ := h
      obtain ⟨v', hv'⟩ := h'
      exact ⟨_, hmul _ _ _ _ hv hv'⟩
  choose v hv using hv
  have hv₀ {x : A} : v x = 0 ↔ D x = 0 := by
    rw [← map_eq_zero_iff _ hB, hv]
    exact smul_eq_zero_iff_right (nonZeroDivisors.ne_zero b.2)
  by_contra ha'
  obtain ⟨j, hj⟩ := Unicity.exists_algHom_apply_ne_zero (k := k)
    (mul_ne_zero (mul_ne_zero (mt Quotient.eq_zero_iff_mem.1 hd) (mt Quotient.eq_zero_iff_mem.1 hg))
      (mt hv₀.1 ha'))
  rw [map_mul, map_mul] at hj
  let F : A →ₐ[k] DualNumber k :=
    { toFun := fun x => .inl (j (Quotient.mk p x)) + .inr (j (v x))
      map_one' := by simp [hv₀.2 D.map_one_eq_zero]
      map_mul' := fun x y => by
        rw [← hB ((hmul _ _ _ _ (hv x) (hv y)).trans (hv _).symm)]
        ext <;> simp [mul_comm]
      map_zero' := by simp [hv₀.2 (map_zero D)]
      map_add' := fun x y => by
        have h₁ : v (x + y) = v x + v y := hB (by rw [map_add, hv, hv, hv, map_add, smul_add])
        ext <;> simp [h₁]
      commutes' := fun r => by
        rw [hv₀.2 (D.map_algebraMap r), map_zero, TrivSqZeroExt.inr_zero, add_zero,
          TrivSqZeroExt.algebraMap_eq_inl']
        exact congrArg _ (j.commutes r) }
  have hF (x) : (F x).fst = j (Quotient.mk p x) ∧ (F x).snd = j (v x) := by simp [F]
  obtain ⟨Φ, hΦ, hΦF⟩ := h F (fun x hx => RingHom.mem_ker.2 <| TrivSqZeroExt.ext
    ((hF x).1.trans (by rw [Quotient.eq_zero_iff_mem.2 (hp.1.2 hx), map_zero]; rfl))
    ((hF x).2.trans (by rw [hv₀.2 (hD x hx), map_zero]; rfl)))
      ((hF d).1.trans_ne (left_ne_zero_of_mul (left_ne_zero_of_mul hj)))
  have hΦF (x) : constantCoeff (Φ x) = j (Quotient.mk p x) ∧ coeff 1 (Φ x) = j (v x) := by
    rw [← (hF x).1, ← (hF x).2, ← hΦF]
    simp [firstOrder]
  -- the curve lies on the component
  have := RingHom.ker_isPrime Φ
  obtain ⟨q, hq, hqΦ⟩ := exists_minimalPrimes_le hΦ
  obtain rfl : q = p := by
    by_contra hqp
    refine right_ne_zero_of_mul (left_ne_zero_of_mul hj) ?_
    rw [← (hΦF g).1, RingHom.mem_ker.1 (hqΦ (hg' q hq hqp)), map_zero]
  refine right_ne_zero_of_mul hj ?_
  rw [← (hΦF a).2, RingHom.mem_ker.1 (hqΦ ha), map_zero]

end Ideal
