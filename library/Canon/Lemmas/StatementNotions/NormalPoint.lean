/-
Fractions that are integral are regular at normal points.
-/
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Integral fractions at normal points

Let `G` in an extension `A` of the commutative ring `B` be integral over `B` and satisfy `D G = N`
with `D` and `N` in `B`. Where the local ring of `B` is an integrally closed domain, the fraction
`N / D` is regular.

## Main results

* `StatementNotions.exists_mul_eq_mul_of_isIntegral`
-/

namespace StatementNotions

open Polynomial

variable {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]

/-- A fraction `N / D` of elements of `B` that has a value `G` integral over `B` in an extension is
regular at each point at which the local ring is an integrally closed domain. -/
theorem exists_mul_eq_mul_of_isIntegral (hinj : Function.Injective (algebraMap B A)) {N D : B}
    {G : A} (hG : IsIntegral B G) (h : algebraMap B A D * G = algebraMap B A N)
    (P : Ideal B) [P.IsPrime] [IsDomain (Localization.AtPrime P)]
    [IsIntegrallyClosed (Localization.AtPrime P)] :
    ∃ f g : B, g ∉ P ∧ g * N = f * D := by
  obtain ⟨p, hp, hp0⟩ := hG
  have hroot : (scaleRoots p D).eval N = 0 := by
    refine hinj ?_
    rw [map_zero, ← eval₂_at_apply, ← h, scaleRoots_eval₂_mul, hp0, mul_zero]
  let S := Localization.AtPrime P
  let Q := FractionRing S
  have hS : ((p.map (algebraMap B S)).scaleRoots (algebraMap B S D)).eval (algebraMap B S N) =
      0 := by
    rw [← map_scaleRoots _ _ _ (by simp [hp.leadingCoeff]), eval_map_algebraMap, aeval_def,
      eval₂_at_apply, hroot, map_zero]
  have key : ∃ s : S, s * algebraMap B S D = algebraMap B S N := by
    by_cases hD : algebraMap B S D = 0
    · refine ⟨0, ?_⟩
      rw [hD, scaleRoots_zero, (hp.map _).leadingCoeff, one_smul, eval_pow, eval_X] at hS
      rw [zero_mul, eq_zero_of_pow_eq_zero hS]
    · have hD' : algebraMap S Q (algebraMap B S D) ≠ 0 := by
        simpa using hD
      set z : Q := algebraMap S Q (algebraMap B S N) / algebraMap S Q (algebraMap B S D) with hz
      have hzi : IsIntegral S z := by
        refine ⟨p.map (algebraMap B S), hp.map _, ?_⟩
        have h1 := congrArg (algebraMap S Q) hS
        rw [map_zero, ← eval₂_at_apply, ← mul_div_cancel₀ (algebraMap S Q (algebraMap B S N)) hD',
          scaleRoots_eval₂_mul] at h1
        exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hD')
      obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.1 hzi
      refine ⟨s, IsFractionRing.injective S Q ?_⟩
      rw [map_mul, hs, hz, div_mul_cancel₀ _ hD']
  obtain ⟨s, hs⟩ := key
  obtain ⟨⟨f, g⟩, hfg⟩ := IsLocalization.surj P.primeCompl s
  have h2 : algebraMap B S (g * N) = algebraMap B S (f * D) := by
    rw [map_mul, map_mul, ← hs, ← hfg]
    ring
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl S).1 h2
  exact ⟨c * f, c * g, (c * g).2, by rw [mul_assoc, hc, mul_assoc]⟩

end StatementNotions
