/-
Units of the local cyclotomic ring.
-/
import Canon.Lemmas.WRT.OhtsukiCongruence.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Units of `ℤ_(p)[ζ]`

A number congruent to a series whose constant term is a unit at `p` is a unit of `ℤ_(p)[ζ]`, the
ring being local: so congruences to such series can be inverted.

## Main results

* `CyclotomicAdic.IsCongr.inv_of_constantCoeff`
-/

noncomputable section

open Finset Polynomial

namespace CyclotomicAdic

variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ}

/-- For `z` in `ℤ_(p)[ζ]` the number `1 - p z` is a unit of that ring. -/
theorem exists_mul_one_sub_eq_one (hζ : IsPrimitiveRoot ζ p) {z : ℂ}
    (hz : z ∈ localAdjoin p ζ) : ∃ w ∈ localAdjoin p ζ, w * (1 - (p : ℂ) * z) = 1 := by
  obtain ⟨d, hd, hy⟩ := mem_localAdjoin.1 hz
  set e : ℂ := (d : ℂ) * (1 - (p : ℂ) * z) with he
  have hint : IsIntegral ℤ ((d : ℂ) * z) :=
    (adjoin_le_integralClosure (IsIntegral.of_pow hp.out.pos
      (by rw [hζ.pow_eq_one]; exact isIntegral_one))) hy
  obtain ⟨g, hg, hroot⟩ := hint
  set h : ℤ[X] := (g.scaleRoots (p : ℤ)).comp (C d - X) with hh
  have hae : aeval e h = 0 := by
    rw [hh, aeval_comp, map_sub, aeval_C, aeval_X,
      show algebraMap ℤ ℂ d - e = algebraMap ℤ ℂ p * ((d : ℂ) * z) by
        rw [he, algebraMap_int_eq, eq_intCast, eq_intCast]; push_cast; ring]
    exact scaleRoots_aeval_eq_zero hroot
  have hc : h.coeff 0 = (g.scaleRoots (p : ℤ)).eval d := by
    rw [coeff_zero_eq_eval_zero, hh, eval_comp]
    simp
  have hmod : ¬ (p : ℤ) ∣ h.coeff 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hc, ← eq_intCast (Int.castRingHom (ZMod p)),
      ← eval_map_apply, map_scaleRoots _ _ _ (by rw [hg.leadingCoeff, map_one]; exact one_ne_zero),
      map_natCast, ZMod.natCast_self, scaleRoots_zero]
    simp only [eq_intCast, (hg.map _).leadingCoeff, one_smul, eval_pow, eval_X]
    exact pow_ne_zero _ fun h0 => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).1 h0)
  have hq : e * aeval e h.divX + (h.coeff 0 : ℂ) = 0 := by
    have := hae
    rw [← X_mul_divX_add h, map_add, map_mul, aeval_X, aeval_C] at this
    simpa using this
  have h0 : (h.coeff 0 : ℂ) ≠ 0 := Int.cast_ne_zero.2 fun h0 => hmod (h0 ▸ dvd_zero _)
  refine ⟨-((d : ℂ) * aeval e h.divX) / (h.coeff 0 : ℂ), ⟨h.coeff 0, hmod, ?_⟩, ?_⟩
  · rw [mul_div_cancel₀ _ h0]
    refine Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ?_)
    have hem : e ∈ Algebra.adjoin ℤ {ζ} := by
      rw [he, mul_sub, mul_one, mul_left_comm]
      exact Subalgebra.sub_mem _ (Subalgebra.intCast_mem _ _)
        (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _) hy)
    have := Algebra.adjoin_mono (R := ℤ) (Set.singleton_subset_iff.2 hem)
      (aeval_mem_adjoin_singleton (R := ℤ) e (p := h.divX))
    rwa [Algebra.adjoin_eq] at this
  · rw [div_mul_eq_mul_div, div_eq_one_iff_eq h0]
    linear_combination -hq + aeval e h.divX * he

/-- A number congruent to a series with a constant term prime to `p` is not zero, and the
congruence can be inverted. -/
theorem IsCongr.inv_of_constantCoeff (hζ : IsPrimitiveRoot ζ p) {N : ℕ} (hN : 0 < N)
    {F : PowerSeries ℚ} {x : ℂ} (h : IsCongr p ζ N F x)
    (h0 : ¬ (p : ℤ) ∣ (PowerSeries.constantCoeff F).num) :
    x ≠ 0 ∧ IsCongr p ζ N F⁻¹ x⁻¹ := by
  set c := PowerSeries.constantCoeff F with hc
  have hc0 : c ≠ 0 := fun h => h0 (by simp [h])
  obtain ⟨-, y, hy, he⟩ := h.mono (M := 1) hN
  rw [partialSum, range_one, sum_singleton, pow_zero, mul_one, pow_one,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hc] at he
  set u : ℂ := -(((c⁻¹ : ℚ) : ℂ) * y) with hu
  have hum : u ∈ localAdjoin p ζ := neg_mem (mul_mem (ratCast_mem (isPIntegral_inv h0)) hy)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out
    (⟨ζ, Algebra.subset_adjoin (Set.mem_singleton ζ)⟩ : Algebra.adjoin ℤ ({ζ} : Set ℂ)) (-1)
  have hr' : (ζ - 1) ^ p = ζ ^ p + (-1) ^ p + (p : ℂ) * (ζ * (-1) * (r : ℂ)) := by
    have := congrArg Subtype.val hr
    push_cast at this
    linear_combination this
  obtain ⟨z, hz, hzp⟩ : ∃ z ∈ localAdjoin p ζ, (ζ - 1) ^ p = (p : ℂ) * z := by
    rcases eq_or_ne p 2 with rfl | hp2
    · refine ⟨1 + ζ * (-1) * (r : ℂ), add_mem (one_mem _) (adjoin_le_localAdjoin ?_), ?_⟩
      · exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Algebra.subset_adjoin rfl)
          (Subalgebra.neg_mem _ (Subalgebra.one_mem _))) r.2
      · rw [hr', hζ.pow_eq_one]; ring
    · refine ⟨ζ * (-1) * (r : ℂ), adjoin_le_localAdjoin ?_, ?_⟩
      · exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Algebra.subset_adjoin rfl)
          (Subalgebra.neg_mem _ (Subalgebra.one_mem _))) r.2
      · rw [hr', hζ.pow_eq_one, (hp.out.odd_of_ne_two hp2).neg_one_pow]; ring
  set S := ∑ i ∈ range p, ((ζ - 1) * u) ^ i with hS
  obtain ⟨w, hw, hw1⟩ := exists_mul_one_sub_eq_one hζ (mul_mem hz (pow_mem hum p))
  have hx : x * (((c⁻¹ : ℚ) : ℂ) * S * w) = 1 := by
    have hxc : x * ((c⁻¹ : ℚ) : ℂ) = 1 - (ζ - 1) * u := by
      rw [sub_eq_iff_eq_add'.1 he, hu, Rat.cast_inv]
      have : (c : ℂ) ≠ 0 := Rat.cast_ne_zero.2 hc0
      field_simp
      ring
    have hgeo : (1 - (ζ - 1) * u) * S = 1 - (p : ℂ) * (z * u ^ p) := by
      rw [hS, mul_neg_geom_sum, mul_pow, hzp, mul_assoc]
    linear_combination (S * w) * hxc + w * hgeo + hw1
  have hx0 : x ≠ 0 := left_ne_zero_of_mul_eq_one hx
  refine ⟨hx0, h.inv h0 hx0 ?_⟩
  rw [inv_eq_of_mul_eq_one_right hx]
  exact mul_mem (mul_mem (ratCast_mem (isPIntegral_inv h0))
    (sum_mem fun i _ => pow_mem (mul_mem self_sub_one_mem hum) i)) hw

end CyclotomicAdic
