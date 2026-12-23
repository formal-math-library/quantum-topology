import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Valuation rings over flat algebras

A valuation ring is dominated by a valuation ring over a flat algebra that has a point over its
closed point.  So an element of the fractions lies in the ring if it does over the algebra.

## Main results

* `ValuationSubring.exists_comap_le_of_flat`
-/

universe u

/-- **A valuation ring is dominated by one over a flat algebra** that has a point over its closed
point. -/
theorem ValuationSubring.exists_comap_le_of_flat {K S : Type u} [Field K] [CommRing S]
    (V : ValuationSubring K) {g : V →+* S} (hg : g.Flat) (Q : PrimeSpectrum S)
    (hQ : PrimeSpectrum.comap g Q = IsLocalRing.closedPoint V) :
    ∃ (K' : Type u) (_ : Field K') (j : K →+* K') (ψ : S →+* K') (V' : ValuationSubring K'),
      (∀ x, ψ (g x) = j x) ∧ (∀ s, ψ s ∈ V') ∧ V'.comap j ≤ V := by
  let _ := g.toAlgebra
  have : Module.Flat V S := hg
  have hQ' : Q.asIdeal.comap g = IsLocalRing.maximalIdeal V := congrArg PrimeSpectrum.asIdeal hQ
  have : Q.asIdeal.LiesOver (IsLocalRing.maximalIdeal V) := ⟨hQ'.symm⟩
  obtain ⟨P, hP, _, h₀⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal V))
    (q := IsLocalRing.maximalIdeal V) Q.asIdeal bot_le
  let ψ : S →+* FractionRing (S ⧸ P) := (algebraMap (S ⧸ P) _).comp (Ideal.Quotient.mk P)
  have hψ (s : S) : ψ s = 0 ↔ s ∈ P :=
    (FaithfulSMul.algebraMap_eq_zero_iff (S ⧸ P) (FractionRing (S ⧸ P))).trans
      Ideal.Quotient.eq_zero_iff_mem
  have hi : Function.Injective (ψ.comp g) := (injective_iff_map_eq_zero _).2 fun x hx => by
    have : x ∈ P.under V := (hψ _).1 hx
    rwa [← h₀.over] at this
  obtain ⟨V', h₁, h₂⟩ := Ideal.image_subset_nonunits_valuationSubring
    (Q.asIdeal.map ψ.rangeRestrict) fun h => by
      obtain ⟨q, hq, h₁⟩ := (Ideal.mem_map_iff_of_surjective _ ψ.rangeRestrict_surjective).1
        ((Ideal.eq_top_iff_one _).1 h)
      refine Q.2.ne_top ((Ideal.eq_top_iff_one _).2 ((sub_sub_self q 1) ▸ sub_mem hq (hP ?_)))
      exact (hψ _).1 (by rw [map_sub, map_one, sub_eq_zero]; exact congrArg Subtype.val h₁)
  have hj (x : V) : ψ (g x) = IsFractionRing.lift hi (x : K) :=
    (IsFractionRing.lift_algebraMap hi x).symm
  refine ⟨_, inferInstance, IsFractionRing.lift hi, ψ, V', hj, fun s => h₁ ⟨s, rfl⟩, fun x hx => ?_⟩
  by_contra h
  have hx₀ : x ≠ 0 := fun e => h (e ▸ V.zero_mem)
  let y : V := ⟨x⁻¹, (V.mem_or_inv_mem x).resolve_left h⟩
  have hy : g y ∈ Q.asIdeal := by
    change y ∈ Q.asIdeal.comap g
    rw [hQ', IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff, isUnit_iff_exists_inv]
    rintro ⟨z, hz⟩
    exact h ((eq_of_inv_mul_eq_one (congrArg Subtype.val hz) : x = z) ▸ z.2)
  have h₃ : ψ (g y) ∈ V'.nonunits :=
    h₂ ⟨ψ.rangeRestrict (g y), Ideal.mem_map_of_mem _ hy, rfl⟩
  rw [hj, ValuationSubring.mem_nonunits_iff] at h₃
  have h₄ := mul_lt_one_of_lt_of_le h₃ ((V'.valuation_le_one_iff _).2 hx)
  rw [← map_mul, ← map_mul, inv_mul_cancel₀ hx₀, map_one, map_one] at h₄
  exact h₄.false
