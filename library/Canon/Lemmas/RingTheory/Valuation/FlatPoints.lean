/-
Points of faithfully flat algebras over local domains with values in valuation rings.
-/
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Points of flat algebras in valuation rings

A faithfully flat algebra over a local domain has a point over a larger valuation ring.

## Main results

* `LanglandsStatement.exists_valuationSubring_of_faithfullyFlat`: this point.
-/

universe u

namespace LanglandsStatement

/-- **Points in valuation rings**: a faithfully flat algebra over a local domain maps to a valuation
ring that contains the domain and dominates it. -/
theorem exists_valuationSubring_of_faithfullyFlat (R : Type*) {T : Type u} [CommRing R] [IsDomain R]
    [IsLocalRing R] [CommRing T] [Algebra R T] [Module.FaithfullyFlat R T] :
    ∃ (K : Type u) (_ : Field K) (V : ValuationSubring K) (φ : T →+* V),
      Function.Injective (φ.comp (algebraMap R T)) ∧ IsLocalHom (φ.comp (algebraMap R T)) := by
  obtain ⟨Q, hQ⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := T)
    (IsLocalRing.closedPoint R)
  have hQo : Q.asIdeal.LiesOver (IsLocalRing.maximalIdeal R) :=
    ⟨(congrArg PrimeSpectrum.asIdeal hQ).symm⟩
  obtain ⟨P, hPQ, hP, hPo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal R)) Q.asIdeal
    (bot_le (a := IsLocalRing.maximalIdeal R))
  have h0 (t : T) (ht : t ∉ P) : algebraMap T P.ResidueField t ≠ 0 := fun h ↦
    ht (Ideal.algebraMap_residueField_eq_zero.1 h)
  let f : Localization.AtPrime Q.asIdeal →+* P.ResidueField :=
    IsLocalization.lift (M := Q.asIdeal.primeCompl) (g := algebraMap T P.ResidueField)
      fun y ↦ (h0 y fun h ↦ y.2 (hPQ h)).isUnit
  obtain ⟨V, h, hV⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨P.ResidueField, inferInstance, V, (f.codRestrict V.toSubring h).comp
    (algebraMap T (Localization.AtPrime Q.asIdeal)), ?_, ⟨fun r hr ↦ ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun r hr ↦ ?_
    have h1 : algebraMap T P.ResidueField (algebraMap R T r) = 0 := by
      rw [← IsLocalization.lift_eq (M := Q.asIdeal.primeCompl)
        (S := Localization.AtPrime Q.asIdeal)]
      exact congrArg Subtype.val hr
    have h2 : algebraMap R T r ∈ P := Ideal.algebraMap_residueField_eq_zero.1 h1
    have h3 : r ∈ P.under R := h2
    rwa [← hPo.over] at h3
  · have h1 := hV.map_nonunit _ hr
    by_contra h2
    have h3 : algebraMap R T r ∈ Q.asIdeal := by
      have h4 : r ∈ IsLocalRing.maximalIdeal R := h2
      rwa [hQo.over] at h4
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q.asIdeal) Q.asIdeal
      _).1 h1 h3

end LanglandsStatement
