import Canon.Lemmas.QuantumGroup.LusztigRep.RibbonLaurent
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The braiding and twist of the data over the field of fractions of the Laurent polynomials

Over an integral domain in which `2 ≠ 0` and `q` is not a root of unity there is exactly one pair
of a braiding and a ribbon structure with the values of given data; the field of fractions of
`ℤ[T, T⁻¹]` is such a domain for the image of `q = T ^ d`.
-/

universe u

open CategoryTheory QuantumGroup
open scoped LaurentPolynomial

namespace StandardForms.SkeinBaseChange

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- Over an integral domain in which `2 ≠ 0` and `q` is not a root of unity there is exactly one
pair of a braiding with the values of the data and of a ribbon structure for it with the values
of the data. -/
theorem existsUnique_ribbonPair {k : Type u} [CommRing k] [IsDomain k] {q : kˣ}
    (D : RibbonDatum G k q) (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ∃! R : BraidedCategory (FreeLusztigRep G k q) ×
        (𝟭 (FreeLusztigRep G k q) ≅ 𝟭 (FreeLusztigRep G k q)),
      letI := R.1
      FreeLusztigRep.IsRMatrixBraiding D ∧ FreeLusztigRep.IsRibbonTwist D R.2 := by
  obtain ⟨C, θ, h⟩ := D.exists_isRMatrixBraiding_isRibbonTwist_of_isDomain h2 hq
  refine ⟨(C, θ), h, ?_⟩
  rintro ⟨C', θ'⟩ h'
  obtain rfl : C' = C := D.isRMatrixBraiding_unique h2 hq C' C h'.1 h.1
  obtain rfl : θ' = θ := D.isRibbonTwist_unique h2 hq θ' θ h'.2 h.2
  rfl

/-- In the field of fractions of the Laurent polynomials `2 ≠ 0`. -/
theorem fractionRing_two_ne_zero : (2 : FractionRing ℤ[T;T⁻¹]) ≠ 0 := by
  rw [← map_ofNat (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) 2]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
    RibbonDatum.laurentPolynomial_two_ne_zero

/-- The image in the field of fractions of the parameter `q = T ^ d` is not a root of unity. -/
theorem fractionRing_parameter_pow_ne_one {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum G ℤ[T;T⁻¹] q)
    (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (n : ℕ) (hn : n ≠ 0) :
    Units.map (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) :
      ℤ[T;T⁻¹] →* FractionRing ℤ[T;T⁻¹]) q ^ n ≠ 1 := by
  rw [← map_pow, ← map_one (Units.map (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) :
    ℤ[T;T⁻¹] →* FractionRing ℤ[T;T⁻¹]))]
  exact fun h => D.pow_ne_one_of_qRoot_eq_T hD n hn
    (Units.map_injective (IsFractionRing.injective _ _) h)

end StandardForms.SkeinBaseChange
