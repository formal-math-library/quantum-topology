import Canon.AlgebraicGeometry.Birational.PositiveVariety
import Canon.Lemmas.AlgebraicGeometry.PositiveChart
import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas.Widening.FurtherChecks3

/-!
# The charts of a positive scheme, as charts of a positive variety

The library states the positive atlas of Fock and Goncharov twice: `PositiveAtlas`, with charts
from the standard torus `𝔾_m^n` over `ℚ` and quotients of Laurent polynomials with non-negative
rational coefficients, and `PositiveVariety`, with charts from the tori of arbitrary lattices and
quotients of sums of characters with natural numbers as coefficients. This file proves that the
two laws of a `PositiveAtlas` give the two laws of a `PositiveVariety` with the same charts, and
that the positive fractions of a chart are the same in both forms: denominators are cleared.
-/

noncomputable section

namespace AlgebraicGeometry.PositiveSchemeCharts

open CategoryTheory AddMonoidAlgebra PositiveChart PositiveAtlasFurtherChecks3

variable {n : ℕ} {X : Scheme.{0}} [IrreducibleSpace X]

/-- The two forms of the coordinates of a chart from the standard torus agree: the pullback of a
Laurent polynomial by the inverse of the chart. -/
theorem coordinates_eq_coordinateHom (ψ : (standardTorus n).PartialIso X) :
    ψ.coordinates = ψ.coordinateHom := by
  unfold Scheme.PartialIso.coordinates Scheme.PartialIso.coordinateHom
  congr 1
  apply Spec.map_injective
  rw [Spec.map_preimage]
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = ψ.symm.toRationalMap.fromFunctionField :=
    ⟨_, Spec.map_preimage _⟩
  rw [← hφ, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

/-- An element of `ℚ[Λ]` whose coefficients are natural numbers is a sum of characters. -/
theorem exists_ratSum_eq {Λ : Type} [AddCommGroup Λ] {c : AddMonoidAlgebra ℚ Λ}
    (hc : ∀ m, ∃ k : ℕ, c.coeff m = k) : ∃ a : AddMonoidAlgebra ℕ Λ, ratSum Λ a = c := by
  have h0 : (0 : ℚ).num.toNat = 0 := by rw [Rat.num_zero]; rfl
  refine ⟨.ofCoeff (c.coeff.mapRange (fun q => q.num.toNat) h0), ?_⟩
  ext m
  obtain ⟨k, hk⟩ := hc m
  rw [ratSum, coeff_mapRingHom, coeff_ofCoeff, Finsupp.mapRange_apply, hk]
  simp

/-- In a chart every non-zero Laurent polynomial is an invertible rational function. -/
theorem isUnit_coordinateHom (ψ : (standardTorus n).PartialIso X)
    {a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)} (ha : a ≠ 0) : IsUnit (ψ.coordinateHom a) := by
  have hne : ψ.coordinateHom a ≠ 0 := fun h0 =>
    ha (ψ.coordinateHom_injective (h0.trans (map_zero _).symm))
  obtain ⟨b, hb⟩ := ψ.isField_functionField.mul_inv_cancel hne
  exact IsUnit.of_mul_eq_one b hb

/-- **Denominators are cleared.** In the coordinates of a chart from the standard torus, the
quotients of two non-zero Laurent polynomials with non-negative rational coefficients are the
quotients of two non-empty sums of characters with natural numbers as coefficients. -/
theorem isPositiveFraction_coordinates_iff (ψ : (standardTorus n).PartialIso X)
    (f : X.functionField) :
    IsPositiveFraction ψ.coordinates f ↔ ∃ a b : AddMonoidAlgebra ℕ (Fin n →₀ ℤ),
      a ≠ 0 ∧ b ≠ 0 ∧ f * ψ.characterSum b = ψ.characterSum a := by
  rw [isPositiveFraction_iff_exists_nat, coordinates_eq_coordinateHom]
  constructor
  · rintro ⟨a, b, ha, hb, hac, hbc, -, h⟩
    obtain ⟨a', rfl⟩ := exists_ratSum_eq hac
    obtain ⟨b', rfl⟩ := exists_ratSum_eq hbc
    exact ⟨a', b', fun h0 => ha (by rw [h0, map_zero]), fun h0 => hb (by rw [h0, map_zero]), h⟩
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨ratSum _ a, ratSum _ b,
      fun h0 => ha (ratSum_injective _ (by rw [h0, map_zero])),
      fun h0 => hb (ratSum_injective _ (by rw [h0, map_zero])),
      fun m => ⟨a.coeff m, by rw [ratSum, coeff_mapRingHom]; rfl⟩,
      fun m => ⟨b.coeff m, by rw [ratSum, coeff_mapRingHom]; rfl⟩,
      isUnit_coordinateHom ψ fun h0 => hb (ratSum_injective _ (by rw [h0, map_zero])), h⟩

/-- The first law: an open set of the standard torus which contains the locus where a non-zero
Laurent polynomial with non-negative rational coefficients does not vanish contains the locus
where some non-empty sum of characters does not vanish. -/
theorem exists_basicOpen_le {U : (standardTorus n).Opens}
    (h : ∃ g : AddMonoidAlgebra ℚ (Fin n →₀ ℤ), g ≠ 0 ∧ (∀ m, 0 ≤ g.coeff m) ∧
      (standardTorus n).basicOpen ((Scheme.ΓSpecIso _).inv.hom g) ≤ U) :
    ∃ g : AddMonoidAlgebra ℕ (Fin n →₀ ℤ), g ≠ 0 ∧
      PrimeSpectrum.basicOpen (mapRingHom (Fin n →₀ ℤ) (Nat.castRingHom ℚ) g) ≤ U := by
  obtain ⟨g, hg, hgc, hle⟩ := h
  obtain ⟨a, b, ha, -, hac, -, -, hab⟩ :=
    (isPositiveFraction_iff_exists_nat (RingHom.id (AddMonoidAlgebra ℚ (Fin n →₀ ℤ))) g).1
      ⟨g, 1, hg, one_ne_zero, hgc, coeff_one_nonneg n, by rw [map_one]; exact isUnit_one,
        by rw [map_one, mul_one]; rfl⟩
  obtain ⟨a', rfl⟩ := exists_ratSum_eq hac
  refine ⟨a', fun h0 => ha (by rw [h0, map_zero]), le_trans ?_ hle⟩
  have e : ratSum (Fin n →₀ ℤ) a' = g * b := hab.symm
  rw [basicOpen_eq_of_affine]
  change PrimeSpectrum.basicOpen (ratSum (Fin n →₀ ℤ) a') ≤ PrimeSpectrum.basicOpen g
  rw [e, PrimeSpectrum.basicOpen_mul]
  exact inf_le_left

/-- The second law: every character of the torus of a chart of a positive atlas is, in every
chart, a quotient of two non-empty sums of characters. -/
theorem exists_characterSum_mul_eq (A : PositiveAtlas X n) (α β : A.Index) (v : Fin n →₀ ℤ) :
    ∃ a b : AddMonoidAlgebra ℕ (Fin n →₀ ℤ), a ≠ 0 ∧ b ≠ 0 ∧
      (A.chart β).characterSum (single v 1) * (A.chart α).characterSum b =
        (A.chart α).characterSum a := by
  have e : (A.chart β).characterSum (single v 1) = (A.chart β).coordinates (single v 1) := by
    rw [coordinates_eq_coordinateHom]
    change (A.chart β).coordinateHom (ratSum _ (single v 1)) = _
    rw [ratSum_single, Nat.cast_one]
  rw [e]
  exact (isPositiveFraction_coordinates_iff (A.chart α) _).1
    (isPositiveFraction_coordinates_single A α β v)

/-- The first law, conversely: the locus where a non-empty sum of characters does not vanish is
the locus where a non-zero Laurent polynomial with non-negative coefficients does not vanish. -/
theorem exists_nonneg_basicOpen_le {U : (standardTorus n).Opens}
    (h : ∃ g : AddMonoidAlgebra ℕ (Fin n →₀ ℤ), g ≠ 0 ∧
      PrimeSpectrum.basicOpen (mapRingHom (Fin n →₀ ℤ) (Nat.castRingHom ℚ) g) ≤ U) :
    ∃ g : AddMonoidAlgebra ℚ (Fin n →₀ ℤ), g ≠ 0 ∧ (∀ m, 0 ≤ g.coeff m) ∧
      (standardTorus n).basicOpen ((Scheme.ΓSpecIso _).inv.hom g) ≤ U := by
  obtain ⟨g, hg, hle⟩ := h
  refine ⟨ratSum _ g, fun h0 => hg (ratSum_injective _ (by rw [h0, map_zero])), fun m => ?_, ?_⟩
  · rw [ratSum, coeff_mapRingHom]
    exact Nat.cast_nonneg _
  · rw [basicOpen_eq_of_affine]
    exact hle

/-- The second law, conversely: a coordinate of the standard torus of a chart `ψ'` which is, in
the chart `ψ`, a quotient of two non-empty sums of characters is a positive fraction there. -/
theorem isPositiveFraction_coordinates_of_characterSum {ψ ψ' : (standardTorus n).PartialIso X}
    {v : Fin n →₀ ℤ}
    (h : ∃ a b : AddMonoidAlgebra ℕ (Fin n →₀ ℤ), a ≠ 0 ∧ b ≠ 0 ∧
      ψ'.characterSum (single v 1) * ψ.characterSum b = ψ.characterSum a) :
    IsPositiveFraction ψ.coordinates (ψ'.coordinates (single v 1)) := by
  have e : ψ'.characterSum (single v 1) = ψ'.coordinates (single v 1) := by
    rw [coordinates_eq_coordinateHom]
    change ψ'.coordinateHom (ratSum _ (single v 1)) = _
    rw [ratSum_single, Nat.cast_one]
  rw [← e]
  exact (isPositiveFraction_coordinates_iff ψ _).2 h

end AlgebraicGeometry.PositiveSchemeCharts

end
