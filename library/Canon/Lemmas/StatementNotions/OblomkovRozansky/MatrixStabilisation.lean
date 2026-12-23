/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorDegrees
import Canon.OblomkovRozansky.KoszulMatrices

/-!
# Koszul matrices are stabilisations of their equations

A factorization presented by a Koszul matrix is a stabilisation of the Koszul complex of its
equations: after exchanging the columns of the rows in which they stand first, the equations are
contracted.  No correction lowers the degree in that complex, as regular functions have no negative
degree in `t`.  So whatever holds for all stabilisations holds for the unit and the crossings.

## Main results

* `FurtherTheory.KoszulPresentation.isKoszulStabilisation`.
* `OblomkovRozansky.IsKoszulMatrixFactorization.isKoszulStabilisation`.
* `OblomkovRozansky.isUnitFactorization_unitMatrixFactorization` and the same for the crossings.
-/

noncomputable section

open MatrixFactorization FurtherTheory

namespace OblomkovRozansky

section

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι] {a b : ι → S.Point → ℂ}
  {χ : ι → StrongGroup G n ℓ → ℂˣ} {X : MixedFactorization S F}

/-- No correction with forms lowers the exterior degree or ends at the bottom. -/
theorem IsKoszulMatrixFactorization.correction_eq_zero {χ₀ : StrongGroup G n ℓ → ℂˣ} {p₀ : ℕ}
    (h : IsKoszulMatrixFactorization a b χ χ₀ p₀ X) :
    ∃ e : Module.Basis (Finset ι) ℂ X.carrier,
      (∀ h A, X.rep h (e A) = ((χ₀ (strongProj G n ℓ h) *
        ∏ k ∈ A, χ k (strongProj G n ℓ h) : ℂˣ) : ℂ) • e A) ∧
      (∀ A, X.sign (e A) = (-1 : ℂ) ^ (p₀ + A.card) • e A) ∧
      (∀ z A A', e.repr (X.diff ∅ z (e A)) A' = koszulCoeff a z A A' + koszulCoeff b z A' A) ∧
      ∀ T, T ≠ ∅ → ∀ z A A', A'.card < A.card ∨ A' = ∅ →
        e.repr (X.diff T z (e A)) A' = 0 := by
  obtain ⟨-, e, he, hs, hd, c, hone, hmore⟩ := h
  simp only [FurtherTheory.derivationCoeff_eq_extInt] at hone
  exact ⟨e, he, hs, hd, correction_eq_zero_of_changes hone hmore⟩

/-- Exchanging the columns of the rows in `R`, and reading the generators of the others dually,
presents the factorization by a Koszul matrix, if the product over `R` is even and invariant. -/
theorem IsKoszulMatrixFactorization.exists_koszulPresentation {χ₀ : StrongGroup G n ℓ → ℂˣ}
    {p₀ : ℕ} (h : IsKoszulMatrixFactorization a b χ χ₀ p₀ X) {R : Finset ι}
    (hχ : ∀ s, χ₀ s * ∏ k ∈ R, χ k s = 1) (hp : Even (p₀ + R.card)) :
    ∃ P : KoszulPresentation (fun k => if k ∈ R then a k else b k)
      (fun k => if k ∈ R then b k else a k)
      (weightAction fun k => if k ∈ R then χ k else (χ k)⁻¹) X, P.IsNormalised R := by
  obtain ⟨e, he, hs, hd, hT⟩ := h.correction_eq_zero
  exact exists_koszulPresentation_of_basis he hs hd hT hχ hp

/-- The factorization of a Koszul matrix stabilises the Koszul complex of its first column. -/
theorem IsKoszulMatrixFactorization.isKoszulStabilisation {χ₀ : StrongGroup G n ℓ → ℂˣ} {p₀ : ℕ}
    (h : IsKoszulMatrixFactorization a b χ χ₀ p₀ X) : IsKoszulStabilisation a χ χ₀ p₀ X :=
  let ⟨_, he, hs, hd, hT⟩ := h.correction_eq_zero
  isKoszulStabilisation_of_basis he hs hd hT

end

section

variable {n ℓ : ℕ} {F : (configurationSpace n ℓ).Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι]
  {a b : ι → (configurationSpace n ℓ).Point → ℂ} {χ : ι → StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ}
  {X : MixedFactorization (configurationSpace n ℓ) F}

/-- A presented factorization stabilises the Koszul complex of its equations, if these have
generators of degree `1` in `t`.  The set `R` consists of the rows with the equation in the first
column. -/
theorem _root_.FurtherTheory.KoszulPresentation.isKoszulStabilisation
    (P : KoszulPresentation a b (weightAction χ) X) (R : Finset ι)
    (hχ : ∀ k μ, (if k ∈ R then χ k else (χ k)⁻¹) (scalingElement n ℓ μ) = μ) :
    IsKoszulStabilisation (fun k => if k ∈ R then a k else b k)
      (fun k => if k ∈ R then χ k else (χ k)⁻¹) (fun s => ∏ k ∈ R, (χ k s)⁻¹) R.card X := by
  obtain ⟨e, -, he, hs, hd, -⟩ := P.exists_basis R
  exact isKoszulStabilisation_of_basis he hs hd fun T hT =>
    correction_eq_zero_of_degrees (fun s A => by
      simpa only [strongProj_strongIncl] using he (strongIncl _ n ℓ s) A) hχ hT

end

variable {n : ℕ}

/-- A factorization with the matrix of the unit is a unit. -/
theorem HasUnitMatrix.isUnitFactorization
    {X : MixedFactorization (configurationSpace n 2) (potential n)} (h : HasUnitMatrix X) :
    IsUnitFactorization X := by
  obtain ⟨β, P, -⟩ := h
  have hP := P.isKoszulStabilisation (framedRoots n) fun k μ => by
    by_cases h : k ∈ framedRoots n <;> simp [h, unitWeight_eq, unitRowWeight_scalingElement]
  rw [IsUnitFactorization]
  convert hP using 1
  · funext k z
    by_cases h : k.copy = 0 <;> simp [h, mem_framedRoots, unitRow]
  · funext k
    by_cases h : k ∈ framedRoots n <;> simp [h, unitWeight_eq]
  · funext s
    rw [Finset.prod_inv_distrib, eq_inv_iff_mul_eq_one, ← unitBottom_mul_prod s]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [unitWeight_eq, if_pos hk]
  · exact card_framedRoots.symm

/-- A factorization with the matrix of a crossing, shifted by `(qt)⁻¹`, is a negative crossing. -/
theorem HasCrossingMatrix.isNegativeCrossing {i : Fin (n - 1)}
    {X : MixedFactorization (configurationSpace n 2) (potential n)}
    (h : HasCrossingMatrix i X) : IsNegativeCrossing i
      ((characterTwist ((scaleCharacter _ n 2 * muCharacter _ n 2).comp (strongProj _ n 2))
        (mul_mem scaleCharacter_mem muCharacter_mem).2.1).obj X) := by
  obtain ⟨β, P, -⟩ := h
  have hi : crossingRoots i = insert (crossingRoot i) (framedRoots n) := by
    ext k
    simp [mem_crossingRoots, mem_framedRoots, or_comm]
  have hn : crossingRoot i ∉ framedRoots n := by simp [mem_framedRoots, crossingRoot]
  have hP := (P.isKoszulStabilisation (crossingRoots i) fun k μ => by
    by_cases h : k ∈ crossingRoots i <;>
      simp [h, crossingWeight_eq, crossingRowWeight_scalingElement]).twist
        (twistCharacter ((scaleCharacter _ n 2 * muCharacter _ n 2).comp (strongProj _ n 2))
          (mul_mem scaleCharacter_mem muCharacter_mem).2.1)
  rw [IsNegativeCrossing, characterTwist_obj]
  convert hP using 1
  · funext k z
    by_cases h : k = crossingRoot i
    · simp [h, mem_crossingRoots]
    · by_cases h' : k.copy = 0 <;> simp [h, h', mem_crossingRoots, crossingRow, unitRow]
  · funext k
    by_cases h : k ∈ crossingRoots i <;> simp [h, crossingWeight_eq]
  · funext s
    have h0 : ∏ k ∈ framedRoots n, (crossingWeight i k s)⁻¹ = unitBottom s := by
      rw [Finset.prod_inv_distrib, inv_eq_iff_mul_eq_one, mul_comm, ← unitBottom_mul_prod s]
      congr 1
      exact Finset.prod_congr rfl fun k hk => by
        rw [crossingWeight, if_neg (by rintro rfl; exact hn hk), unitWeight_eq, if_pos hk]
    rw [hi, Finset.prod_insert hn, h0, crossingWeight, if_pos rfl, crossingBottom]
    refine Units.ext ?_
    simp [twistCharacter, strongProj_strongIncl]
    field_simp
  · rw [hi, Finset.card_insert_of_notMem hn, card_framedRoots]

theorem isUnitFactorization_unitMatrixFactorization (n : ℕ) :
    IsUnitFactorization (unitMatrixFactorization n) :=
  (exists_hasUnitMatrix n).choose_spec.isUnitFactorization

/-- The negative crossing is the shift of a factorization with the matrix of a crossing. -/
theorem exists_shift_eq_negativeCrossingFactorization (i : Fin (n - 1)) :
    ∃ X, HasCrossingMatrix i X ∧
      (characterTwist ((scaleCharacter _ n 2 * muCharacter _ n 2).comp (strongProj _ n 2))
        (mul_mem scaleCharacter_mem muCharacter_mem).2.1).obj X = negativeCrossingFactorization i :=
  ⟨_, (exists_hasCrossingMatrix i).choose_spec, characterTwist_comm _ _ _⟩

/-- The positive crossing is a twist of the negative one. -/
theorem twist_negativeCrossingFactorization (i : Fin (n - 1)) :
    (negativeCrossingFactorization i).twist (positiveCharacter i) =
      positiveCrossingFactorization i := by
  refine twist_twist_of_mul_eq_one (positiveCrossingFactorization i) (χ :=
    FurtherTheory.twistCharacter _ (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _)))
      (ψ := positiveCharacter i) fun g => ?_
  show copyEntry _ 0 (leftStrand i) g * (copyEntry _ 1 (rightStrand i) g)⁻¹ *
    ((copyEntry _ 0 (leftStrand i) g)⁻¹ * copyEntry _ 1 (rightStrand i) g) = 1
  rw [mul_mul_mul_comm, mul_inv_cancel, inv_mul_cancel, one_mul]

theorem isNegativeCrossing_negativeCrossingFactorization (i : Fin (n - 1)) :
    IsNegativeCrossing i (negativeCrossingFactorization i) := by
  obtain ⟨X, hX, e⟩ := exists_shift_eq_negativeCrossingFactorization i
  exact e ▸ hX.isNegativeCrossing

theorem isPositiveCrossing_positiveCrossingFactorization (i : Fin (n - 1)) :
    IsPositiveCrossing i (positiveCrossingFactorization i) :=
  twist_negativeCrossingFactorization i ▸
    (isNegativeCrossing_negativeCrossingFactorization i).twist_positiveCharacter

end OblomkovRozansky
