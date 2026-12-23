import Canon.Lemmas.MainEquivalence.Frame.CharacteristicCriterion
import Canon.Lemmas.MainEquivalence.Frame.CharacteristicPullback
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Rules for the covectors of modules with a differential frame

## Main results

* `DifferentialFrame.IsCharacteristic.of_exact`: exact sequences.
* `DifferentialFrame.IsCharacteristic.restrict`: restriction to a smaller ring of constants.
* `DifferentialFrame.exists_isCharacteristic_of_nontrivial`: a module that is not zero has a
  covector over a field.
-/

noncomputable section

open MvPolynomial

universe u

namespace DifferentialFrame

variable {R : Type u} {D : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  {M N L : Type*} [AddCommGroup M] [Module D M] [AddCommGroup N] [Module D N] [AddCommGroup L]
  [Module D L] {K K' : Type*} [CommRing K] [IsDomain K] [CommRing K'] [IsDomain K'] {q : R →+* K}
  {η : Fin n → K}

/-- Covectors do not depend on the domain in which they have their values. -/
theorem isCharacteristic_comp_iff {φ : K →+* K'} (hφ : Function.Injective φ) :
    Φ.IsCharacteristic M (φ.comp q) (φ ∘ η) ↔ Φ.IsCharacteristic M q η := by
  have h : PrimeSpectrum.comap (eval₂Hom (φ.comp q) (φ ∘ η)) ⊥ =
      PrimeSpectrum.comap (eval₂Hom q η) ⊥ := by
    have h1 : eval₂Hom (φ.comp q) (φ ∘ η) = φ.comp (eval₂Hom q η) := by ext <;> simp
    ext p
    rw [h1]
    exact map_eq_zero_iff φ hφ
  rw [IsCharacteristic, h, IsCharacteristic]

/-- **Exact sequences**: a covector of the middle term is one of an outer term. -/
theorem IsCharacteristic.of_exact [IsNoetherianRing R] (h : Φ.IsCharacteristic M q η)
    {f : N →ₗ[D] M} {g : M →ₗ[D] L} (hfg : Function.Exact f g) :
    Φ.IsCharacteristic N q η ∨ Φ.IsCharacteristic L q η :=
  characteristicPrimes_subset_of_exact f g hfg h

/-- **Restriction to a smaller ring** with the same fields: covectors restrict. -/
theorem IsCharacteristic.restrict {R' D' : Type*} [CommRing R'] [Ring D'] [Module D' M]
    {Ψ : DifferentialFrame R' D' n} {σ : R' →+* R} {δ : D' →+* D}
    (hσ : ∀ r, δ (Ψ.coeff r) = Φ.coeff (σ r)) (hop : ∀ i, δ (Ψ.op i) = Φ.op i)
    (hM : ∀ (P : D') (x : M), P • x = δ P • x) (h : Φ.IsCharacteristic M q η) :
    Ψ.IsCharacteristic M (q.comp σ) η := by
  have hnf (s : MvPolynomial (Fin n) R') : δ (Ψ.nf s) = Φ.nf (MvPolynomial.map σ s) := by
    induction s using MvPolynomial.induction_on with
    | C r => rw [nf_C, map_C, nf_C, hσ]
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]
    | mul_X s i hs => rw [nf_mul_X, map_mul, hs, hop, map_mul, map_X, nf_mul_X]
  have hcoeff {s : MvPolynomial (Fin n) R'} (α : Fin n →₀ ℕ)
      (hα : MvPolynomial.coeff α (MvPolynomial.map σ s) ≠ 0) : MvPolynomial.coeff α s ≠ 0 :=
    fun h0 => hα (by rw [coeff_map, h0, map_zero])
  by_contra hn
  refine notMem_characteristicPrimes_iff.2 (fun x => ?_) h
  obtain ⟨a, P, hP, hPη, hPx⟩ := notMem_characteristicPrimes_iff.1 hn x
  obtain ⟨s, rfl⟩ := Ψ.nf.surjective P
  rw [mem_orderLT, AddEquiv.symm_apply_apply, mem_polyLT] at hP
  refine ⟨a, Φ.nf (MvPolynomial.map σ s), Φ.nf_mem_orderLT (mem_polyLT.2 fun α hα =>
    hP α (hcoeff α hα)), fun h0 => hPη ?_, by rw [← hnf, ← hM, hPx]⟩
  have h1 : Φ.symbol a (Φ.nf (MvPolynomial.map σ s)) =
      MvPolynomial.map σ (Ψ.symbol a (Ψ.nf s)) := by
    ext α
    rw [symbol_apply, symbol_apply, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
      coeff_homogeneousComponent, coeff_map, coeff_map, coeff_homogeneousComponent, apply_ite σ,
      map_zero]
  change eval₂ (q.comp σ) η _ = 0
  rw [← eval₂_map]
  exact (congrArg (eval₂ q η) h1).symm.trans h0

/-- **A module that is not zero has a covector** over a field. -/
theorem exists_isCharacteristic_of_nontrivial [Nontrivial M] :
    ∃ (K : Type u) (_ : Field K) (q : R →+* K) (η : Fin n → K), Φ.IsCharacteristic M q η := by
  obtain ⟨P, hP⟩ := Set.nonempty_iff_ne_empty.2 fun h =>
    not_subsingleton M ((characteristicPrimes_eq_empty_iff (Φ := Φ)).1 h)
  let π := algebraMap (MvPolynomial (Fin n) R) P.asIdeal.ResidueField
  refine ⟨P.asIdeal.ResidueField, inferInstance, π.comp C, fun i => π (X i), ?_⟩
  have h1 : eval₂Hom (π.comp C) (fun i => π (X i)) = π := by ext <;> simp
  have h2 : PrimeSpectrum.comap π ⊥ = P :=
    PrimeSpectrum.ext (P.asIdeal.ker_algebraMap_residueField)
  rwa [IsCharacteristic, h1, h2]

end DifferentialFrame

end
