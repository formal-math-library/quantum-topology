import Canon.Other.Proofs.Lemmas.Algebra.SeriesEnd
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.PrefixTwist
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Parameter
import Canon.Other.Proofs.Lemmas.QuantumGroup.PowerTwist

/-!
# The full twist of a formal deformation on highest vectors

Where an isomorphism carries the exchanges after the bracketed exchange to a braiding at
neighbouring factors of a tensor power, the full twist of the first factors by that braiding acts
on a vector whose coefficients are highest vectors of one weight with Casimir values at the places
by the formal exponential of half the difference of the Casimir values.

## Main results

* `Canon.FiniteType.KZ.prefixTwist_apply_of_coeff_highest`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.FiniteType.KZ

open SerreAlgebra QuantumGroup WeightRepresentation

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I} {V : Type} [AddCommGroup V]
  [Module ℂ V] [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V]
  [FiniteDimensional ℂ V] {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} {N m : ℕ} {μ : I → ℤ}
  {c : Fin N → ℚ} {q : (PowerSeries ℂ)ˣ} {Y : WeightRepresentation D.weightLattice q}
  {b : Y.tensor Y ⟶ Y.tensor Y}

/-- The full twist on a vector with coefficients highest of weight `μ`. -/
theorem prefixTwist_apply_of_coeff_highest (hD : D.IsFiniteType) (ht : IsStandardCasimir D t)
    (hq : IsQuasitriangularTensor t) {Φ : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 3))ˣ}
    {R : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ} (h : IsHexagonPair R Φ)
    (hR : R.val = halfExp t)
    (J : (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin N, V)) ≃ₗ[PowerSeries ℂ] (Y.tensorPower N).space)
    (hJ : ∀ (i : ℕ) (hi : i < N - 1) (z : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin N, V)),
      J (seriesEnd ℂ _ (PowerSeries.C (exchange V (⟨i, hi⟩ : Fin (N - 1))) *
          seriesAction V N (bracketedExchange Φ R N i).val) z) =
        (pairSeq b N i).toLinearMap (J z))
    (hm : m ≤ N) {z : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin N, V)}
    (hμ : ∀ p i, blockLie D V ({a | (a : ℕ) < m} : Finset (Fin N)) (genH ℂ (Matrix.of D.a) i)
      (tensorCoeff ℂ _ p z) = (μ i : ℂ) • tensorCoeff ℂ _ p z)
    (hE : ∀ p i, blockLie D V ({a | (a : ℕ) < m} : Finset (Fin N)) (genE ℂ (Matrix.of D.a) i)
      (tensorCoeff ℂ _ p z) = 0)
    (hc : ∀ p (a : Fin N), (a : ℕ) < m →
      actProduct (placeLie (D.lieAlgebra ℂ) V a) t (tensorCoeff ℂ _ p z) =
        (c a : ℂ) • tensorCoeff ℂ _ p z) :
    (prefixTwist b N m).toLinearMap (J z) =
      (formalExp (((D.casimirValue μ - ∑ a ∈ ({a | (a : ℕ) < m} : Finset (Fin N)), c a) / 2 : ℚ) :
          ℂ) :
        PowerSeries ℂ) • J z := by
  classical
  let B : ℕ → PowerSeries (Module.End ℂ (⨂[ℂ] _ : Fin N, V)) := fun i =>
    if hi : i < N - 1 then PowerSeries.C (exchange V (⟨i, hi⟩ : Fin (N - 1))) *
      seriesAction V N (bracketedExchange Φ R N i).val else 1
  let φ : PowerSeries (Module.End ℂ (⨂[ℂ] _ : Fin N, V)) →*
      Module.End (PowerSeries ℂ) (Y.tensorPower N).space :=
    ((LinearEquiv.conjAlgEquiv (PowerSeries ℂ) J).toAlgHom.toRingHom.comp
      (seriesEnd ℂ _).toRingHom).toMonoidHom
  have hφ : ((List.range m).map (doubleCrossing fun i => endHom (Y.tensorPower N)
      (pairSeq b N i))).prod = φ ((List.range m).map (doubleCrossing B)).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i hi => map_doubleCrossing B φ i fun j hj => ?_
    rw [List.mem_range] at hi
    refine LinearMap.ext fun y => ?_
    obtain ⟨y, rfl⟩ := J.surjective y
    have hj' : j < N - 1 := by omega
    simp only [B, dif_pos hj']
    refine (hJ j hj' y).symm.trans ?_
    exact congrArg (fun w => J (seriesEnd ℂ _ _ w)) (J.symm_apply_apply y).symm
  have hend : endHom (Y.tensorPower N) (prefixTwist b N m) =
      φ ((List.range m).map (doubleCrossing B)).prod := by
    rw [← hφ, prefixTwist, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ =>
      (map_doubleCrossing (pairSeq b N) (endHom (Y.tensorPower N)).toRingHom.toMonoidHom i
        fun j _ => rfl).symm
  refine (LinearMap.congr_fun hend (J z)).trans ?_
  change J (seriesEnd ℂ _ _ (J.symm (J z))) = _
  rw [J.symm_apply_apply, ← map_smul]
  refine congrArg J (tensorCoeff_ext fun p => ?_)
  rw [tensorCoeff_seriesEnd, tensorCoeff_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_prod_doubleCrossing_exchange_apply hD ht hq h hR (fun i hi => dif_pos hi) hm
    (hμ s.2) (hE s.2) (hc s.2)]
  congr 1
  simp [formalExp, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]

end Canon.FiniteType.KZ

end
