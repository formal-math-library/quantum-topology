import Canon.Lemmas.MainEquivalence.Frame.KoszulSymbol.Final
import Canon.Lemmas.MainEquivalence.Koszul.CohomologyGrowth
import Canon.Lemmas.MainEquivalence.Torsors.CharacterFibres
import Canon.Lemmas.MainEquivalence.Vacuum.WeightedKoszul

/-!
# The top coefficients of modules on which a field acts

The coefficients of a module at a character of weighted coordinates are the cohomology of the Koszul
complex of their operators. If the top coefficient is not zero for one character, then the covectors
at the origin of all characters belong to the characteristic variety.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_forall_sum_operator_ne`: the top of the complex.
* `SatakeTheory.CoarseFunctor.Joint.isCharacteristic_of_not_exactAt`: the covectors.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry Koszul

namespace SatakeTheory.CoarseFunctor.Joint

variable {k R K : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Field K] [Algebra k K]
  {n : ℕ} {c : CoordinateSystem k R (Fin n)} {W : c.differentialFrame.WeightedCoordinates k}
  {M : ModuleCat.{u} (differentialOperators k R)} (β : K →ₐ[k] End M)

open ModuleCat in
/-- Where the complex is not exact at the top, the operators do not generate the module. -/
theorem exists_forall_sum_operator_ne (h : ¬ (weightedKoszul W M).ExactAt 0) :
    ∃ v : M, ∀ c : Fin n → M, ∑ i, W.operator i • c i ≠ v := by
  by_contra! h'
  refine h ((exactAt_koszulComplex_iff _ _ rfl).2 fun a ha ↦ ?_)
  obtain ⟨c, hc⟩ := h' (a Finset.univ)
  obtain ⟨w, -, hw⟩ := exists_deriv_eq_single (W.toEnd M) c
  refine ⟨w, hw.trans (funext fun t ↦ ?_)⟩
  obtain rfl | ht := eq_or_ne t Finset.univ
  · exact (Pi.single_eq_same _ _).trans hc
  · rw [Pi.single_eq_of_ne ht, (mem_cocycles.1 ha).2 t fun h ↦ ht ?_]
    rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
    omega

/-- **Coefficients other than zero**: if the top coefficient is not zero for one character, then all
characters are covectors at the origin. -/
theorem isCharacteristic_of_not_exactAt [Module ℚ M]
    (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) (h : ¬ (weightedKoszul W M).ExactAt 0)
    {ε : R →ₐ[k] k} (hε : ∀ i, ε (W.coord i) = 0) {η : Fin n → k}
    (hη : ∀ i, W.weight i ≠ 1 → η i = 0) :
    c.IsCharacteristic β (Algebra.TensorProduct.productMap (AlgHom.id k K)
      ((Algebra.ofId k K).comp ε)).toRingHom fun i ↦ algebraMap k K (η i) := by
  let := coefficientModule β
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  rw [← W.eulerEnd_withCoefficients β] at hE
  obtain ⟨v, hv⟩ := exists_forall_sum_operator_ne h
  refine (W.withCoefficients K).isCharacteristic_of_forall_ne hE (v := v) (fun c h ↦ hv c ?_)
    (Algebra.TensorProduct.productLeftAlgHom (AlgHom.id K K) ((Algebra.ofId k K).comp ε))
    (fun i ↦ ?_) fun i hi ↦ ?_
  · rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [W.operator_withCoefficients, tmul_smul_coefficientModule, map_one]
    rfl
  · refine (Algebra.TensorProduct.lift_tmul ..).trans ?_
    rw [map_one, one_mul, AlgHom.comp_apply, hε, map_zero]
  · rw [hη i hi, map_zero]

end SatakeTheory.CoarseFunctor.Joint

end
