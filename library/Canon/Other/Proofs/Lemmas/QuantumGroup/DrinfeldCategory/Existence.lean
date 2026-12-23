import Canon.Other.Proofs.Lemmas.FiniteType.KZ.DrinfeldSeries
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.Category
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.SeriesOperators
import Canon.Other.Proofs.Lemmas.QuantumGroup.NormalisedForm
import Canon.Other.Proofs.QuantumGroup.RootDatum.Reductive

/-!
# The Drinfeld category exists

For a nondegenerate invariant symmetric form on the character lattice of a reductive root datum
and a Drinfeld series `Φ`, the values `Φ(ℏ t₁₂, ℏ t₂₃)` and `exp (ℏ t / 2)` at the Casimir tensor
act on weight representations at parameter one as the constraints of the Drinfeld category.

## Main results

* `Canon.WeightRepresentation.exists_isDrinfeldCategory`
* `Canon.RootDatum.IsNormalisedForm.exists_isDrinfeldCategory`
-/

noncomputable section

open scoped TensorProduct
open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxSynthPendingDepth 3

namespace Canon.WeightRepresentation

open FiniteType EnvelopingPower SerreAlgebra

attribute [local instance] endAlgebra endAlgebra_isScalarTower

universe u v

section Values

variable {k : Type u} [Field k] [CharZero k] {I : Type} [DecidableEq I] [Fintype I]
  {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ X) (hD : D.IsFiniteType)
  (U V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))
  (s : (D.lieAlgebra k × (ι → k)) ⊗[k] (D.lieAlgebra k × (ι → k)))

/-- A tensor in the first two of three legs acts on the left factor. -/
theorem tripleEval_placeTwo_zero_one :
    tripleEval b hD U V W (placeTwo 0 1 s) =
      (pairEval b hD U V (placeTwo 0 1 s)).rTensor W.space := by
  rw [← (BraidedPair.legMap_placeTwo (k := k) s).2.2.2.1]
  refine AlgHom.congr_fun (φ₁ := (tripleEval b hD U V W).comp (legMap ![some 0, some 1, none]))
    (φ₂ := rightFactor.comp (pairEval b hD U V)) (algHom_ext_leg fun i x => ?_) _
  fin_cases i <;>
    simp [legMap_apply_leg, tripleEval_leg b hD, pairEval_leg (b := b) (hD := hD),
      Finset.sum_filter, Fin.sum_univ_three]

/-- A tensor in the last two of three legs acts on the right factor after rebracketing. -/
theorem tripleEval_placeTwo_one_two :
    tripleEval b hD U V W (placeTwo 1 2 s) =
      (TensorProduct.assoc (PowerSeries k) U.space V.space W.space).symm.conj
        ((pairEval b hD V W (placeTwo 0 1 s)).lTensor U.space) := by
  rw [← (BraidedPair.legMap_placeTwo (k := k) s).2.2.2.2]
  have key := intertwine_of_legs
    (ρ := (tripleEval b hD U V W).comp (legMap ![none, some 0, some 1]))
    (ρ' := leftFactor.comp (pairEval b hD V W))
    (f := (TensorProduct.assoc (PowerSeries k) U.space V.space W.space).toLinearMap)
    (fun i x => by
      fin_cases i <;> exact TensorProduct.ext_threefold fun _ _ _ => by
        simp [legMap_apply_leg, tripleEval_leg b hD, pairEval_leg (b := b) (hD := hD),
          Finset.sum_filter, Fin.sum_univ_three]) (placeTwo 0 1 s)
  refine LinearMap.ext fun y => ?_
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.eq_symm_apply]
  exact LinearMap.congr_fun key y

/-- The value of the associator at a tensor is the sum of its series at the two actions. -/
theorem isAdicSum_seriesTerm_associatorAt (Φ : FreeSeries k (Fin 2)) :
    IsAdicSum (seriesTerm Φ ((pairEval b hD U V (placeTwo 0 1 s)).rTensor W.space)
        ((TensorProduct.assoc (PowerSeries k) U.space V.space W.space).symm.conj
          ((pairEval b hD V W (placeTwo 0 1 s)).lTensor U.space)))
      (adicEval (tripleEval b hD U V W) (associatorAt s Φ)) := by
  intro N m
  obtain ⟨r, hr⟩ := adicSum_spec (k := k)
    (fun n => tripleEval b hD U V W (PowerSeries.coeff n (associatorAt s Φ))) N
  have hterm : ∀ n, tripleEval b hD U V W (PowerSeries.coeff n (associatorAt s Φ)) =
      seriesTerm Φ ((pairEval b hD U V (placeTwo 0 1 s)).rTensor W.space)
        ((TensorProduct.assoc (PowerSeries k) U.space V.space W.space).symm.conj
          ((pairEval b hD V W (placeTwo 0 1 s)).lTensor U.space)) n := fun n => by
    rw [seriesTerm_eq_lift, associatorAt, PowerSeries.coeff_mk]
    refine AlgHom.congr_fun (φ₁ := (tripleEval b hD U V W).comp (FreeAlgebra.lift k _))
      (FreeAlgebra.hom_ext (funext fun i => ?_)) _
    fin_cases i <;>
      simp [tripleEval_placeTwo_zero_one b hD, tripleEval_placeTwo_one_two b hD]
  refine ⟨r m, ?_⟩
  rw [← adicEval_apply] at hr
  simp only [hterm] at hr
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun hr m

/-- The value of `exp (ℏ t / 2)` is the sum of the exponential of half the action. -/
theorem isAdicSum_expTerm_halfExp :
    IsAdicSum
      (expTerm (PowerSeries.C (algebraMap ℚ k (1 / 2)) • pairEval b hD V W (placeTwo 0 1 s)))
      (adicEval (pairEval b hD V W) (halfExp s)) := by
  intro N m
  obtain ⟨r, hr⟩ := adicSum_spec (k := k)
    (fun n => pairEval b hD V W (PowerSeries.coeff n (halfExp s))) N
  have hterm : ∀ n, pairEval b hD V W (PowerSeries.coeff n (halfExp s)) =
      expTerm (PowerSeries.C (algebraMap ℚ k (1 / 2)) •
        pairEval b hD V W (placeTwo 0 1 s)) n := fun n => by
    rw [halfExp, PowerSeries.coeff_mk, map_smul, map_pow, endAlgebra_smul, expTerm, smul_pow,
      smul_smul]
    congr 1
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
    congr 2
    ring
  refine ⟨r m, ?_⟩
  rw [← adicEval_apply] at hr
  simp only [hterm] at hr
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun hr m

end Values

variable {k : Type u} [Field k] [CharZero k] {I : Type} {D : CartanDatum I} {X : Type v}
  [AddCommGroup X] {R : RootDatum D X}

/-- For a nondegenerate invariant symmetric form on a reductive root datum and a Drinfeld series
the Drinfeld category exists. -/
theorem exists_isDrinfeldCategory (hR : R.IsReductive) (B : X →ₗ[ℤ] X →ₗ[ℤ] k)
    (hs : ∀ μ ν, B μ ν = B ν μ) (hn : Function.Injective (B.liftBaseChange k))
    (hinv : ∀ i μ ν, B (R.reflection i μ) (R.reflection i ν) = B μ ν)
    {Φ : FreeSeries k (Fin 2)} (hΦ : IsDrinfeldSeries Φ) :
    ∃ (M : MonoidalCategory (WeightRepresentation R (1 : (PowerSeries k)ˣ)))
      (c : @BraidedCategory (WeightRepresentation R (1 : (PowerSeries k)ˣ)) _ M),
        IsDrinfeldCategory B Φ M c := by
  classical
  have := hR.free
  have := hR.finite
  have := hR.finiteType.1
  let _ := Fintype.ofFinite I
  let b := Module.finBasis ℤ X
  have hD := hR.finiteType
  obtain ⟨t, ht, hval⟩ := exists_casimirData b hD B hs hn hinv
  obtain ⟨E, Φt, hE, hΦt, h, -⟩ := hΦ.exists_isHexagonPair ht
  obtain ⟨M, c, hM, hc⟩ := exists_braided_seriesMonoidal b hD (R := R) Φt E h
  have hΩ := isCasimirTensorAction_pairEval hs hn hinv ht hval
  refine ⟨M, c, hΦ, fun U V W => seriesAssociator b hD U V W Φt h.invariant,
    fun V W => seriesBraiding b hD V W E h.invariant_rMatrix, hM, hc, fun U V W => ?_,
    fun V W => ?_⟩
  · refine ⟨_, _, _, hΩ U V, hΩ V W, isAdicSum_seriesTerm_associatorAt b hD U V W t Φ, ?_⟩
    exact congrArg (fun u => (TensorProduct.assoc _ U.space V.space W.space).toLinearMap ∘ₗ
      adicEval (tripleEval b hD U V W) u) hΦt
  · refine ⟨_, _, hΩ V W, isAdicSum_expTerm_halfExp b hD V W t, ?_⟩
    exact congrArg (fun u => (TensorProduct.comm _ V.space W.space).toLinearMap ∘ₗ
      adicEval (pairEval b hD V W) u) hE

end Canon.WeightRepresentation

namespace Canon.RootDatum

open WeightRepresentation

variable {I : Type} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X}
  {L : ℕ} {B : X →ₗ[ℤ] X →ₗ[ℤ] ℂ}

/-- The Drinfeld category of twice a normalised form and the KZ series exists. -/
theorem IsNormalisedForm.exists_isDrinfeldCategory (hR : R.IsReductive)
    (h : R.IsNormalisedForm L B) :
    ∃ (M : MonoidalCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)))
      (c : @BraidedCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)) _ M),
        IsDrinfeldCategory ((2 : ℂ) • B) FiniteType.kzSeries M c := by
  refine WeightRepresentation.exists_isDrinfeldCategory hR _ (fun μ ν => ?_) h.injective_two_smul
    (fun i μ ν => ?_) FiniteType.isDrinfeldSeries_kzSeries
  · simp [h.1 μ ν]
  · simp [h.reflection_invariant i μ ν]

end Canon.RootDatum

end
