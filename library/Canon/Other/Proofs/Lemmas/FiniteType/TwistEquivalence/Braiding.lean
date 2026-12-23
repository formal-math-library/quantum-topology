import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.QuasiHopf
import Canon.Other.Proofs.Algebra.CompletedQuasiHopf
import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtend
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.BraidedPair
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.LegCalculus
import Canon.Other.Proofs.Lemmas.FiniteType.KashiwaraVergne.Pentagon

/-!
# The braided category of a quasitriangular quasi-Hopf structure on an enveloping algebra

Comultiplying in a leg, placing legs and applying the counit in a leg are maps of legs for the
coproduct and counit of `U(g)`. So the axioms of a quasitriangular quasi-Hopf algebra on
`U(g)[[ℏ]]` say that `Φ` and `R` are invariant and satisfy the relations which make the
topologically free modules braided monoidal. The value of a Drinfeld series at a tensor has the expansion of a Drinfeld
associator.

## Main results

* `Canon.FiniteType.exists_isDrinfeldBraiding`
* `Canon.FiniteType.IsDrinfeldSeries.exists_expansion_associatorAt`
-/

open scoped TensorProduct
open CategoryTheory PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower

universe u

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g] {m n : ℕ}

/-- An element of `g` is primitive. -/
theorem envelopingComul_ι (x : g) :
    envelopingComul k g (UniversalEnvelopingAlgebra.ι k x) = C (leg 0 x + leg 1 x) := by
  simp [envelopingComul, constSeries, legFibre_apply, Finset.sum_filter, Fin.sum_univ_two]

theorem placeLegs_leg (σ : Fin m ↪ Fin n) (i : Fin m) (x : g) :
    placeLegs σ (leg (k := k) i x) = leg (σ i) x :=
  tensorPowerLift_single _ _ i _

/-- Placing legs in a series is a map of legs. -/
theorem mapAlgHom_placeLegs_eq (σ : Fin m ↪ Fin n) (f : Fin n → Option (Fin m))
    (hf : ∀ j i, f j = some i ↔ σ i = j) (u : PowerSeries (EnvelopingPower k g m)) :
    mapAlgHom (placeLegs σ) u = legMapSeries f u :=
  PowerSeries.ext fun N ↦ by
    simp [legMapSeries, mapAlgHom_apply, placeLegs_eq_legMap σ f hf]

/-- Applying the coproduct in the first of two legs is a map of legs. -/
theorem extend_comulFirst_eq (u : PowerSeries (EnvelopingPower k g 2)) :
    HAdic.extend (comulFirst (envelopingComul k g)) u =
      legMapSeries ![some 0, some 0, some 1] u := by
  rw [show comulFirst (envelopingComul k g) =
      (constSeries k _).comp (legMap ![some (0 : Fin 2), some 0, some 1]) from
    algHom_ext_leg (n := 2) fun i x ↦ ?_, HAdic.extend_constSeries_comp]
  · rfl
  refine (tensorPowerLift_single _ _ i _).trans ?_
  rw [AlgHom.comp_apply, legMap_apply_leg]
  fin_cases i <;>
    simp [envelopingComul_ι, constSeries, legSeries, mapAlgHom_apply, placeLegs_leg,
      Finset.sum_filter, Fin.sum_univ_three, -PiTensorProduct.singleAlgHom_apply,
      -UniversalEnvelopingAlgebra.ι_apply]
  all_goals rfl

/-- Applying the coproduct in the second of two legs is a map of legs. -/
theorem extend_comulSecond_eq (u : PowerSeries (EnvelopingPower k g 2)) :
    HAdic.extend (comulSecond (envelopingComul k g)) u =
      legMapSeries ![some 0, some 1, some 1] u := by
  rw [show comulSecond (envelopingComul k g) =
      (constSeries k _).comp (legMap ![some (0 : Fin 2), some 1, some 1]) from
    algHom_ext_leg (n := 2) fun i x ↦ ?_, HAdic.extend_constSeries_comp]
  · rfl
  refine (tensorPowerLift_single _ _ i _).trans ?_
  rw [AlgHom.comp_apply, legMap_apply_leg]
  fin_cases i <;>
    simp [envelopingComul_ι, constSeries, legSeries, mapAlgHom_apply, placeLegs_leg,
      Finset.sum_filter, Fin.sum_univ_three, -PiTensorProduct.singleAlgHom_apply,
      -UniversalEnvelopingAlgebra.ι_apply]
  all_goals rfl

/-- Applying the coproduct in one of three legs is a map of legs. -/
theorem extend_comulLeg_eq (u : PowerSeries (EnvelopingPower k g 3)) :
    HAdic.extend (HAdic.comulLeg (envelopingComul k g) 0) u =
        legMapSeries ![some 0, some 0, some 1, some 2] u ∧
      HAdic.extend (HAdic.comulLeg (envelopingComul k g) 1) u =
        legMapSeries ![some 0, some 1, some 1, some 2] u ∧
      HAdic.extend (HAdic.comulLeg (envelopingComul k g) 2) u =
        legMapSeries ![some 0, some 1, some 2, some 2] u := by
  have key : ∀ (j : Fin 3) (f : Fin 4 → Option (Fin 3)), (∀ i x,
      HAdic.comulLeg (envelopingComul k g) j (leg i x) =
        C (∑ l with f l = some i, leg (k := k) l x)) →
      HAdic.extend (HAdic.comulLeg (envelopingComul k g) j) u = legMapSeries f u := fun j f h ↦ by
    rw [show HAdic.comulLeg (envelopingComul k g) j = (constSeries k _).comp (legMap f) from
      algHom_ext_leg fun i x ↦ (h i x).trans (by rw [AlgHom.comp_apply, legMap_apply_leg]; rfl),
      HAdic.extend_constSeries_comp]
    rfl
  refine ⟨key _ _ fun i x ↦ ?_, key _ _ fun i x ↦ ?_, key _ _ fun i x ↦ ?_⟩ <;>
    refine (tensorPowerLift_single _ _ i _).trans ?_ <;>
    fin_cases i <;>
    simp [envelopingComul_ι, constSeries, legSeries, mapAlgHom_apply, placeLegs_leg,
      Finset.sum_filter, Fin.sum_univ_four, Fin.succAbove, -PiTensorProduct.singleAlgHom_apply,
      -UniversalEnvelopingAlgebra.ι_apply] <;>
    rfl

/-- The counit in the middle of three legs is a map of legs. -/
theorem mapAlgHom_counitLeg_middle_eq (u : PowerSeries (EnvelopingPower k g 3)) :
    mapAlgHom (HAdic.counitLeg (envelopingCounit k g) 1) u = legMapSeries ![some 0, some 2] u := by
  rw [show HAdic.counitLeg (envelopingCounit k g) (1 : Fin 3) =
      legMap (k := k) (g := g) ![some (0 : Fin 3), some 2] from
    algHom_ext_leg (n := 3) fun i x ↦ ?_]
  · rfl
  refine (tensorPowerLift_single _ _ i _).trans ?_
  rw [legMap_apply_leg]
  fin_cases i <;>
    simp [envelopingCounit, Fin.insertNth, Fin.succAboveCases, Finset.sum_filter,
      Fin.sum_univ_two] <;> rfl

variable {Φ : (PowerSeries (EnvelopingPower k g 3))ˣ}

/-- A series commuting with the image of `g` under the iterated coproduct is invariant. -/
theorem isInvariantSeries_of_commute {u : PowerSeries (EnvelopingPower k g n)}
    (h : ∀ x, C (∑ i, leg i x) * u = u * C (∑ i, leg (k := k) i x)) : IsInvariantSeries u :=
  fun N x ↦ by
    have := congrArg (coeff N) (h x)
    rwa [coeff_C_mul, coeff_mul_C] at this

/-- At a tensor `t` a Drinfeld series is `1` in degree zero, `0` in degree one and `[t₁₂, t₂₃]/24`
in degree two. -/
theorem IsDrinfeldSeries.coeff_associatorAt [Algebra ℚ k] {Φ : FreeSeries k (Fin 2)}
    (h : IsDrinfeldSeries Φ) (t : g ⊗[k] g) :
    coeff 0 (associatorAt t Φ) = 1 ∧ coeff 1 (associatorAt t Φ) = 0 ∧
      coeff 2 (associatorAt t Φ) = quadraticTerm t := by
  have e : GradedCompletion.component 2 Φ = algebraMap ℚ k (1 / 24) •
      (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 - FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0) := by
    have e' := congrArg (GradedCompletion.component 2) (GradedCompletion.exp_log Φ h.isGroupLike.1)
    rw [GradedCompletion.component_two_exp, h.component_one_log, h.component_two_log] at e'
    simpa using e'.symm
  refine ⟨?_, ?_, ?_⟩
  · simp [associatorAt, h.isGroupLike.1]
  · simp [associatorAt, component_one_fin_two, h.linear_eq_zero.1, h.linear_eq_zero.2]
  · rw [associatorAt, coeff_mk, e, map_smul, map_sub, map_mul, map_mul, quadraticTerm]
    simp only [FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The value `Φ(ℏt₁₂, ℏt₂₃)` of a Drinfeld series is `1 + (ℏ²/24)[t₁₂, t₂₃] + O(ℏ³)`. -/
theorem IsDrinfeldSeries.exists_expansion_associatorAt [Algebra ℚ k] {Φ : FreeSeries k (Fin 2)}
    (h : IsDrinfeldSeries Φ) (t : g ⊗[k] g) :
    ∃ Ψ, associatorAt t Φ = 1 + X ^ 2 * C (quadraticTerm t) + X ^ 3 * Ψ := by
  refine ⟨mk fun n ↦ coeff (n + 3) (associatorAt t Φ), PowerSeries.ext fun n ↦ ?_⟩
  obtain ⟨h₀, h₁, h₂⟩ := h.coeff_associatorAt t
  match n with
  | 0 => simp [h₀]
  | 1 => simp [h₁, coeff_one, coeff_X_pow_mul']
  | 2 => simp [h₂, coeff_one, coeff_X_pow_mul']
  | n + 3 => simp [coeff_one, coeff_X_pow_mul']

/-- A quasitriangular quasi-Hopf structure on `U(g)[[ℏ]]` with R-matrix `exp (ℏt/2)` and the
expansion of an associator makes the topologically free modules braided monoidal. -/
theorem exists_isDrinfeldBraiding [Algebra ℚ k] {t : g ⊗[k] g} (ht : IsQuasitriangularTensor t)
    (he : ∃ Ψ, Φ.val = 1 + X ^ 2 * C (quadraticTerm t) + X ^ 3 * Ψ)
    (h : HAdic.IsQuasitriangularQuasiHopf (envelopingComul k g) (envelopingCounit k g) Φ
      (halfExp t)) :
    ∃ (M : MonoidalCategory (TopologicallyFreeModule k g))
      (B : BraidedCategory (TopologicallyFreeModule k g)), IsDrinfeldBraiding t Φ.val M B := by
  obtain ⟨Ru, hRu⟩ := h.isUnit
  rw [← hRu] at h
  have hΦ : IsInvariantSeries Φ.val := isInvariantSeries_of_commute fun x ↦ by
    have := h.quasi_coassoc (UniversalEnvelopingAlgebra.ι k x)
    rw [extend_comulFirst_eq, extend_comulSecond_eq, envelopingComul_ι] at this
    have e : ∀ f : Fin 3 → Option (Fin 2), (∀ j, f j ≠ none) →
        legMap f (leg (k := k) 0 x + leg 1 x) = ∑ i, leg i x := fun f hf ↦ by
      rw [map_add, legMap_apply_leg, legMap_apply_leg, ← Finset.sum_union]
      · refine Finset.sum_congr (Finset.eq_univ_of_forall fun j ↦ ?_) fun _ _ ↦ rfl
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (hf j)
        fin_cases i <;> simp [hi]
      · exact Finset.disjoint_filter.2 fun j _ h₀ h₁ ↦ by simp [h₀] at h₁
    simp only [legMapSeries, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rwa [e _ (by decide), e _ (by decide)] at this
  have hR : IsInvariantSeries Ru.val := isInvariantSeries_of_commute fun x ↦ by
    have := h.flip_comul_mul (UniversalEnvelopingAlgebra.ι k x)
    rw [envelopingComul_ι] at this
    simpa [HAdic.flip, mapAlgHom_apply, map_C, placeLegs_leg, Fin.sum_univ_two, add_comm]
      using this
  have hp := h.pentagon
  rw [(extend_comulLeg_eq Φ.val).1, (extend_comulLeg_eq Φ.val).2.1, (extend_comulLeg_eq Φ.val).2.2,
    mapAlgHom_placeLegs_eq _ ![none, some 0, some 1, some 2] (by decide),
    mapAlgHom_placeLegs_eq _ ![some 0, some 1, some 2, none] (by decide)] at hp
  have hε := h.counit_associator
  rw [mapAlgHom_counitLeg_middle_eq] at hε
  have h₁ := h.hexagon_first
  have h₂ := h.hexagon_second
  simp only [HAdic.leg12, HAdic.leg13, HAdic.leg23] at h₁ h₂
  rw [extend_comulFirst_eq, mapAlgHom_placeLegs_eq _ ![some 1, some 2, some 0] (by decide),
    mapAlgHom_placeLegs_eq _ ![some 0, none, some 1] (by decide),
    mapAlgHom_placeLegs_eq _ ![some 0, some 2, some 1] (by decide),
    mapAlgHom_placeLegs_eq _ ![none, some 0, some 1] (by decide)] at h₁
  rw [extend_comulSecond_eq, mapAlgHom_placeLegs_eq _ ![some 2, some 0, some 1] (by decide),
    mapAlgHom_placeLegs_eq _ ![some 0, none, some 1] (by decide),
    mapAlgHom_placeLegs_eq _ ![some 1, some 0, some 2] (by decide),
    mapAlgHom_placeLegs_eq _ ![some 0, some 1, none] (by decide)] at h₂
  have hinv : ∀ f : Fin 3 → Option (Fin 3),
      legMapSeries (k := k) (g := g) f Φ.val * legMapSeries f Φ⁻¹.val = 1 ∧
      legMapSeries (k := k) (g := g) f Φ⁻¹.val * legMapSeries f Φ.val = 1 := fun f ↦
    ⟨by rw [← map_mul, Units.mul_inv, map_one], by rw [← map_mul, Units.inv_mul, map_one]⟩
  obtain ⟨α, c, M, B, hα, hc, hM, hB⟩ :=
    BraidedPair.exists_braided_of_relations Φ Ru hΦ hR hε hp.symm
      (by rw [h₂]; simp only [← mul_assoc, (hinv _).1, one_mul]; simp [mul_assoc])
      (by rw [h₁]; simp only [← mul_assoc, (hinv _).2, one_mul]; simp [mul_assoc])
  exact ⟨M, B, ht, hΦ, he, hp.symm, α, c, hα, hRu ▸ hc, hM, hB⟩

end Canon.FiniteType

end
