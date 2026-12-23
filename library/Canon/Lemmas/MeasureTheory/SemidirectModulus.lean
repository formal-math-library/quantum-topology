/-
The modular character of a semidirect product.
-/
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The modular character of a semidirect product

Let a locally compact group be the semidirect product of a group `M` and an abelian normal subgroup
`V`.  The product of Haar measures of `M` and `V` is a Haar measure of it, so its modular character
at an element of `M` is the one of `M` times the factor by which conjugation scales the Haar measure
of `V`.

## Main results

* `SemidirectModulus.modularCharacter_apply_equiv`: the modular character is invariant under the
  automorphisms of the topological group.
* `SemidirectModulus.modularCharacter_semidirect`: the modular character of a semidirect product.
-/

open MeasureTheory Measure

open scoped NNReal

namespace SemidirectModulus

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- A right translation that scales a Haar measure scales it by the modular character. -/
theorem modularCharacter_eq_of_map_mul [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ] {g : G} {c : ℝ≥0} (h : map (· * g) μ = c • μ) : modularCharacter g = c := by
  have h' : haarScalarFactor (map (· * g) μ) μ = haarScalarFactor (c • μ) μ := by congr 1
  exact (modularCharacterFun_eq_haarScalarFactor μ g).trans
    (by rw [h', haarScalarFactor_smul, haarScalarFactor_self, smul_eq_mul, mul_one])

/-- Right translations scale the regular Haar measure by the modular character. -/
theorem map_mul_haar [MeasurableSpace G] [BorelSpace G] (g : G) :
    map (· * g) (haar : Measure G) = modularCharacter g • haar := by
  have : Regular (map (· * g) (haar : Measure G)) := Regular.map (Homeomorph.mulRight g)
  exact (isMulLeftInvariant_eq_smul_of_regular _ _).trans
    (by rw [← modularCharacterFun_eq_haarScalarFactor]; rfl)

/-- The modular character is invariant under automorphisms of the topological group. -/
theorem modularCharacter_apply_equiv (σ : G ≃ₜ* G) (g : G) :
    modularCharacter (σ g) = modularCharacter g := by
  borelize G
  have hσ : Measurable σ := (map_continuous σ).measurable
  have : IsHaarMeasure (map σ (haar : Measure G)) := σ.isHaarMeasure_map _
  refine modularCharacter_eq_of_map_mul (map σ haar) ?_
  rw [map_map (measurable_mul_const _) hσ, show (fun x => x * σ g) ∘ σ = σ ∘ (· * g) from
    funext fun x => (map_mul σ x g).symm, ← map_map hσ (measurable_mul_const _), map_mul_haar,
    MeasureTheory.Measure.map_smul]

end

variable {P M V : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [LocallyCompactSpace P] [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [LocallyCompactSpace M] [SecondCountableTopology M] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [LocallyCompactSpace V] [SecondCountableTopology V]
  [MeasurableSpace V] [BorelSpace V]

/-- At an element of `M` the modular character of the semidirect product `M ⋉ V` is the one of `M`
times the factor by which conjugation by the element scales the Haar measure of `V`. -/
theorem modularCharacter_semidirect (e : M × V ≃ₜ P) (φ : M → V ≃ₜ+ V)
    (he : ∀ m₀ v₀ m v, e (m₀, v₀) * e (m, v) = e (m₀ * m, (φ m).symm v₀ + v)) (m : M) :
    modularCharacter (e (m, 0)) = modularCharacter m * addEquivAddHaarChar (φ m) := by
  borelize P M
  have hφ : Continuous fun x : M × V => (φ x.1).symm x.2 := by
    have h : ∀ x : M × V, (φ x.1).symm x.2 = (e.symm (e (1, x.2) * e (x.1, 0))).2 := fun x => by
      rw [he, e.symm_apply_apply, add_zero]
    simp_rw [h]
    fun_prop
  have hme : Measurable e := e.measurable
  set μM := (haar : Measure M)
  set μV := (addHaar : Measure V)
  set μ := map e (μM.prod μV)
  have : IsMulLeftInvariant μ := ⟨fun x => by
    obtain ⟨⟨m₀, v₀⟩, rfl⟩ := e.surjective x
    have hc : Continuous (Function.uncurry fun (m : M) (v : V) => (φ m).symm v₀ + v) :=
      (hφ.comp (continuous_fst.prodMk continuous_const)).add continuous_snd
    have hT : MeasurePreserving (fun p : M × V => (m₀ * p.1, (φ p.1).symm v₀ + p.2))
        (μM.prod μV) (μM.prod μV) :=
      (measurePreserving_mul_left μM m₀).skew_product hc.measurable
        (Filter.Eventually.of_forall fun m => map_add_left_eq_self μV _)
    rw [map_map (measurable_const_mul _) hme,
      show (fun y => e (m₀, v₀) * y) ∘ e = e ∘ fun p : M × V => (m₀ * p.1, (φ p.1).symm v₀ + p.2)
        from funext fun p => he m₀ v₀ p.1 p.2, ← map_map hme hT.measurable, hT.map_eq]⟩
  have : IsHaarMeasure μ :=
    { toIsFiniteMeasureOnCompacts := IsFiniteMeasureOnCompacts.map _ e
      toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective }
  have hV : map (φ m).symm μV = addEquivAddHaarChar (φ m) • μV := by
    have h := addEquivAddHaarChar_smul_map μV (φ m).symm
    rw [addEquivAddHaarChar_symm] at h
    rw [← h, smul_smul, mul_inv_cancel₀ (addEquivAddHaarChar_pos _).ne', one_smul, h]
  have hm : Measurable ⇑(φ m).symm := (map_continuous (φ m).symm).measurable
  refine modularCharacter_eq_of_map_mul μ ?_
  rw [map_map (measurable_mul_const _) hme,
    show (fun y => y * e (m, 0)) ∘ e = e ∘ Prod.map (· * m) ⇑(φ m).symm from
      funext fun p => (he p.1 p.2 m 0).trans (by rw [add_zero]; rfl),
    ← map_map hme ((measurable_mul_const m).prodMap hm),
    ← map_prod_map _ _ (measurable_mul_const m) hm, map_mul_haar, hV, prod_smul_left,
    prod_smul_right, smul_smul, MeasureTheory.Measure.map_smul]

end SemidirectModulus
