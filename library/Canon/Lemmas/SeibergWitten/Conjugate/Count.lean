/-
Charge conjugation of suitability and of the count of monopoles.
-/
import Canon.Lemmas.SeibergWitten.Conjugate.Configurations
import Canon.Lemmas.SeibergWitten.Reduction.Intertwining
import Canon.Lemmas.SeibergWitten.Reduction.Transport

/-!
# Charge conjugation of the count

The linearised operators of conjugate configurations are intertwined by `(φ, b, f) ↦ (φ, -b, -f)`
along their paths `t ↦ (t ψ, A)`, so conjugate configurations have one sign and are
non-degenerate together.  Hence `η` is suitable for the field `u` exactly when `-η` is suitable
for `-u`, and then the two counts agree.

## Main results

* `SeibergWitten.monopoleSign_neg_field`: the sign.
* `SeibergWitten.isNondegenerate_neg_field_iff`: non-degeneracy.
* `SeibergWitten.isSuitable_neg_field_iff`, `SeibergWitten.isMonopoleCount_neg_field_iff`:
  suitability and the count.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten

/-- Charge conjugation of the classes of triples, as a linear equivalence. -/
def germConjugate {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ≃ₗ[ℝ] (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) where
  toFun g := g.map (conjugateMap ((Fin 3 → ℝ) × ℝ))
  invFun g := g.map (conjugateMap ((Fin 3 → ℝ) × ℝ))
  map_add' g g' := by
    refine Germ.inductionOn₂ g g' fun f f' => ?_
    exact Germ.coe_eq.mpr (Eventually.of_forall fun x => map_add _ (f x) (f' x))
  map_smul' c g := by
    refine Germ.inductionOn g fun f => ?_
    exact Germ.coe_eq.mpr (Eventually.of_forall fun x => map_smul _ c (f x))
  left_inv g := by
    refine Germ.inductionOn g fun f => ?_
    exact Germ.coe_eq.mpr (Eventually.of_forall fun x => conjugateMap_conjugateMap (f x))
  right_inv g := by
    refine Germ.inductionOn g fun f => ?_
    exact Germ.coe_eq.mpr (Eventually.of_forall fun x => conjugateMap_conjugateMap (f x))

/-- The conjugate of the class of a function. -/
theorem germConjugate_coe {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    germConjugate μ (f : (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) =
      ((fun x => conjugateMap ((Fin 3 → ℝ) × ℝ) (f x) : X → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :=
  rfl

/-- Conjugation keeps classes square integrable. -/
theorem germConjugate_mem_squareIntegrableGerms_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    germConjugate μ g ∈ squareIntegrableGerms μ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ↔
      g ∈ squareIntegrableGerms μ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) := by
  have key : ∀ g, g ∈ squareIntegrableGerms μ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →
      germConjugate μ g ∈ squareIntegrableGerms μ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) := by
    rintro _ ⟨f, rfl⟩
    exact ⟨(conjugateMap ((Fin 3 → ℝ) × ℝ)).compLp f,
      Germ.coe_eq.mpr ((conjugateMap ((Fin 3 → ℝ) × ℝ)).coeFn_compLp f)⟩
  refine ⟨fun h => ?_, key g⟩
  have hh : germConjugate μ (germConjugate μ g) = g := (germConjugate μ).left_inv g
  simpa only [hh] using key _ h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {c d : Configuration he}

/-- **Intertwining of the linearised operators** of conjugate data. -/
theorem isIntertwining_neg_field [T2Space M] {ψ ψ' : M → ℍ[ℝ]} {a a' : M → Fin 3 → ℝ}
    (h : ∀ᵐ x ∂frameVolume e, ψ' x = ψ x ∧ a' x = -a x) :
    IsIntertwining he he u (-u) (germConjugate (frameVolume e)) ψ a ψ' a' := by
  have key : ∀ J J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he),
      (∀ᵐ x ∂frameVolume e, J'.1 x = conjugateJet (J.1 x)) →
      sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J' =
        germConjugate (frameVolume e) (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J) ∧
      linearization he (-u) ψ' a' J' =
        germConjugate (frameVolume e) (linearization he u ψ a J) := by
    intro J J' hJ'
    have hJ : ∀ᵐ x ∂frameVolume e, J.1 x = J.1 x := ae_of_all _ fun _ => rfl
    constructor
    · rw [sobolevInclusion_eq_coe_of_ae he J' hJ', sobolevInclusion_eq_coe_of_ae he J hJ,
        germConjugate_coe]
      rfl
    · rw [linearization_eq_coe_of_ae he _ _ _ J' hJ', linearization_eq_coe_of_ae he _ _ _ J hJ,
        germConjugate_coe]
      apply Germ.coe_eq.mpr
      filter_upwards [h] with x hx
      rw [hx.1, hx.2, linearizationSymbol_neg_field]
  refine ⟨fun J => ?_, fun J' => ?_⟩
  · obtain ⟨J', hJ'⟩ := exists_frameSobolevJets_conjugateJet J
    exact ⟨J', key J J' hJ'⟩
  · obtain ⟨J, hJ⟩ := exists_frameSobolevJets_conjugateJet J'
    exact ⟨J, key J J' (ae_conjugateJet_symm hJ)⟩

variable [T2Space M] [SigmaCompactSpace M]

/-- **Conjugate configurations have one sign.** -/
theorem monopoleSign_neg_field
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hd : ∀ᵐ x ∂frameVolume e, d.1 x = conjugateJet (c.1 x)) :
    monopoleSign he (-u) d = monopoleSign he u c :=
  monopoleSign_eq_of_intertwining hu (contMDiff_ne_zero_neg_iff.2 hu) Iff.rfl fun _ =>
    isIntertwining_neg_field (hd.mono fun x hx => by simp [hx, conjugateJet, conjugateMap_apply])

/-- **Conjugate configurations are non-degenerate together.** -/
theorem isNondegenerate_neg_field_iff (hd : ∀ᵐ x ∂frameVolume e, d.1 x = conjugateJet (c.1 x))
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    IsNondegenerate he (-u) (-η) d ↔ IsNondegenerate he u η c :=
  and_congr (isMonopole_neg_field_iff hd η) (and_congr (isIrreducible_neg_field_iff hd)
    (injective_and_range_iff_of_intertwining
      (isIntertwining_neg_field
        (hd.mono fun x hx => by simp [hx, conjugateJet, conjugateMap_apply]))
      (germConjugate_mem_squareIntegrableGerms_iff _)).symm)

/-- **Suitability of the opposite field.** -/
theorem isSuitable_neg_field_iff (k : ℕ) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    IsSuitable he (-u) k (-η) ↔ IsSuitable he u k η := by
  by_cases hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0
  · obtain ⟨R, hR⟩ := exists_equiv_configuration_conjugateJet he
    exact (isSuitable_iff_of_equiv R hu (contMDiff_ne_zero_neg_iff.2 hu)
      neg_mem_restrictedPerturbations_neg_field_iff.symm
      (fun c => (isMonopole_neg_field_iff (hR c) η).symm)
      (fun c => (isNondegenerate_neg_field_iff (hR c) η).symm)
      fun c c' => (gaugeEquivalent_neg_field_iff (hR c) (hR c')).symm).symm
  · exact ⟨fun h => absurd (contMDiff_ne_zero_neg_iff.1 h.2.2.2) hu, fun h => absurd h.2.2.2 hu⟩

/-- **The count of the opposite field.** -/
theorem isMonopoleCount_neg_field_iff (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (n : ℤ) :
    IsMonopoleCount he (-u) (-η) n ↔ IsMonopoleCount he u η n := by
  by_cases hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0
  · obtain ⟨R, hR⟩ := exists_equiv_configuration_conjugateJet he
    exact (isMonopoleCount_iff_of_equiv R hu (contMDiff_ne_zero_neg_iff.2 hu)
      (fun c => (isMonopole_neg_field_iff (hR c) η).symm)
      (fun c c' => (gaugeEquivalent_neg_field_iff (hR c) (hR c')).symm)
      (fun c => monopoleSign_neg_field hu (hR c)) n).symm
  · exact ⟨fun h => absurd (contMDiff_ne_zero_neg_iff.1 h.1) hu, fun h => absurd h.1 hu⟩

end SeibergWitten
