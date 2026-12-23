/-
The linearised operators, non-degeneracy and the sign pulled back by a diffeomorphism.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Symbol
import Canon.Lemmas.SeibergWitten.Pullback.Configuration
import Canon.Lemmas.SeibergWitten.Reduction.Intertwining

/-!
# The linearised operators pulled back by a diffeomorphism

Composition with a diffeomorphism which carries the frame and the field to the frame and the
field is a linear equivalence of classes of triples, preserves square integrability and
intertwines the linearised operators.  So signs and non-degeneracy correspond.

## Main results

* `SeibergWitten.isIntertwining_of_diffeomorph`: the equivalence.
* `SeibergWitten.monopoleSign_eq_of_diffeomorph`: the sign.
* `SeibergWitten.isNondegenerate_iff_of_diffeomorph`: non-degeneracy.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I' N] [T2Space N] [SigmaCompactSpace N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : N) → TangentSpace I' x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I' E ∞ e' univ}
  {F : N ≃ₘ^∞⟮I', I⟯ M}
  {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I' x}

omit [T2Space M] [T2Space N] in
/-- Composition with the diffeomorphism is a linear equivalence of classes of triples which
preserves the square integrable ones. -/
theorem exists_germEquiv_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x)) :
    ∃ U : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ≃ₗ[ℝ]
        (ae (frameVolume e')).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ),
      (∀ f : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ,
          U (f : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) =
            ((f ∘ F : N → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
              (ae (frameVolume e')).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))) ∧
      ∀ g, U g ∈ squareIntegrableGerms (frameVolume e') (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ↔
        g ∈ squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) := by
  have hmp := measurePreserving_of_diffeomorph hF
  have hmp' := measurePreserving_of_diffeomorph (mfderiv_symm_of_diffeomorph hF)
  have ht := hmp.quasiMeasurePreserving.tendsto_ae
  have ht' := hmp'.quasiMeasurePreserving.tendsto_ae
  refine ⟨{
      toFun := fun g => g.compTendsto F ht
      map_add' := fun g g' => Germ.inductionOn₂ g g' fun _ _ => rfl
      map_smul' := fun c g => Germ.inductionOn g fun _ => rfl
      invFun := fun g => g.compTendsto F.symm ht'
      left_inv := fun g => Germ.inductionOn g fun f =>
        Germ.coe_eq.2 (ae_of_all _ fun y => congrArg f (F.apply_symm_apply y))
      right_inv := fun g => Germ.inductionOn g fun f =>
        Germ.coe_eq.2 (ae_of_all _ fun x => congrArg f (F.symm_apply_apply x)) },
    fun f => rfl, fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · obtain ⟨f, hf⟩ := hg
    revert hf
    refine Germ.inductionOn g fun g hf => ⟨Lp.compMeasurePreserving F.symm hmp' f, ?_⟩
    refine Germ.coe_eq.2 ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving f hmp',
      hmp'.quasiMeasurePreserving.ae (Germ.coe_eq.1 hf)] with y hy hy'
    simp only [hy, Function.comp_apply]
    simpa using hy'
  · obtain ⟨f, rfl⟩ := hg
    exact ⟨Lp.compMeasurePreserving F hmp f,
      Germ.coe_eq.2 (Lp.coeFn_compMeasurePreserving f hmp)⟩

variable {ψ : M → ℍ[ℝ]} {a : M → Fin 3 → ℝ} {ψ' : N → ℍ[ℝ]} {a' : N → Fin 3 → ℝ}

omit [T2Space M] [T2Space N] in
/-- **Composition with the diffeomorphism intertwines the linearised operators.** -/
theorem isIntertwining_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hu₀ : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hc : ∀ᵐ x ∂frameVolume e', ψ' x = ψ (F x) ∧ a' x = a (F x))
    {U : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ≃ₗ[ℝ]
      (ae (frameVolume e')).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)}
    (hU : ∀ f : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ,
      U (f : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) =
        ((f ∘ F : N → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
          (ae (frameVolume e')).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))) :
    IsIntertwining he he' u u' U ψ a ψ' a' := by
  obtain ⟨R, hR⟩ := exists_sobolevJetsEquiv_of_diffeomorph (he := he) (he' := he')
    (V := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) hF
  have hfwd : ∀ J, sobolevInclusion he' (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (R J) =
        U (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J) ∧
      linearization he' u' ψ' a' (R J) = U (linearization he u ψ a J) := by
    intro J
    constructor
    · rw [sobolevInclusion_eq_coe_of_ae he' (R J) (hR J),
        sobolevInclusion_eq_coe_of_ae he J (F := fun x => J.1 x) (ae_of_all _ fun _ => rfl), hU]
      rfl
    · rw [linearization_eq_coe_of_ae he' u' _ _ (R J) (hR J),
        linearization_eq_coe_of_ae he u _ _ J (F := fun x => J.1 x) (ae_of_all _ fun _ => rfl), hU]
      refine Germ.coe_eq.2 (hc.mono fun x hx => ?_)
      simp only [Function.comp_apply, hx.1, hx.2]
      exact Cylinder.linearizationSymbol_of_identification
        (isFrameIdentification_of_diffeomorph hF) hu₀
        (fun y _ => direction_eq_of_diffeomorph hF hu y) (mem_univ x) _ _ _
  refine ⟨fun J => ⟨R J, hfwd J⟩, fun J' => ⟨R.symm J', ?_⟩⟩
  simpa using hfwd (R.symm J')

variable {c : Configuration he} {c' : Configuration he'}

/-- **The sign of a configuration pulled back is its sign.** -/
theorem monopoleSign_eq_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hu₀ : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = c.1 (F x)) :
    monopoleSign he' u' c' = monopoleSign he u c := by
  obtain ⟨U, hU, -⟩ := exists_germEquiv_of_diffeomorph hF
  exact monopoleSign_eq_of_intertwining hu₀ ((contMDiff_ne_zero_iff_of_diffeomorph hF hu).2 hu₀)
    ⟨fun _ => F.toHomeomorph.compactSpace, fun _ => F.symm.toHomeomorph.compactSpace⟩
    fun t => isIntertwining_of_diffeomorph hF hu hu₀
      (hc.mono fun x hx => by simp [hx]) hU

/-- **Non-degeneracy corresponds.** -/
theorem isNondegenerate_iff_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hu₀ : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {η' : (x : N) → TangentSpace I' x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ x i j, η' x ![e' i x, e' j x] = η (F x) ![e i (F x), e j (F x)])
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = c.1 (F x)) :
    IsNondegenerate he' u' η' c' ↔ IsNondegenerate he u η c := by
  obtain ⟨U, hU, hsq⟩ := exists_germEquiv_of_diffeomorph hF
  exact and_congr (isMonopole_iff_of_diffeomorph hF hu hu₀ hη hc)
    (and_congr (isIrreducible_iff_of_diffeomorph hF hu hc)
      (injective_and_range_iff_of_intertwining (isIntertwining_of_diffeomorph hF hu hu₀
        (hc.mono fun x hx => by simp [hx]) hU) hsq).symm)

end SeibergWitten
