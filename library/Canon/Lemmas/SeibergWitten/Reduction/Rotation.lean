/-
Configurations, signs and non-degeneracy under rotations of the orthonormal frame.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.Gauge
import Canon.Lemmas.SeibergWitten.FrameRotation.Inverse
import Canon.Lemmas.SeibergWitten.FrameRotation.LinearizationSymbol
import Canon.Lemmas.SeibergWitten.FrameRotation.Monopole
import Canon.Lemmas.SeibergWitten.FrameRotation.TripleJets
import Canon.Lemmas.SeibergWitten.FrameTransport.Jets
import Canon.Lemmas.SeibergWitten.Reduction.Intertwining

/-!
# Rotations of the frame and intertwining

If the matrix of `e'` in `e` is a rotation at every point, rotating configurations is a bijection
and the rotation of classes of triples intertwines the linearised operators.  So signs and
non-degeneracy are carried along.

## Main results

* `SeibergWitten.exists_rotationEquiv`: the bijection of configurations.
* `SeibergWitten.isIntertwining_rotation`: the intertwining.
* `SeibergWitten.monopoleSign_rotation`, `SeibergWitten.isNondegenerate_rotation_iff`: the sign
  and non-degeneracy.
-/

open scoped Manifold ContDiff Matrix
open Set Quaternion Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)

/-- **Rotating configurations is a bijection.** -/
theorem exists_rotationEquiv (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) :
    ∃ R : Configuration he ≃ Configuration he',
      ∀ c, ∀ᵐ x ∂frameVolume e', (R c).1 x = rotatedJet he e' u x (c.1 x) := by
  have hA' := frameMatrix_mul_transpose_symm he he' hA
  have hdet' : ∀ x, (frameMatrix he' e x).det = 1 := fun x => by
    rw [frameMatrix_eq_transpose he he' (hA x), Matrix.det_transpose, hdet x]
  choose F hF using exists_configuration_rotatedJet he he' hA hu hu0
  choose G hG using exists_configuration_rotatedJet he' he hA' hu hu0
  refine ⟨⟨F, G, fun c => configuration_ext_fst ?_, fun c => configuration_ext_fst ?_⟩, hF⟩
  · filter_upwards [hG (F c),
      (frameVolume_absolutelyContinuous_of_frames he' he).ae_le (hF c)] with x hx hx'
    rw [hx, hx', fst_rotatedJet_rotatedJet he he' hA hdet]
  · filter_upwards [hF (G c),
      (frameVolume_absolutelyContinuous_of_frames he he').ae_le (hG c)] with x hx hx'
    rw [hx, hx', fst_rotatedJet_rotatedJet he' he hA' hdet']

/-- The rotation keeps classes square integrable. -/
theorem rotGerm_apply_mem {g : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)}
    (hg : g ∈ squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    rotGerm he he' g ∈ squareIntegrableGerms (frameVolume e') (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) := by
  obtain ⟨f, rfl⟩ := hg
  have hp := memLp_rotTriple_frameMatrix he he' (Lp.memLp f)
  exact ⟨hp.toLp _, Germ.coe_eq.mpr hp.coeFn_toLp⟩

/-- **The rotation intertwines the linearised operators** along the paths of two configurations
related by the rotation of jets. -/
theorem isIntertwining_rotation (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {c : Configuration he} {c' : Configuration he'}
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = rotatedJet he e' u x (c.1 x))
    {U : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ≃ₗ[ℝ]
      (ae (frameVolume e')).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)}
    (hU : (U : _ →ₗ[ℝ] _) = rotGerm he he') (t : ℝ) :
    IsIntertwining he he' u u U (fun x => t • (c.1 x).1.1) (fun x => (c.1 x).1.2)
      (fun x => t • (c'.1 x).1.1) fun x => (c'.1 x).1.2 := by
  have hUg : ∀ g, U g = rotGerm he he' g := fun g => DFunLike.congr_fun hU g
  have hfwd : ∀ J, ∃ J', sobolevInclusion he' (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J' =
        U (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J) ∧
      linearization he' u (fun x => t • (c'.1 x).1.1) (fun x => (c'.1 x).1.2) J' =
        U (linearization he u (fun x => t • (c.1 x).1.1) (fun x => (c.1 x).1.2) J) := by
    intro J
    obtain ⟨J', hJ'⟩ := exists_frameSobolevJets_rotatedTripleJet he he' hA J
    refine ⟨J', ?_, ?_⟩
    · rw [sobolevInclusion_eq_coe_of_ae he' J' hJ',
        sobolevInclusion_eq_coe_of_ae he J (F := fun x => J.1 x) (ae_of_all _ fun _ => rfl), hUg,
        rotGerm_coe]
      rfl
    · rw [linearization_eq_coe_of_ae he' u _ _ J' hJ',
        linearization_eq_coe_of_ae he u _ _ J (F := fun x => J.1 x) (ae_of_all _ fun _ => rfl),
        hUg, rotGerm_coe]
      refine Germ.coe_eq.mpr (hc.mono fun x hx => ?_)
      have h1 := linearizationSymbol_rotatedTripleJet he he' hA hdet hu hu0 x
        (t • (c.1 x).1.1) (c.1 x).1.2 (J.1 x)
      rw [rotQ_smul] at h1
      simp only [hx]
      exact h1
  refine ⟨hfwd, fun J' => ?_⟩
  obtain ⟨J, hJ⟩ := exists_frameSobolevJets_rotatedTripleJet he' he
    (frameMatrix_mul_transpose_symm he he' hA) J'
  obtain ⟨J'', h1, h2⟩ := hfwd J
  have h0 : U (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J) =
      sobolevInclusion he' (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J' := by
    rw [sobolevInclusion_eq_coe_of_ae he J hJ, hUg, rotGerm_coe,
      sobolevInclusion_eq_coe_of_ae he' J' (F := fun x => J'.1 x) (ae_of_all _ fun _ => rfl)]
    exact Germ.coe_eq.mpr (ae_of_all _ fun x =>
      rotTriple_rotTriple_of_mul_eq_one (Manifold.frameMatrix_mul_frameMatrix he he' x) _)
  obtain rfl : J'' = J' := injective_sobolevInclusion he' (h1.trans h0)
  exact ⟨J, h1, h2⟩

/-- **The sign does not depend on the orthonormal frame.** -/
theorem monopoleSign_rotation (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {c : Configuration he} {c' : Configuration he'}
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = rotatedJet he e' u x (c.1 x)) :
    monopoleSign he' u c' = monopoleSign he u c := by
  obtain ⟨U, hU⟩ := exists_linearEquiv_rotGerm he he' hA
  exact monopoleSign_eq_of_intertwining ⟨hu, hu0⟩ ⟨hu, hu0⟩ Iff.rfl
    fun t => isIntertwining_rotation he he' hA hdet hu hu0 hc hU t

/-- **Non-degeneracy does not depend on the orthonormal frame.** -/
theorem isNondegenerate_rotation_iff (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    {c : Configuration he} {c' : Configuration he'}
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = rotatedJet he e' u x (c.1 x)) :
    IsNondegenerate he u η c ↔ IsNondegenerate he' u η c' := by
  obtain ⟨U, hU⟩ := exists_linearEquiv_rotGerm he he' hA
  have hsq : ∀ g, U g ∈ squareIntegrableGerms (frameVolume e') (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ↔
      g ∈ squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) := fun g => by
    rw [show U g = rotGerm he he' g from DFunLike.congr_fun hU g]
    exact ⟨fun h => rotGerm_rotGerm he he' hA g ▸ rotGerm_apply_mem he' he h,
      rotGerm_apply_mem he he'⟩
  have h1 := injective_and_range_iff_of_intertwining
    (isIntertwining_rotation he he' hA hdet hu hu0 hc hU 1) hsq
  simp only [one_smul] at h1
  exact and_congr (isMonopole_iff_of_rotatedJet he he' hA hdet hu hu0 η hc)
    (and_congr (isIrreducible_iff_of_rotatedJet he he' hA hdet u hc) h1)

end SeibergWitten
