/-
The parity of the turn defect does not depend on the field which defines the spinor bundle.
-/
import Canon.Lemmas.SeibergWitten.TurnDefect.FormProjection
import Canon.Lemmas.SeibergWitten.TurnDefect.Parity
import Canon.Lemmas.SpectralFlow.CompactResolvent.Reducing

/-!
# The parity only sees forms and functions

At the zero configuration the operators with a multiple of the turn defect are split into spinors,
where the multiple is not seen, and forms and functions, where the field of the spinor bundle is
not seen.  So the flow which adds the defect does not depend on that field.

## Main results

* `SeibergWitten.defectFamily_formProj`: the operators at zero are reduced by forms and functions.
* `SeibergWitten.turnParity_eq_of_field`: independence of the field.
-/

open MeasureTheory Set Module Quaternion Manifold Manifold.SobolevEmbedding
  SpectralFlow.CompactResolvent
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Matrix

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u u' : (x : M) → TangentSpace I x}

/-- The operators at the zero configuration are pointwise. -/
theorem coeFn_defectFamily_zero (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (s : ℝ)
    (a : ↥(frameSobolevJets V₈ he)) :
    defectFamily hE he hu hq (0, s) a =ᵐ[frameVolume e] fun x =>
      tripleEquiv (linearizationSymbol he u x 0 0 (a.1 x)) +
        s • tripleEquiv (scaleFunction 2 (turnDefect he q x (scaleFunction 2 (a.1 x).1))) := by
  filter_upwards [Lp.coeFn_add (linearizationL hE he hu 0 a) (s • defectL hE he hq a),
    Lp.coeFn_smul s (defectL hE he hq a), coeFn_linearizationL_zero hE he hu a,
    coeFn_defectL hE he hq a] with x h1 h2 h3 h4
  rw [show defectFamily hE he hu hq (0, s) a x = _ from h1, Pi.add_apply, h2, Pi.smul_apply,
    h3, h4]

/-- **On forms and functions the operators do not see the field of the spinor bundle**, and they
are reduced. -/
theorem defectFamily_formProj (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q)
    {PX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hPX : ∀ a, ∀ᵐ x ∂frameVolume e,
      (PX a).1 x = (formProj (a.1 x).1, fun i => formProj ((a.1 x).2 i)))
    (s : ℝ) (a : ↥(frameSobolevJets V₈ he)) :
    defectFamily hE he hu hq (0, s) (PX a) =
      tripleProj (frameVolume e) formProj (defectFamily hE he hu' hq (0, s) a) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_defectFamily_zero hE he hu hq s (PX a),
    coeFn_tripleProj (frameVolume e) formProj (defectFamily hE he hu' hq (0, s) a),
    coeFn_defectFamily_zero hE he hu' hq s a, hPX a] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  simp only [map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply,
    linearizationSymbol_zero_formProj he u' x (a.1 x)]
  refine congrArg (_ + s • ·) (congrArg tripleEquiv ?_)
  rw [turnDefect_snd_congr he (q := q) (x := x)
    (v := scaleFunction 2 (formProj (a.1 x).1)) (w := scaleFunction 2 (a.1 x).1) (by simp)]
  ext <;> simp [turnDefect_fst]

/-- Off forms and functions the multiple of the defect is not seen. -/
theorem defectFamily_sub_formProj (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q)
    {PX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hPX : ∀ a, ∀ᵐ x ∂frameVolume e,
      (PX a).1 x = (formProj (a.1 x).1, fun i => formProj ((a.1 x).2 i)))
    (s : ℝ) (a : ↥(frameSobolevJets V₈ he)) :
    defectFamily hE he hu hq (0, s) (a - PX a) = defectFamily hE he hu hq (0, 0) (a - PX a) := by
  have h0 : defectL hE he hq (a - PX a) = 0 := by
    rw [map_sub, sub_eq_zero]
    refine Lp.ext ?_
    filter_upwards [coeFn_defectL hE he hq a, coeFn_defectL hE he hq (PX a), hPX a]
      with x h1 h2 h3
    rw [h1, h2, h3, turnDefect_snd_congr he (q := q) (x := x)
      (v := scaleFunction 2 (formProj (a.1 x).1)) (w := scaleFunction 2 (a.1 x).1) (by simp)]
  simp [defectFamily, h0]

/-- **The parity of a field does not depend on the field of the spinor bundle.** -/
theorem turnParity_eq_of_field (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) :
    turnParity hE he hu hq = turnParity hE he hu' hq := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨PX, hjP, hPXv⟩ := exists_jetProj he formProj
  set P := tripleProj (frameVolume e) formProj
  have hP : ∀ v, P (P v) = P v := tripleProj_tripleProj _ fun w => by simp
  have hPs : ∀ v w, ⟪P v, w⟫ = ⟪v, P w⟫ :=
    inner_tripleProj _ fun v w => by simp [inner_tripleEquiv 0, spinorInner]
  have hS : ∀ {w : (x : M) → TangentSpace I x}
      (hw : ContMDiff I I.tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle I M)) ∧ ∀ x, w x ≠ 0),
      turnParity hE he hw hq = (SpectralFlow.segmentFlow (tripleIncl he)
        (fun s : ℝ => defectFamily hE he hw hq (0, s)) 0 1).negOnePow := fun {w} hw => by
    refine congrArg Int.negOnePow (SpectralFlow.segmentFlow_congr _ fun t => ?_)
    simp [AffineMap.lineMap_apply_module]
  rw [hS hu, hS hu']
  refine congrArg Int.negOnePow (segmentFlow_eq_of_reducing P PX hP hPs hjP convex_univ
    ((continuous_defectFamily hE he hu hq).comp
      (continuous_const.prodMk continuous_id)).continuousOn
    (fun s _ => compactResolvent_defectFamily hE he hu hq hq1 (0, s))
    (fun s _ => compactResolvent_defectFamily hE he hu' hq hq1 (0, s))
    (fun s _ a => defectFamily_formProj hE he hu hu hq hPXv s a)
    (fun s _ a => defectFamily_formProj hE he hu' hu' hq hPXv s a)
    (fun s _ a => (defectFamily_formProj hE he hu hu hq hPXv s a).trans
      (defectFamily_formProj hE he hu' hu hq hPXv s a).symm)
    trivial trivial (fun s _ a => defectFamily_sub_formProj hE he hu hq hPXv s a)
    (fun s _ a => defectFamily_sub_formProj hE he hu' hq hPXv s a))

end SeibergWitten

end
