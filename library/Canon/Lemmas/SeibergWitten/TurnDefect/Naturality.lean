/-
The parity of the turn defect along diffeomorphisms.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.DiffeomorphFlow
import Canon.Lemmas.SeibergWitten.TurnDefect.FieldIndependence
import Canon.Lemmas.SeibergWitten.TurnDefect.Identification

/-!
# The parity of the turn defect along diffeomorphisms

Composition with a diffeomorphism which carries one frame to another intertwines the operators
at the zero configuration with multiples of the defect of a unit field and of its composition.
As the parity does not see the field of the spinor bundle, it is that of the composed field.

## Main results

* `SeibergWitten.turnParity_eq_of_diffeomorph`: the parities are equal.
-/

open MeasureTheory Set Module Quaternion Manifold SpectralFlow.CompactResolvent
open scoped Manifold ContDiff ENNReal Topology Matrix

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I' N] [T2Space N] [CompactSpace N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : N) → TangentSpace I' x}
  {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I' x}
  {F : N ≃ₘ^∞⟮I', I⟯ M}

omit [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N] [T2Space N] [CompactSpace N]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A vector of a frame has constant direction in it. -/
private theorem direction_frame_self (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I' E ∞ e' univ) (i : Fin 3) (x : N) (y : M) :
    direction he' (e' i) x = direction he (e i) y := by
  have h : ∀ j, he'.coeff j x (e' i x) = he.coeff j y (e i y) := fun j => by
    rw [he'.coeff_apply_of_mem (mem_univ _), he.coeff_apply_of_mem (mem_univ _),
      ← IsLocalFrameOn.toBasisAt_coe he' (mem_univ x) i,
      ← IsLocalFrameOn.toBasisAt_coe he (mem_univ y) i, Basis.repr_self, Basis.repr_self]
  simp only [direction, h]

/-- The flow which adds the defect goes over along a diffeomorphism carrying the frame and the
direction. -/
private theorem segmentFlow_defectFamily_diffeomorph (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I' E ∞ e' univ)
    (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I' I'.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I' N)) ∧
      ∀ x, u' x ≠ 0)
    (hdir : ∀ x, direction he' u' x = direction he u (F x))
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1)
    {q' : N → Fin 3 → ℝ} (hq' : ContMDiff I' 𝓘(ℝ, Fin 3 → ℝ) ∞ q') (hqq : ∀ x, q' x = q (F x)) :
    SpectralFlow.segmentFlow (tripleIncl he') (fun s => defectFamily hE he' hu' hq' (0, s)) 0 1 =
      SpectralFlow.segmentFlow (tripleIncl he) (fun s => defectFamily hE he hu hq (0, s)) 0 1 := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have hmp := measurePreserving_of_diffeomorph hF
  obtain ⟨U, V, hU, hV, hUV⟩ :=
    Cylinder.exists_compEquiv_of_diffeomorph (he := he) (he' := he') hF
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e),
      S = fun s => defectFamily hE he hu hq (0, s) := ⟨_, rfl⟩
  rw [← hS]
  refine SpectralFlow.GapResolvent.segmentFlow_path_map one_pos ?_ ?_ (injective_tripleIncl he')
    U V hUV fun s _ J => ?_
  · rw [hS]
    exact (Continuous.comp (g := defectFamily hE he hu hq) (f := fun s : ℝ => (0, s))
      (continuous_defectFamily hE he hu hq) (continuous_const.prodMk continuous_id)).continuousOn
  · intro s _
    rw [hS]
    exact (compactResolvent_defectFamily hE he hu hq hq1 (0, s)).gapResolvent 1
  refine Lp.ext ?_
  have hfam := coeFn_defectFamily_zero hE he hu hq s J
  filter_upwards [coeFn_defectFamily_zero hE he' hu' hq' s (V J), hV J, hU (S s J),
    hmp.quasiMeasurePreserving.ae hfam] with x h1 h2 h3 h4
  rw [hS] at h3
  simp only [hS]
  rw [h1, h3, h4, h2, Cylinder.linearizationSymbol_of_identification
      (isFrameIdentification_of_diffeomorph hF) hu (fun y _ => hdir y) (mem_univ x),
    turnDefect_of_identification (he := he) (he' := he') (q := q)
      (isFrameIdentification_of_diffeomorph hF) (mem_univ x) (hq.mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall hqq)]
  rfl

/-- **The parity goes over along a diffeomorphism carrying the frame**, to that of the composed
unit field. -/
theorem turnParity_eq_of_diffeomorph (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I' E ∞ e' univ) (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I' I'.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I' N)) ∧
      ∀ x, u' x ≠ 0)
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1)
    {q' : N → Fin 3 → ℝ} (hq' : ContMDiff I' 𝓘(ℝ, Fin 3 → ℝ) ∞ q') (hqq : ∀ x, q' x = q (F x)) :
    turnParity hE he' hu' hq' = turnParity hE he hu hq := by
  have h₀ : ContMDiff I I.tangent ∞ (fun x => (⟨x, e 0 x⟩ : TangentBundle I M)) ∧
      ∀ x, e 0 x ≠ 0 :=
    ⟨contMDiff_totalSpace_of_isLocalFrameOn he 0,
      fun x => (he.linearIndependent (mem_univ x)).ne_zero 0⟩
  have h₀' : ContMDiff I' I'.tangent ∞ (fun x => (⟨x, e' 0 x⟩ : TangentBundle I' N)) ∧
      ∀ x, e' 0 x ≠ 0 :=
    ⟨contMDiff_totalSpace_of_isLocalFrameOn he' 0,
      fun x => (he'.linearIndependent (mem_univ x)).ne_zero 0⟩
  have hq1' : ∀ x, q' x ⬝ᵥ q' x = 1 := fun x => by rw [hqq]; exact hq1 _
  rw [turnParity_eq_of_field hE he hu h₀ hq hq1, turnParity_eq_of_field hE he' hu' h₀' hq' hq1']
  have h := segmentFlow_defectFamily_diffeomorph hE he he' hF h₀ h₀'
    (fun x => direction_frame_self he he' 0 x (F x)) hq hq1 hq' hqq
  unfold turnParity
  refine congrArg Int.negOnePow ?_
  unfold SpectralFlow.segmentFlow at h ⊢
  simpa [AffineMap.lineMap_apply_module] using h

end SeibergWitten

end
