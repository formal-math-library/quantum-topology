/-
The parity on a piece under a diffeomorphism carrying the frame.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.DiffeomorphFlow
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.Segment

/-!
# The parity on a piece along a diffeomorphism

A diffeomorphism of manifolds with ends which carries one frame to the other and one direction to
the other carries the operators of a segment to those of the corresponding one, so the parities
of the two segments agree.

## Main results

* `SeibergWitten.Cylinder.linearizationField_of_diffeomorph`: the parts of order zero agree.
* `SeibergWitten.Cylinder.pieceParity_diffeomorph`: the parities agree.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- Scaled maps keep being symmetric. -/
private theorem inner_smul_comm {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : W →L[ℝ] W} (h : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (s : ℝ) (v w : W) :
    ⟪(s • A) v, w⟫ = ⟪v, (s • A) w⟫ := by
  simp [inner_smul_left, inner_smul_right, h]

/-- A scaled vanishing map vanishes. -/
private theorem smul_eq_zero_of_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : W →L[ℝ] W} (h : A = 0) (s : ℝ) : s • A = 0 := by
  rw [h, smul_zero]

/-- A scaled bounded field is bounded. -/
private theorem memLp_scalar_smul {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : X → V →L[ℝ] W} (hF : MemLp F ∞ μ) (s : ℝ) : MemLp (fun x => s • F x) ∞ μ :=
  MemLp.const_smul (F := V →L[ℝ] W) hF s

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I' N] [T2Space N] [SigmaCompactSpace N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : N) → TangentSpace I' x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I' E ∞ e' univ}
  {F : N ≃ₘ^∞⟮I', I⟯ M}
  {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I' x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I M] [BoundarylessManifold I' N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N] in
/-- **The parts of order zero agree** along a diffeomorphism carrying frame and direction. -/
theorem linearizationField_of_diffeomorph [CompleteSpace E]
    (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hdir : ∀ x, direction he' u' x = direction he u (F x)) {c : M → C₇} {c' : N → C₇}
    (hc : ∀ x, c' x = c (F x)) (x : N) :
    linearizationField he' u' c' x = linearizationField he u c (F x) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [linearizationField, _root_.add_apply, baseAt_apply, hc x, hdir x]
  rw [linearizationSymbol_of_identification (isFrameIdentification_of_diffeomorph hF) hu
    (fun y _ => hdir y) (mem_univ x)]
  rfl

/-- **The parity does not change along a diffeomorphism** carrying frame, direction,
configurations and the term of order zero. -/
theorem pieceParity_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    {τ : M → ℝ} (h : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hdir : ∀ x, direction he' u' x = direction he u (F x))
    {A : M → TripleSpace →L[ℝ] TripleSpace} {A' : N → TripleSpace →L[ℝ] TripleSpace}
    (hAA : ∀ x, A' x = A (F x)) (hAsymm : ∀ x v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) {R : ℝ}
    (hR : ∀ x, R < τ x → A x = 0) {σ : ℝ} (hσ : σ ≠ 0) {ρ f : M → C₇} {ρ' f' : N → C₇}
    (hρρ : ∀ x, ρ' x = ρ (F x)) (hff : ∀ x, f' x = f (F x))
    (hρl : Tendsto ρ (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (hfl : Tendsto f (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0))) :
    pieceParity he' u' A' ρ' f' = pieceParity he u A ρ f := by
  have hmp := measurePreserving_of_diffeomorph hF
  have key : ∀ {W : Type} [NormedAddCommGroup W] {G : M → W} {G' : N → W},
      (∀ x, G' x = G (F x)) → (MemLp G' ∞ (frameVolume e') ↔ MemLp G ∞ (frameVolume e)) := by
    intro W _ G G' hG
    rw [show G' = G ∘ F from funext hG, ← hmp.map_eq]
    exact F.toHomeomorph.measurableEmbedding.memLp_map_measure_iff.symm
  have iρ := key (linearizationField_of_diffeomorph hF hu hdir hρρ)
  have if' := key (linearizationField_of_diffeomorph hF hu hdir hff)
  have iA := key hAA
  by_cases hm : MemLp (linearizationField he u ρ) ∞ (frameVolume e) ∧
      MemLp (linearizationField he u f) ∞ (frameVolume e) ∧ MemLp A ∞ (frameVolume e)
  swap
  · rw [pieceParity, pieceParity, dif_neg hm, dif_neg (by rwa [iρ, if', iA])]
  obtain ⟨hρ, hf, hA⟩ := hm
  rw [pieceParity_eq (iρ.2 hρ) (if'.2 hf) (iA.2 hA), pieceParity_eq hρ hf hA]
  refine congrArg Int.negOnePow ?_
  set c : ℝ → M → C₇ := fun s x => (1 - s) • ρ x + s • f x
  set B : ℝ → M → TripleSpace →L[ℝ] TripleSpace := fun s x => (1 - s) • A x
  have hc : ∀ s, MemLp (linearizationField he u (c s)) ∞ (frameVolume e) :=
    memLp_linearizationField_segment hρ hf
  have hB : ∀ s, MemLp (B s) ∞ (frameVolume e) := fun s =>
    memLp_scalar_smul hA (1 - s)
  have hS : Continuous fun s => boundedLinearization he u (c s) (hc s) +
      fieldMulL (frameVolume e) (B s) (hB s) ∘L tripleIncl he :=
    AffineMap.lineMap_continuous.congr fun s => (perturbed_lineMap hρ hf hA s).symm
  obtain ⟨g, hg, hgap⟩ := exists_forall_gapResolvent_perturbed h hu (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) hc (σ := fun _ => σ) (fun _ _ => hσ)
    (fun s _ => by
      have hl := (hρl.const_smul (1 - s)).add (hfl.const_smul s)
      rwa [← add_smul, sub_add_cancel, one_smul] at hl)
    hB (fun s _ x v w => inner_smul_comm (hAsymm x) (1 - s) v w)
    (fun s _ => ⟨R, fun x hx => smul_eq_zero_of_eq (hR x hx) (1 - s)⟩) hS.continuousOn
  have h2 := segmentFlow_diffeomorph (he' := he') (u' := u') hF hu hdir hc
    (c' := fun s x => (1 - s) • ρ' x + s • f' x)
    (fun s => memLp_linearizationField_segment (iρ.2 hρ) (if'.2 hf) s)
    (fun s _ x => by simp only [c, hρρ x, hff x]) hB
    (A' := fun s x => (1 - s) • A' x)
    (fun s => memLp_scalar_smul (iA.2 hA) (1 - s))
    (fun s _ x => by simp only [B, hAA x]) hg hS.continuousOn hgap
  refine Eq.trans ?_ (h2.trans ?_) <;> refine SpectralFlow.segmentFlow_congr _ fun t => ?_
  · exact (perturbed_lineMap _ _ _ _).symm
  · exact perturbed_lineMap hρ hf hA _

end SeibergWitten.Cylinder

end
