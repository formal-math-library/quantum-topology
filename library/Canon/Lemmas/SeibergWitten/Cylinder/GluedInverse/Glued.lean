/-
The pieces of the operator at a glued configuration.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedInverse
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration

/-!
# The pieces at a glued configuration

The glued configuration differs from that of the end by the part of it which is cut off, so it is
close to it on the support of any cut-off where that part is small.  The neck is a piece of the
manifold itself.

## Main results

* `SeibergWitten.Cylinder.isModelPiece_glued`: the piece of the ends.
* `SeibergWitten.Cylinder.isModelPiece_self`: a piece of the manifold itself, such as the neck.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion
open Set Filter Manifold Quaternion MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : N) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
  {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I x}
  {j : OpenPartialHomeomorph N M} {δ δ₁ η a : ℝ} {χ φ : N → ℝ} {χ' φ' : M → ℝ}

omit [T2Space M] [SigmaCompactSpace M] [T2Space N] in
/-- **The piece of the ends at a glued configuration** `R + χ' d`: the model is the operator at
`R ∘ j + d`, and the cut-off `φ` of the piece sees the part `(1 - χ) d` only where it is small. -/
theorem isModelPiece_glued (hj : IsFrameIdentification e' e j) (hφ : IsSharedCutoff e j δ₁ φ φ')
    (h : IsSharedCutoff e j δ χ χ') (hdir : ∀ x ∈ j.source, direction he' u' x = direction he u (j x))
    {R : Configuration he} {d : Configuration he'} {c : Configuration he}
    (hc : IsGlued j χ' R d c)
    (hd : ∀ᵐ x ∂frameVolume e', φ x ≠ 0 → |1 - χ x| * ‖(d.1 x).1‖ ≤ η)
    {cM : M → C₇} (hcM : ∀ᵐ y ∂frameVolume e, cM y = (c.1 y).1)
    {c' : N → C₇} (hc' : ∀ᵐ x ∂frameVolume e', x ∈ j.source → c' x = (R.1 (j x)).1 + (d.1 x).1)
    {T' : ↥(frameSobolevJets V₈ he') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hT' : ∀ J, T' J =ᵐ[frameVolume e']
      fun x => tripleEquiv (linearizationSymbol he' u' x (c' x).1 (c' x).2 (J.1 x)))
    (hbound : ∀ J, ‖J‖ ≤ a * ‖T' J‖) :
    IsModelPiece he he' u u' j δ₁ φ φ' cM η a := by
  refine ⟨hj, hφ, hdir, c', T', hT', ?_, fun J _ => hbound J⟩
  filter_upwards [hd, hc', hj.ae_eq_comp hcM, hj.ae_eq_comp hc] with x hdx hcx hMx hgx hφx
  have hx : x ∈ j.source := hφ.tsupport_subset (subset_tsupport φ hφx)
  rw [hcx hx, hMx hx, hgx hx]
  simp only [Prod.fst_add, h.apply_eq x hx, j.left_inv hx]
  refine le_trans (le_of_eq ?_) (hdx hφx)
  rw [show (R.1 (j x)).1 + (d.1 x).1 - ((R.1 (j x)).1 + χ x • (d.1 x).1) =
      (1 - χ x) • (d.1 x).1 by rw [sub_smul, one_smul]; abel, norm_smul, Real.norm_eq_abs]

omit [T2Space M] [SigmaCompactSpace M] in
/-- **A piece of the manifold itself**, bounded below on jets supported where the cut-off is. -/
theorem isModelPiece_self {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (h1 : ∀ y, |ψ y| ≤ 1)
    (hδ : 0 ≤ δ) (hd : ∀ i y, |frameDeriv e i ψ y| ≤ δ) (hη : 0 ≤ η) {c : M → C₇}
    {T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hT : ∀ J, T J =ᵐ[frameVolume e]
      fun y => tripleEquiv (linearizationSymbol he u y (c y).1 (c y).2 (J.1 y)))
    (hbound : ∀ J ∈ supportedJets he (tsupport ψ), ‖J‖ ≤ a * ‖T J‖) :
    IsModelPiece he he u u (OpenPartialHomeomorph.ofSet univ isOpen_univ) δ ψ ψ c η a := by
  refine ⟨IsFrameIdentification.ofSet isOpen_univ,
    ⟨hψ, hψ, subset_univ _, subset_univ _, fun _ _ => rfl, h1, hδ, hd⟩, fun _ _ => rfl, c, T, hT,
    ae_of_all _ fun x _ => ?_, hbound⟩
  simpa using hη

end SeibergWitten.Cylinder
