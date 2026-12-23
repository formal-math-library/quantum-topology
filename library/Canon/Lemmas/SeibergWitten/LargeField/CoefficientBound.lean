/-
Bounds for the coefficients in the Laplacians of solutions.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.SeibergWitten.LargeField.Laplacian

/-!
# The coefficients in the Laplacians of solutions

The constants in the inequalities for the Laplacians of the spinor and of the curvature of a
solution depend on bounds for finitely many functions alone. So they are uniform for a compact
family of frames, unit fields and perturbations.

## Main definition

* `SeibergWitten.LargeField.HasCoefficientBound he v b K`: these functions are at most `K`.

## Main result

* `SeibergWitten.LargeField.exists_hasCoefficientBound`: the uniform bound.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The functions on which the constants in the Laplacians of solutions depend are at most `K`: the
curvature and the divergences of the frame, the derivatives of the field `v`, the field `b` and the
second derivatives of both which occur in the Hodge Laplacian. -/
structure HasCoefficientBound {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (v b : Y → Fin 3 → ℝ) (K : ℝ) :
    Prop where
  nonneg : 0 ≤ K
  leftCurvature_le (k : Fin 3) (y : Y) : ‖leftCurvature (fun i j m => structureFunction he i j m y)
    (fun i => spinCoeff he i y) (fun i j => frameDeriv e i (spinCoeff he j) y) k‖ ≤ K
  frameDivergence_le (i : Fin 3) (y : Y) : ‖frameDivergence he i y‖ ≤ K
  imQ_le (y : Y) : ‖imQ (b y)‖ ≤ K
  unitDeriv_le (i : Option (Fin 3)) (y : Y) : ‖unitDeriv he i (fun y => imQ (v y)) y‖ ≤ K
  unitDeriv_unitDeriv_le (i : Option (Fin 3)) (y : Y) :
    ‖unitDeriv he i (unitDeriv he i fun y => imQ (v y)) y‖ ≤ K
  curl_curl_le (k : Fin 3) (y : Y) :
    ‖frameCurl he (fun i y => frameCurl he (fun i y => v y i) i y) k y‖ ≤ K
  curl_neg_curl_le (k : Fin 3) (y : Y) :
    ‖frameCurl he (fun i y => -frameCurl he (fun i y => b y i) i y) k y‖ ≤ K
  codifferential_le (i : Fin 3) (y : Y) :
    ‖frameDeriv e i (FrameHodge.codifferential he fun i y => v y i) y‖ ≤ K
  codifferential_le' (i : Fin 3) (y : Y) :
    ‖frameDeriv e i (FrameHodge.codifferential he fun i y => b y i) y‖ ≤ K

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ} (hE : IsFrameFamily e)

namespace IsFrameFamily

include hE in
theorem frameDivergence (i : Fin 3) :
    IsSmoothFunctionFamily fun w => Manifold.frameDivergence (he w) i :=
  .sum fun _ => hE.structureFunction he _ _ _

variable {c : W → Y → Fin 3 → ℝ} (hc : IsSmoothFunctionFamily c)

include hE hc in
theorem frameCurl : IsSmoothFunctionFamily fun w y k =>
    Manifold.frameCurl (he w) (fun i y => c w y i) k y :=
  have hi (k : Fin 3) : IsSmoothFunctionFamily fun w y => c w y k := contMDiff_pi_space.1 hc k
  contMDiff_pi_space.2 fun k => ((hE.frameDeriv (hi (k + 2)) (k + 1)).sub
    (hE.frameDeriv (hi (k + 1)) (k + 2))).sub (.sum fun l =>
      (hE.structureFunction he _ _ l).smul (hi l))

include hE hc in
theorem codifferential : IsSmoothFunctionFamily fun w =>
    FrameHodge.codifferential (he w) fun i y => c w y i :=
  have hi (k : Fin 3) : IsSmoothFunctionFamily fun w y => c w y k := contMDiff_pi_space.1 hc k
  ContMDiff.neg (IsSmoothFunctionFamily.sum fun i => (hE.frameDeriv (hi i) i).add
    ((hE.frameDivergence (he := he) i).smul (hi i)))

end IsFrameFamily

include hE in
/-- **The uniform bound of the coefficients** for a compact family. -/
theorem exists_hasCoefficientBound [CompactSpace Y] {M : Set W} (hM : IsCompact M)
    {v b : W → Y → Fin 3 → ℝ} (hv : IsSmoothFunctionFamily v) (hb : IsSmoothFunctionFamily b) :
    ∃ K, ∀ w ∈ M, HasCoefficientBound (he w) (v w) (b w) K := by
  have hV : IsSmoothFunctionFamily fun w y => imQ (v w y) := imQCLM.contMDiff.comp hv
  have hB : IsSmoothFunctionFamily fun w y => imQ (b w y) := imQCLM.contMDiff.comp hb
  have hp {c : W → Y → Fin 3 → ℝ} (hc : IsSmoothFunctionFamily c) (k : Fin 3) :
      IsSmoothFunctionFamily fun w y => c w y k := contMDiff_pi_space.1 hc k
  have hcv := hE.frameCurl (he := he) hv
  have hcb : IsSmoothFunctionFamily fun w y k => -frameCurl (he w) (fun i y => b w y i) k y :=
    contMDiff_pi_space.2 fun k => (hp (hE.frameCurl (he := he) hb) k).neg
  obtain ⟨K₁, hK₁, h₁⟩ := exists_norm_le_of_isCompact hM
    fun k => isSmoothFunctionFamily_leftCurvature (he := he) hE k
  obtain ⟨K₂, hK₂, h₂⟩ := exists_norm_le_of_isCompact hM
    fun i => hE.frameDivergence (he := he) i
  obtain ⟨K₃, hK₃, h₃⟩ := exists_norm_le_of_isCompact hM
    fun _ : Fin 1 => hB
  obtain ⟨K₄, hK₄, h₄⟩ := exists_norm_le_of_isCompact hM fun i => hE.unitDeriv he hV i
  obtain ⟨K₅, hK₅, h₅⟩ := exists_norm_le_of_isCompact hM
    fun i => hE.unitDeriv he (hE.unitDeriv he hV i) i
  obtain ⟨K₆, hK₆, h₆⟩ := exists_norm_le_of_isCompact hM
    (hp (hE.frameCurl (he := he) hcv))
  obtain ⟨K₇, hK₇, h₇⟩ := exists_norm_le_of_isCompact hM
    (hp (hE.frameCurl (he := he) hcb))
  obtain ⟨K₈, hK₈, h₈⟩ := exists_norm_le_of_isCompact hM
    fun i => hE.frameDeriv (hE.codifferential (he := he) hv) i
  obtain ⟨K₉, hK₉, h₉⟩ := exists_norm_le_of_isCompact hM
    fun i => hE.frameDeriv (hE.codifferential (he := he) hb) i
  refine ⟨K₁ + K₂ + K₃ + K₄ + K₅ + K₆ + K₇ + K₈ + K₉, fun w hw => ⟨by positivity,
    fun k y => (h₁ k w hw y).trans ?_, fun k y => (h₂ k w hw y).trans ?_,
    fun y => (h₃ 0 w hw y).trans ?_, fun k y => (h₄ k w hw y).trans ?_,
    fun k y => (h₅ k w hw y).trans ?_, fun k y => (h₆ k w hw y).trans ?_,
    fun k y => (h₇ k w hw y).trans ?_, fun k y => (h₈ k w hw y).trans ?_,
    fun k y => (h₉ k w hw y).trans ?_⟩⟩ <;> linarith

end SeibergWitten.LargeField
