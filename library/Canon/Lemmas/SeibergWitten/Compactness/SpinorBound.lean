/-
The pointwise bound of the spinor of a monopole by the scalar curvature and the perturbation.
-/
import Canon.Lemmas.SeibergWitten.Compactness.FrameScalarCurvature
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.SpinorMaximum
import Canon.Lemmas.SeibergWitten.GaugeGroup.SmoothConjugation

/-!
# The bound of the spinor of a monopole by the scalar curvature

On a closed three-manifold with a frame let `s` be a lower bound of the scalar curvature and `B` a
bound of the perturbation `η` at every point.  At a maximum of `|ψ|²` for a smooth monopole
`(ψ, A)` the formula of Weitzenböck gives `|ψ|² ≤ -2 s + 4 B` or `ψ = 0`.

## Main results

* `SeibergWitten.norm_sq_le_max_of_seibergWittenAt`: the bound for a smooth solution.
* `SeibergWitten.IsMonopole.norm_sq_le_max_of_contMDiff`: the bound for every monopole of a
  smooth perturbation.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {w : M → ℍ[ℝ] × (Fin 3 → ℝ)} {s B : ℝ}

/-- **The spinor of a smooth solution is bounded by the scalar curvature and the perturbation.** -/
theorem norm_sq_le_max_of_seibergWittenAt (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w)
    (heq : ∀ x, seibergWittenAt he u η x (w x, fun i => frameDeriv e i w x) = 0)
    (hs : ∀ x, s ≤ frameScalarCurvature he x)
    (hB : ∀ x, √(∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2) ≤ B) (x : M) :
    ‖(w x).1‖ ^ 2 ≤ max 0 (-2 * s + 4 * B) := by
  have hψ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (w y).1 :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hw
  have hg : ContMDiff I 𝓘(ℝ) ∞ fun y => ⟪(w y).1, (w y).1⟫ :=
    contMDiff_bilin (innerSL ℝ) hψ hψ
  have : Nonempty M := ⟨x⟩
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg.continuous.continuousOn
  have hmax : ∀ y, ⟪(w y).1, (w y).1⟫ ≤ ⟪(w q).1, (w q).1⟫ := fun y => hq (mem_univ y)
  have hx : ‖(w x).1‖ ^ 2 ≤ ‖(w q).1‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using hmax x
  refine hx.trans ?_
  have h1 := (frameLaplacian_norm_sq_monopole hdir hn hw heq q).symm.trans_le
    (frameLaplacian_nonpos_of_isMax he hg hmax)
  have hR := sum_inner_spinorRemainder hdir hn q (w q).1
    fun i => spinorDeriv he u q (w q).2 (w q).1 (fun j => (frameDeriv e j w q).1) i
  have h2 : 0 ≤ ∑ i, ‖spinorDeriv he u q (w q).2 (w q).1 (fun j => (frameDeriv e j w q).1) i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h3 := sum_cliffordCLM_sq (hn q) (w q).1
  have h4 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun k : Fin 3 => -η q ![e (k + 1) q, e (k + 2) q])
    fun k => cliffordCLM k (w q).1 ((w q).1 * imQ (direction he u q))
  simp only [neg_sq] at h4
  have h5 : √(‖(w q).1‖ ^ 4) = ‖(w q).1‖ ^ 2 := by
    rw [show ‖(w q).1‖ ^ 4 = (‖(w q).1‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [h3, h5] at h4
  have h6 := h4.trans (mul_le_mul_of_nonneg_right (hB q) (sq_nonneg ‖(w q).1‖))
  have h7 : ∑ k : Fin 3, curvature he u q (w q).2 (fun m => (frameDeriv e m w q).2) (k + 1) (k + 2)
        * cliffordCLM k (w q).1 ((w q).1 * imQ (direction he u q)) =
      (∑ k : Fin 3, -η q ![e (k + 1) q, e (k + 2) q]
        * cliffordCLM k (w q).1 ((w q).1 * imQ (direction he u q)))
        - (1 / 4) * ‖(w q).1‖ ^ 4 := by
    rw [← h3, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [curvature_eq_of_seibergWittenAt (heq q) k]
    ring
  rcases (sq_nonneg ‖(w q).1‖).eq_or_lt with h0 | h0
  · exact le_max_of_le_left h0.symm.le
  · refine le_max_of_le_right ?_
    have h8 : ‖(w q).1‖ ^ 2 * (‖(w q).1‖ ^ 2 + 8 * quarterScalar he q - 4 * B) ≤ 0 := by
      linarith [h1, hR, h2, h6, h7]
    linarith [nonpos_of_mul_nonpos_right h8 h0, hs q, four_mul_quarterScalar he q]

end SeibergWitten

namespace SeibergWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {s B : ℝ}

/-- **The spinor of a monopole is bounded by the scalar curvature and the perturbation.**  Up to
gauge the monopole is smooth, and the norm of the spinor does not depend on the gauge. -/
theorem IsMonopole.norm_sq_le_max_of_contMDiff (hE : Module.finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) {c : Configuration he}
    (hc : IsMonopole he u η c) (hs : ∀ x, s ≤ frameScalarCurvature he x)
    (hB : ∀ x, √(∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2) ≤ B) :
    ∀ᵐ x ∂frameVolume e, ‖(c.1 x).1.1‖ ^ 2 ≤ max 0 (-2 * s + 4 * B) := by
  obtain ⟨f, c', hf, hsol, hcf, γ, hγ, -, dγ, -, hcc⟩ := exists_smooth_gaugeEquivalent hE hu hη hc
  have hn := fun x => direction_sq_add_sq_add_sq he u (hu.2 x)
  filter_upwards [hcf, hcc, hγ.2] with x h1 h2 h3
  rw [← norm_spinorSMul (hn x) (z := (γ x)⁻¹) (by rw [norm_inv, h3, inv_one]), ← h2.1, h1]
  exact norm_sq_le_max_of_seibergWittenAt (contMDiff_direction he u hu.1 hu.2) hn hf hsol hs hB x

end SeibergWitten

end
