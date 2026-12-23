/-
First lemmas: the maximum principle for spinors.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.SpinorMaximum.Basic

/-!
# The maximum principle for spinors: first lemmas
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-! ### Monopoles -/

variable {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {w : M → ℍ[ℝ] × (Fin 3 → ℝ)} {K : ℝ}

variable (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
  (hK0 : 0 ≤ K) (hK : ∀ k x, ‖spinorRemainder he u k x‖ ≤ K)
  (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w)
  (heq : ∀ x, seibergWittenAt he u η x (w x, fun i => frameDeriv e i w x) = 0)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M]

/-- Green's formula for the Laplacian of the frame. -/
theorem integral_mul_frameLaplacian_comm (he : IsLocalFrameOn I E ∞ e univ) {g χ : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) :
    ∫ x, χ x * ∑ i, (frameDeriv e i (frameDeriv e i g) x
        + frameDivergence he i x * frameDeriv e i g x) ∂frameVolume e =
      ∫ x, g x * ∑ i, (frameDeriv e i (frameDeriv e i χ) x
        + frameDivergence he i x * frameDeriv e i χ x) ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hei : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle I M) := fun i =>
    contMDiff_totalSpace_of_isLocalFrameOn he i
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f (frameVolume e) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL : ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → ∀ i, Continuous fun x =>
      frameDeriv e i (frameDeriv e i f) x + frameDivergence he i x * frameDeriv e i f x :=
    fun hf i => (contMDiff_frameDeriv (hei i) (contMDiff_frameDeriv (hei i) hf)).continuous.add
      ((continuous_frameDivergence he i).mul (contMDiff_frameDeriv (hei i) hf).continuous)
  have hA : ∀ i, Integrable (fun x => χ x * (frameDeriv e i (frameDeriv e i g) x
      + frameDivergence he i x * frameDeriv e i g x)) (frameVolume e) := fun i =>
    hint (hχ.continuous.mul (hL hg i))
  have hA' : ∀ i, Integrable (fun x => g x * (frameDeriv e i (frameDeriv e i χ) x
      + frameDivergence he i x * frameDeriv e i χ x)) (frameVolume e) := fun i =>
    hint (hg.continuous.mul (hL hχ i))
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hA i, integral_finsetSum _ fun i _ => hA' i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_eq_zero, ← integral_sub (hA i) (hA' i)]
  have hm := contMDiff_frameDeriv (hei i) hg
  have hm' := contMDiff_frameDeriv (hei i) hχ
  have h1 : ContMDiff I 𝓘(ℝ) ∞ fun x => χ x * frameDeriv e i g x :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℝ) hχ hm
  have h2 : ContMDiff I 𝓘(ℝ) ∞ fun x => g x * frameDeriv e i χ x :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℝ) hg hm'
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    (integral_frameDeriv_add_frameDivergence_smul he i ((h1.sub h2).of_le (by simp))
      (HasCompactSupport.of_compactSpace _))
  have hs := frameDeriv_fun_add e i ((h1.sub h2).mdifferentiableAt (x := x) h0)
    (h2.mdifferentiableAt (x := x) h0)
  simp only [sub_add_cancel] at hs
  have e1 : frameDeriv e i (fun y => χ y * frameDeriv e i g y) x =
      frameDeriv e i χ x * frameDeriv e i g x + χ x * frameDeriv e i (frameDeriv e i g) x :=
    frameDeriv_fun_bilin e i (ContinuousLinearMap.mul ℝ ℝ) (hχ.mdifferentiableAt h0)
      (hm.mdifferentiableAt h0)
  have e2 : frameDeriv e i (fun y => g y * frameDeriv e i χ y) x =
      frameDeriv e i g x * frameDeriv e i χ x + g x * frameDeriv e i (frameDeriv e i χ) x :=
    frameDeriv_fun_bilin e i (ContinuousLinearMap.mul ℝ ℝ) (hg.mdifferentiableAt h0)
      (hm'.mdifferentiableAt h0)
  simp only [smul_eq_mul]
  linear_combination e2 - e1 + hs

end SeibergWitten
