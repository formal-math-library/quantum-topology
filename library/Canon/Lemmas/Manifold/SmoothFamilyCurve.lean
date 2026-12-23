/-
A smooth family of functions on a compact manifold is a smooth curve of continuous functions.
-/
import Canon.Lemmas.Analysis.SmoothFamilyContinuousMap
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smooth families as smooth curves

A function on `ℝ × M` which is smooth, `M` a compact manifold, gives a smooth curve in the Banach
space of continuous functions on `M`.

## Main results

* `Manifold.exists_contMDiff_timeDeriv`: the derivative in the parameter is jointly smooth.
* `Manifold.exists_contDiff_of_contMDiff`: the curve.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative in the parameter of a smooth family is a smooth family. -/
theorem exists_contMDiff_timeDeriv {F : ℝ → M → W}
    (hF : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, W) ∞ fun p : ℝ × M => F p.1 p.2) :
    ∃ F' : ℝ → M → W, (ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, W) ∞ fun p : ℝ × M => F' p.1 p.2) ∧
      ∀ s x, HasDerivAt (fun r => F r x) (F' s x) s := by
  set X : Fin 1 → (p : ℝ × M) → TangentSpace (𝓘(ℝ).prod I) p :=
    fun _ _ => ((1 : ℝ), 0) with hX
  have hXs : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      fun p => (⟨p, X 0 p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M)) := by
    have h1 : ContMDiff 𝓘(ℝ) (𝓘(ℝ)).tangent ∞
        fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    have h2 : ContMDiff I I.tangent ∞ fun x : M => (⟨x, 0⟩ : TangentBundle I M) :=
      Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)
    exact contMDiff_equivTangentBundleProd_symm.comp
      ((h1.comp contMDiff_fst).prodMk (h2.comp contMDiff_snd))
  refine ⟨fun s x => frameDeriv X 0 (fun p : ℝ × M => F p.1 p.2) (s, x),
    contMDiff_frameDeriv hXs hF, fun s x => ?_⟩
  have hc := (hF.mdifferentiableAt (by simp) (x := (s, x))).hasMFDerivAt.comp s
    (HasMFDerivAt.prodMk (hasMFDerivAt_id (I := 𝓘(ℝ)) s)
      (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := I) x s))
  have hd : DifferentiableAt ℝ (fun r : ℝ => F r x) s :=
    mdifferentiableAt_iff_differentiableAt.1 hc.mdifferentiableAt
  refine hd.hasDerivAt.congr_deriv ((fderiv_apply_one_eq_deriv (𝕜 := ℝ)).symm.trans ?_)
  exact DFunLike.congr_fun (mfderiv_eq_fderiv.symm.trans hc.mfderiv) (1 : ℝ)

/-- **A smooth family is a smooth curve of continuous functions.** -/
theorem exists_contDiff_of_contMDiff [CompactSpace M] {F : ℝ → M → W}
    (hF : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, W) ∞ fun p : ℝ × M => F p.1 p.2) :
    ∃ G : ℝ → C(M, W), ContDiff ℝ ∞ G ∧ ∀ s x, G s x = F s x := by
  choose D hD hD' using fun F : {F : ℝ → M → W //
      ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, W) ∞ fun p : ℝ × M => F p.1 p.2} =>
    exists_contMDiff_timeDeriv F.2
  let P : ℕ → {F : ℝ → M → W //
      ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, W) ∞ fun p : ℝ × M => F p.1 p.2} :=
    fun n => n.rec ⟨F, hF⟩ fun _ F => ⟨D F, hD F⟩
  let G : ℕ → ℝ → C(M, W) := fun n s =>
    ⟨fun x => (P n).1 s x, (P n).2.continuous.comp (Continuous.prodMk_right s)⟩
  refine ⟨G 0, ContinuousMap.contDiff_of_hasDerivAt_apply (G := G)
    (fun n => ContinuousMap.continuous_of_continuous_uncurry _ (P n).2.continuous)
    (fun n s x => hD' (P n) s x) 0, fun s x => rfl⟩

end Manifold
