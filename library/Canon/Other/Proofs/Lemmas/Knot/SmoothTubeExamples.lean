import Canon.Other.Proofs.Lemmas.Knot.StandardSmoothTube
import Canon.Other.Proofs.Lemmas.Knot.Trefoil.SmoothTube
import Canon.Other.Proofs.Lemmas.Knot.TwistedTube
import Canon.Other.Proofs.Manifold.SmoothTube

/-!
# Examples of smooth tubes
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

attribute [local instance] finrank_real_complex_fact'

/-- The standard tube is smooth. -/
theorem isSmoothTube_standardTube : IsSmoothTube standardTube :=
  ⟨scaledStandardTubeMap 1, isOpenEmbedding_scaledStandardTubeMap one_ne_zero,
    contMDiff_scaledStandardTubeMap 1, injective_mfderiv_scaledStandardTubeMap one_ne_zero,
    fun p => by simp [standardTube, scaledStandardTubeMap]⟩

/-- The tube of the trefoil is smooth. -/
theorem KnotExample.isSmoothTube_trefoilTube : IsSmoothTube trefoilTube :=
  ⟨trefoilTubeMap, isOpenEmbedding_trefoilTubeMap,
    isOrientedTube_trefoilTubeMap.isLocalDiffeomorph.contMDiff, fun p =>
      ((isOrientedTube_trefoilTubeMap.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv
        (by simp)).injective, fun _ => rfl⟩

/-- A smooth map with a smooth left inverse has injective differentials. -/
theorem mfderiv_injective_of_leftInverse {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {f g : M → M} (hf : ContMDiff I I ∞ f)
    (hg : ContMDiff I I ∞ g) (h : Function.LeftInverse g f) (x : M) :
    Function.Injective (mfderiv I I f x) := fun v w e => by
  have := mfderiv_comp x (hg.mdifferentiableAt (by simp) (x := f x))
    (hf.mdifferentiableAt (by simp) (x := x))
  rw [h.id, mfderiv_id] at this
  simpa [e] using (congrArg (fun T => T v) this).trans
    ((congrArg (fun y => mfderiv I I g (f x) y) e).trans (congrArg (fun T => T w) this).symm)

/-- The twisted standard tube is smooth. -/
theorem isSmoothTube_twistedStandardTube : IsSmoothTube twistedStandardTube := by
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) :=
    contMDiff_coe_sphere (n := 1)
  have hinv : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => ((z⁻¹ : Circle) : ℂ) :=
    hcoe.comp contMDiff_id.inv
  have ht : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ circleFullTwist :=
    contMDiff_fst.prodMk ((contDiff_mul.contMDiff).comp
      ((hcoe.comp contMDiff_fst).prodMk_space contMDiff_snd))
  have ht' : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ circleFullTwist.symm :=
    contMDiff_fst.prodMk ((contDiff_mul.contMDiff).comp
      ((hinv.comp contMDiff_fst).prodMk_space contMDiff_snd))
  refine ⟨scaledStandardTubeMap 1 ∘ circleFullTwist,
    (isOpenEmbedding_scaledStandardTubeMap one_ne_zero).comp circleFullTwist.isOpenEmbedding,
    (contMDiff_scaledStandardTubeMap 1).comp ht, fun p => ?_,
    fun p => by simp [twistedStandardTube, scaledStandardTubeMap, circleFullTwist]⟩
  rw [mfderiv_comp p ((contMDiff_scaledStandardTubeMap 1).mdifferentiableAt (by simp))
    (ht.mdifferentiableAt (by simp))]
  exact (injective_mfderiv_scaledStandardTubeMap one_ne_zero _).comp
    (mfderiv_injective_of_leftInverse ht ht' circleFullTwist.left_inv p)

end Canon

end
