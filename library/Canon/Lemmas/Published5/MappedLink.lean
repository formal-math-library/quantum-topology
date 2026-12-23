/-
The image of an attaching link under a diffeomorphism.
-/
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Published5.Cerf.AttachingLink

/-!
# Images of attaching links

A diffeomorphism of four-manifolds carries an attaching link to an attaching link.

## Main definitions

* `Published5.Cerf.AttachingLink.map`: the image of an attaching link.
-/

open Manifold Set
open scoped Manifold ContDiff

noncomputable section

namespace Published5.Cerf.AttachingLink

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [IsManifold (𝓡 4) ∞ N]

/-- The image of an attaching link under a diffeomorphism. -/
def map (L : AttachingLink M) (φ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N) : AttachingLink N where
  cut := L.cut ∘ φ.symm
  contMDiff_cut := L.contMDiff_cut.comp φ.symm.contMDiff
  isRegularValue_cut x hx := by
    obtain ⟨hd, hs⟩ := L.isRegularValue_cut (φ.symm x) hx
    have h := φ.symm.contMDiff.mdifferentiableAt (x := x) (by simp)
    refine ⟨hd.comp x h, ?_⟩
    rw [mfderiv_comp x hd h]
    exact hs.comp (φ.symm.mfderivToContinuousLinearEquiv (by simp) x).surjective
  isCompact_nonpos := φ.symm.toHomeomorph.isCompact_preimage.2 L.isCompact_nonpos
  isNondegenerate_of_neg p hp hp' := by
    have hφ : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ φ.symm p := φ.symm.isLocalDiffeomorph p
    have h := (isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hφ
      (L.contMDiff_cut.mdifferentiableAt (by simp))).1 hp
    exact (isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hφ
      (Filter.Eventually.of_forall fun y => L.contMDiff_cut y)
      BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint).2
      (L.isNondegenerate_of_neg _ h hp')
  index_le_one_of_neg p hp hp' := by
    have hφ : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ φ.symm p := φ.symm.isLocalDiffeomorph p
    have h := (isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hφ
      (L.contMDiff_cut.mdifferentiableAt (by simp))).1 hp
    rw [morseIndex_comp_of_isLocalDiffeomorphAt hφ (L.contMDiff_cut _) h
      BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint]
    exact L.index_le_one_of_neg _ h hp'
  numTubes := L.numTubes
  tube i := φ ∘ L.tube i
  isTubeFamily := by
    refine ⟨fun i => φ.contMDiff.comp (L.isTubeFamily.contMDiff i),
      fun i t w => congrArg φ (L.isTubeFamily.periodic i t w), fun i p => ?_, fun i t w hw => ?_,
      fun i j s t w w' hw hw' h => L.isTubeFamily.injective i j s t w w' hw hw' (φ.injective h)⟩
    · exact (congrArg L.cut (φ.symm_apply_apply _)).trans (L.isTubeFamily.apply_eq_zero i p)
    · rw [mfderiv_comp (t, w) (φ.contMDiff.mdifferentiableAt (by simp))
        ((L.isTubeFamily.contMDiff i).mdifferentiableAt (by simp))]
      exact (φ.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
        (L.isTubeFamily.mfderiv_injective i t w hw)

end Published5.Cerf.AttachingLink
