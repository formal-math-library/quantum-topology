/-
The two embeddings of the seam of a gluing.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.SeamForms
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.GluedPieces
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Pullback

/-!
# The seam embeddings as maps of the seam

The seam embeds openly into the boundary of each piece, preserving orientation into the first and
reversing it into the second.

## Main results

* `QuantisationTheory.BVBFV.isSeamMap_seam₁`, `QuantisationTheory.BVBFV.isSeamMap_seam₂`
-/

open Module Function Manifold
open scoped Manifold ContDiff
open _root_.BVBFV (PolarisedManifold BoundaryGluing)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- The seam in the first piece. -/
theorem isSeamMap_seam₁ :
    IsSeamMap G.seamOrientation P₁.boundaryOrientation G.seam₁ (1 : ℝ) where
  smooth := G.seam₁_spec.1
  injective := G.seam₁_spec.2.1.injective
  isOpenMap := (⟨G.seam₁_spec.2.1, G.seam₁_spec.2.2.2.1.isOpen⟩ :
    Topology.IsOpenEmbedding G.seam₁).isOpenMap
  bijective := G.bijective_mfderiv_seam₁
  mul_self := one_mul 1
  frameSign c s _ := by
    rw [one_mul]
    exact (frameSign_mfderiv_of_preservesAt (G.seam₁_spec.2.2.1 s)).2 _

/-- The seam in the second piece. -/
theorem isSeamMap_seam₂ :
    IsSeamMap G.seamOrientation P₂.boundaryOrientation G.seam₂ (-1 : ℝ) where
  smooth := G.seam₂_spec.1
  injective := G.seam₂_spec.2.1.injective
  isOpenMap := (⟨G.seam₂_spec.2.1, G.seam₂_spec.2.2.2.1.isOpen⟩ :
    Topology.IsOpenEmbedding G.seam₂).isOpenMap
  bijective := G.bijective_mfderiv_seam₂
  mul_self := by norm_num
  frameSign c s hs := by
    obtain ⟨A, hA, ho⟩ := G.seam₂_spec.2.2.1 s
    have : FiniteDimensional ℝ (TangentSpace (𝓡 n) s) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
    let bE := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
    set w := fun a => tangentCoordChange (𝓡 n) c s s
      (EuclideanSpace.single (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)) a) (1 : ℝ))
    have hdet := Manifold.det_tangentCoordChange_ne_zero' (𝓡 n) (M := G.S) (c := c) (c' := s) hs
      (mem_extChartAt_source s)
    let T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearMap.equivOfDetNeZero _ hdet
    let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) (G.seam₂ s)) :=
      ((bE.map T : Basis _ ℝ (EuclideanSpace ℝ (Fin n))) :
        Basis _ ℝ (TangentSpace (𝓡 n) s)).map A
    have hb : (fun a => mfderiv (𝓡 n) (𝓡 n) G.seam₂ s (w a)) = ⇑b := funext fun a => by
      show _ = A (T (bE a))
      refine (congrArg (mfderiv (𝓡 n) (𝓡 n) G.seam₂ s) ?_).trans (hA _).symm
      show (w a : EuclideanSpace ℝ (Fin n)) = T (bE a)
      simp [T, bE, w]
    have h := (frameSign_mfderiv_of_preservesAt (G.seam₂_spec.2.2.1 s)).2 w
    rw [hb] at h ⊢
    rw [← h, show (-P₂.boundaryOrientation).toFun (G.seam₂ s) =
      -(P₂.boundaryOrientation.toFun (G.seam₂ s)) from rfl, Manifold.frameSign_neg_basis]
    ring

end QuantisationTheory.BVBFV
