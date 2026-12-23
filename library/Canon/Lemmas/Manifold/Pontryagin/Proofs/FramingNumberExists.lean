/-
Every smooth framing of a closed three-manifold has a Pontryagin number.
-/
import Canon.Lemmas.Bordism.BoundingFundamentalCycle
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ThreeBound
import Canon.Lemmas.Manifold.Pontryagin.CollarCoframe
import Canon.Lemmas.Manifold.SignatureExistsUnique

/-!
# Existence of Pontryagin numbers of framings

A closed oriented three-manifold bounds a compact oriented four-manifold, which has a signature
and a smooth connection for which the trivialisation by the outward normal and a given smooth
framing is parallel near the boundary.

## Main results

* `Manifold.exists_isFramingNumber`.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Orientation (𝓡 3) M}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [T2Space M] [CompactSpace M] in
/-- A bounding manifold of a three-manifold has a signature. -/
theorem exists_isSignature_bounding (W : BordismB.Bounding (𝓡 3) M o) :
    ∃ s : ℤ, IsSignature 1 W.orientation s := by
  obtain ⟨w, hw⟩ := W.exists_isFundamentalCycle
  have h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = 2 * 1 + 2 * 1 := by simp
  revert w
  rw [h]
  intro w hw
  exact exists_isSignature_of_isFundamentalCycle hw

/-- **Every smooth framing of a closed three-manifold has a Pontryagin number.** -/
theorem exists_isFramingNumber (hf : IsFraming o τ)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) :
    ∃ p, IsFramingNumber o τ p := by
  obtain ⟨W, -⟩ := ({ carrier := M, orientation := o } :
    BordismB.ClosedOrientedManifold 3).exists_componentwise_bounding
  obtain ⟨s, hs⟩ := exists_isSignature_bounding W
  obtain ⟨cov, hcov, hpar⟩ := exists_connection_isParallelNearBoundary W hτ
  exact ⟨_, hf, hτ, W, s, cov, hs, hcov, hpar, rfl⟩

end Manifold

end
