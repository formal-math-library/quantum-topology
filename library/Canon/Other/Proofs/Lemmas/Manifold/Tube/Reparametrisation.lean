import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube
import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery

/-!
# Reparametrisations of oriented tubes

An oriented tube composed with a diffeomorphism of the solid torus whose lift to coordinates has
positive Jacobian is an oriented tube about its core.
-/

noncomputable section

open Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M} {τ : Circle × ℂ → M}

/-- A tube composed with a diffeomorphism of positive Jacobian is a tube about its core. -/
theorem IsOrientedTube.reparametrise (hτ : IsOrientedTube o K τ)
    (D : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ))
    (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hL : Differentiable ℝ L)
    (hcomm : ∀ v, D (solidTorusCoord v) = solidTorusCoord (L v))
    (hdet : ∀ v, 0 < LinearMap.det (fderiv ℝ L v).toLinearMap) :
    IsOrientedTube o (Set.range fun z : Circle => τ (D (z, 0))) (τ ∘ D) where
  isOpenEmbedding := hτ.isOpenEmbedding.comp D.toHomeomorph.isOpenEmbedding
  isLocalDiffeomorph p := (D.isLocalDiffeomorph p).comp _ _ (hτ.isLocalDiffeomorph (D p))
  range_core := rfl
  orientation v := by
    refine ⟨finrank_euclideanSpace_fin, ?_⟩
    have hf : (τ ∘ D) ∘ solidTorusCoord = (τ ∘ solidTorusCoord) ∘ L :=
      funext fun w => congrArg τ (hcomm w)
    have hsmooth : MDifferentiableAt (𝓡 3) (𝓡 3) (τ ∘ solidTorusCoord) (L v) := by
      have e : τ ∘ solidTorusCoord = (τ ∘ SolidTorus.cover) ∘ UnknotTube.splitEquiv := rfl
      rw [e]
      exact (((hτ.isLocalDiffeomorph _).mdifferentiableAt (by simp)).comp _
        (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))).comp _
        ((UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ)
          |>.differentiableAt.mdifferentiableAt)
    have hLv : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) L v := by
      unfold PreservesOrientationAt
      rw [show differential (𝓡 3) (𝓡 3) L v = fderiv ℝ L v from
        (hL v).hasFDerivAt.hasMFDerivAt.mfderiv]
      exact (preservesOrientation_self_iff_det_pos _ _).2 (hdet v)
    obtain ⟨_, h⟩ := (hτ.preservesOrientationAt_coord (L v)).comp hLv hsmooth
      (hL v).mdifferentiableAt
    have hv : IsPositiveFrame ((standardOrientation 3).orient v)
        fun i => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) := by
      convert isPositiveFrame_orientation_self ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) using 1
      · rfl
      · funext i; simp
    have := (h _).1 hv
    rw [← hf] at this
    exact this

/-- The translation of the disc factor by a real number. -/
def discTranslation (c : ℝ) :
    (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun p := (p.1, p.2 + (c : ℂ))
  invFun p := (p.1, p.2 - (c : ℂ))
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := contMDiff_fst.prodMk
    ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk
    ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_snd)

theorem discTranslation_apply (c : ℝ) (p : Circle × ℂ) :
    discTranslation c p = (p.1, p.2 + (c : ℂ)) := rfl

/-- A tube with its disc factor translated is a tube about its new core. -/
theorem IsOrientedTube.translate (hτ : IsOrientedTube o K τ) (c : ℝ) :
    IsOrientedTube o (Set.range fun z : Circle => τ (z, (c : ℂ))) (τ ∘ discTranslation c) := by
  have h := hτ.reparametrise (discTranslation c)
    (fun v => v + EuclideanSpace.single 1 c) (differentiable_id.add_const _)
    (fun v => by
      rw [discTranslation_apply]
      exact Prod.ext (by simp [solidTorusCoord])
        (Complex.ext (by simp [solidTorusCoord]) (by simp [solidTorusCoord])))
    fun v => by simp [fderiv_add_const]
  simpa [discTranslation_apply] using h

end Canon
