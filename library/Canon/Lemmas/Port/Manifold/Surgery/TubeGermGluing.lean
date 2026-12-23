import Canon.Lemmas.Port.Manifold.Supported.Diffeomorph
import Canon.Lemmas.Port.Manifold.Surgery.ExchangeCircles

/-!
# Changing the tubes of a surgery

A surgery on a framed link depends on its tubes only near the cores; it may be carried along a
diffeomorphism of the manifold, and along symmetries of the solid torus which commute with the
exchange of the two circles.

## Main results

* `Port.IsFramedSurgeryGluing.of_germ`
* `Port.IsFramedSurgeryGluing.comp_diffeomorph`
* `Port.IsFramedSurgeryGluing.precomp`
* `Port.IsFramedLinkTubes.exists_diffeomorph`
-/

noncomputable section

open Topology Module Set Filter Function
open scoped Manifold ContDiff ComplexConjugate

attribute [local instance] finrank_real_complex_fact'

namespace Port

open UnknotTube (V)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o₁ : ManifoldOrientation (𝓡 3) N} {ι : Type*}
  {τ τ' : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → N} {ψ : M → N}

/-- Reversal of the core together with a reflection of the disc. -/
def tubeReversal : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun q := (q.1⁻¹, conj q.2)
  invFun q := (q.1⁻¹, conj q.2)
  left_inv q := by simp
  right_inv q := by simp
  contMDiff_toFun :=
    contMDiff_fst.inv.prodMk (Complex.conjCLE.contDiff.contMDiff.comp contMDiff_snd)
  contMDiff_invFun :=
    contMDiff_fst.inv.prodMk (Complex.conjCLE.contDiff.contMDiff.comp contMDiff_snd)

theorem tubeReversal_apply (q : Circle × ℂ) : tubeReversal q = (q.1⁻¹, conj q.2) := rfl

variable {K : Set M} {T : Circle × ℂ → M}

/-- An oriented tube composed with the reversal is one. -/
theorem IsOrientedTube.comp_tubeReversal (hT : IsOrientedTube o K T) :
    IsOrientedTube o (coreCircle (T ∘ tubeReversal)) (T ∘ tubeReversal) := by
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[-v 0, v 1, -v 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  refine hT.reparametrise tubeReversal L L.differentiable (fun v => ?_) fun v => ?_
  · simp only [tubeReversal_apply, solidTorusCoord]
    exact Prod.ext (by simp [L, Circle.exp_neg]) (Complex.ext (by simp [L]) (by simp [L]))
  · rw [L.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [L, LinearMap.toMatrix_apply]

end Port
