/-
The pillowcase field on the flat three-torus charted over the half-space.
-/
import Canon.EulerStructure.RelativeVectorField
import Canon.Lemmas.Manifold.FrameDiffeomorph
import Canon.Lemmas.Manifold.TorusFrameHalfSpace
import Canon.Lemmas.SeibergWitten.PillowField

/-!
# The pillowcase field on a closed three-manifold

Closed three-manifolds are charted over the half-space.  This file carries the pillowcase field
of the flat three-torus to the flat three-torus charted over the half-space, along the identity
map, and shows that it is a smooth nowhere vanishing vector field there.

## Main results

* `SeibergWitten.pillowField_ne_zero`, `SeibergWitten.contMDiff_pillowField`: the pillowcase
  field is smooth and vanishes nowhere.
* `SeibergWitten.halfSpacePillowField`: the pillowcase field on the torus charted over the
  half-space.
* `SeibergWitten.isRelativeVectorField_halfSpacePillowField`: it is a relative vector field, so
  it has a smooth Euler structure.
-/

open scoped Manifold ContDiff
open Set Manifold Manifold.FlatTorus

noncomputable section

namespace SeibergWitten

/-- The pillowcase field vanishes nowhere. -/
theorem pillowField_ne_zero (q : FlatTorus 3) : pillowField q ≠ 0 := by
  intro h
  have h1 := sum_pillowVec_sq q
  have h2 : ∀ j, pillowVec (pillowPhase q) j = 0 := fun j => by
    rw [← coeff_pillowField j q, h, map_zero]
  simp only [h2] at h1
  have h3 : (0 : ℝ) < 1 + (pillowPhase q).1.re ^ 2 * (pillowPhase q).2.re ^ 2 := by positivity
  simp at h1
  linarith

/-- The pillowcase field is a smooth vector field on the flat three-torus. -/
theorem contMDiff_pillowField :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun q : FlatTorus 3 => (⟨q, pillowField q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) := by
  have hre : ∀ n : Fin 3 → ℤ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun q : FlatTorus 3 => (torusPhase n q).re :=
    fun n => (contMDiff_iff_contDiff_comp_proj _).2
      (Complex.reCLM.contDiff.comp (contDiff_torusPhase n))
  have him : ∀ n : Fin 3 → ℤ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun q : FlatTorus 3 => (torusPhase n q).im :=
    fun n => (contMDiff_iff_contDiff_comp_proj _).2
      (Complex.imCLM.contDiff.comp (contDiff_torusPhase n))
  exact (((hre _).smul_section (contMDiff_torusFrame 0)).add_section
    ((hre _).smul_section (contMDiff_torusFrame 1))).add_section
    (((him _).mul (him _)).smul_section (contMDiff_torusFrame 2))

/-- The pillowcase field on the flat three-torus charted over the half-space: the image of the
pillowcase field under the identity map, which is a diffeomorphism from the flat torus. -/
def halfSpacePillowField :
    (x : OverHalfSpace 3 (FlatTorus 3)) → TangentSpace (𝓡∂ 3) x :=
  pushFrame (OverHalfSpace.diffeomorph 3 (FlatTorus 3) ∞) (fun _ : Unit => pillowField) ()

/-- The pillowcase field on the torus charted over the half-space is smooth. -/
theorem contMDiff_halfSpacePillowField :
    ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, halfSpacePillowField x⟩ :
        TangentBundle (𝓡∂ 3) (OverHalfSpace 3 (FlatTorus 3)))) :=
  contMDiff_pushFrame _ _ () contMDiff_pillowField

/-- The pillowcase field on the torus charted over the half-space is a nowhere vanishing vector
field on a manifold without boundary. -/
theorem isRelativeVectorField_halfSpacePillowField :
    SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) halfSpacePillowField := by
  refine ⟨contMDiff_halfSpacePillowField.continuous, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨q, hq⟩ : ∃ q, OverHalfSpace.diffeomorph 3 (FlatTorus 3) ∞ q = x :=
      (OverHalfSpace.diffeomorph 3 (FlatTorus 3) ∞).surjective x
    subst hq
    unfold halfSpacePillowField
    rw [pushFrame_apply]
    let A : TangentSpace (𝓡 3) q ≃L[ℝ]
        TangentSpace (𝓡∂ 3) (OverHalfSpace.diffeomorph 3 (FlatTorus 3) ∞ q) :=
      (OverHalfSpace.diffeomorph 3 (FlatTorus 3) ∞).mfderivToContinuousLinearEquiv (by simp) q
    intro h0
    exact pillowField_ne_zero q (A.injective (h0.trans (map_zero A).symm))
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)

end SeibergWitten
