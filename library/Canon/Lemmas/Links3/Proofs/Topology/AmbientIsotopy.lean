import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Lemmas.Links3.Topology.AmbientIsotopy
import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Published2.AmbientIsotopy.Operations
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Ambient isotopies of `ℝ³`

Some proofs use ambient isotopies `Canon.AmbientIsotopy` of `ℝ³` which carry the family of inverses
as part of the data. They are the official ambient isotopies `Published2.AmbientIsotopy` of `ℝ³`, and
the constant isotopy, inverses and composites correspond.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published3.Links.AmbientIsotopy

/-- **Ambient isotopies.** An isotopy of `ℝ³` that is given with its family of inverses, as an
official ambient isotopy. At each time both are the same map of `ℝ³`. -/
def official : Canon.AmbientIsotopy ≃
    Published2.AmbientIsotopy (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  toFun ψ := .ofContDiff ψ.smooth ψ.smooth_inv ψ.left_inv ψ.right_inv ψ.map_zero
  invFun φ :=
    { toFun := fun t => φ.stage t
      invFun := fun t => (φ.stage t).symm
      smooth := by
        have h := φ.contMDiff_stage
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
        exact h.contDiff
      smooth_inv := by
        have h := φ.contMDiff_stage_symm
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
        exact h.contDiff
      left_inv := fun t => (φ.stage t).symm_apply_apply
      right_inv := fun t => (φ.stage t).apply_symm_apply
      map_zero := fun x => by rw [φ.stage_zero]; rfl }
  left_inv _ := rfl
  right_inv _ := Published2.AmbientIsotopy.ext_stage fun _ _ => rfl

/-- The official ambient isotopy moves every point as the given one does. -/
theorem official_stage_apply (ψ : Canon.AmbientIsotopy) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (official ψ).stage t x = ψ.toFun t x := rfl

/-- **The constant isotopy** is the official one. -/
theorem official_refl : official Canon.AmbientIsotopy.refl = .refl _ _ :=
  Published2.AmbientIsotopy.ext_stage fun _ _ => rfl

/-- **The inverse isotopy** is the official one. -/
theorem official_symm (ψ : Canon.AmbientIsotopy) : official ψ.symm = (official ψ).symm :=
  Published2.AmbientIsotopy.ext_stage fun _ _ => rfl

/-- **The composite** of `φ` and then `ψ` is the official one. -/
theorem official_trans (φ ψ : Canon.AmbientIsotopy) :
    official (φ.trans ψ) = (official φ).trans (official ψ) :=
  Published2.AmbientIsotopy.ext_stage fun _ _ => rfl

end Published3.Links.AmbientIsotopy
