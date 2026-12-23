/-
A rotation of the sphere exchanging its two banded points.
-/
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Surface.StandardSphereRotation
import Canon.Lemmas.WRT.SpherePoints

/-!
# The half turn exchanging two banded points of the sphere

The rotations about the axis tangent to the two arcs at their middles join the identity to the
half turn which carries each arc onto the other, keeping the parametrisations.  The half turn is
thus isotopic to the identity, but not through diffeomorphisms which keep the arcs.

## Main results

* `StatementNotions.exists_family_exchanging_arcs`: the family.
-/

open scoped Manifold ContDiff
open BordismB WRT.SpherePoints

noncomputable section

namespace StatementNotions

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The rotations by the angles `π t` about the first axis: a smooth family of
orientation-preserving diffeomorphisms of the sphere from the identity to a diffeomorphism which
carries each arc onto the other. -/
theorem exists_family_exchanging_arcs :
    ∃ Ψ : ℝ → sphereSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ sphereSurface.surface.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun q : ℝ × sphereSurface.surface.carrier => Ψ q.1 q.2) ∧
        (∀ t, sphereSurface.surface.orientation.Preserves sphereSurface.surface.orientation
          (Ψ t)) ∧
        (∀ x, Ψ 0 x = x) ∧ ∀ i t, Ψ 1 (arc i t) = arc (1 - i) t := by
  let R : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := fun t =>
    Surface.rotAxis (Real.pi * (1 - (1 - t)))
  let Ψ : ℝ → sphereSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ sphereSurface.surface.carrier :=
    fun t =>
      { toEquiv := Manifold.sphereEquiv (R t)
        contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 2) (R t)).of_le (by simp)
        contMDiff_invFun :=
          (Manifold.contMDiff_sphereEquiv (n := 2) (R t).symm).of_le (by simp) }
  have hcoe : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      fun q : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (1 - q.1, (q.2 : EuclideanSpace ℝ (Fin 3))) :=
    ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk_space
      ((contMDiff_coe_sphere (n := 2)).comp contMDiff_snd)
  refine ⟨Ψ, (Surface.contDiff_rotAxis.comp_contMDiff hcoe).codRestrict_sphere
    fun q => by simp, fun t => (Manifold.preserves_sphereEquiv_iff 2 (R t)).2
      (Surface.det_rotAxis_pos _), fun x => Subtype.ext ?_, fun i t => Subtype.ext ?_⟩
  · show Surface.rotAxis (Real.pi * (1 - (1 - 0))) x.1 = x.1
    ext k
    fin_cases k <;> simp [Surface.rotAxis_apply]
  · show Surface.rotAxis (Real.pi * (1 - (1 - 1))) (curve i t) = curve (1 - i) t
    ext k
    fin_cases i <;> fin_cases k <;> simp [Surface.rotAxis_apply, curve, poleSign]

end StatementNotions
