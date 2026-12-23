/-
Surface-knots on one surface with one image.
-/
import Canon.SurfaceKnot.Basic
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Surface-knots with the same image

On a connected surface an image carries at most two surface-knots up to equivalence.

## Main results

* `SurfaceKnot.equivalent_or_reverse_equivalent_of_range_eq`: of two surface-knots on a connected
  surface with the same image, the second is equivalent to the first or to its reverse.
-/

open Set
open scoped Manifold ContDiff

namespace SurfaceKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] {K K' : SurfaceKnot M}

/-- **Two surface-knots on a connected surface with one image differ at most by the orientation.**
The change of parameters is a diffeomorphism, and it preserves or reverses orientation. -/
theorem equivalent_or_reverse_equivalent_of_range_eq [PreconnectedSpace M]
    (h : range K.toFun = range K'.toFun) : K.Equivalent K' ∨ K.reverse.Equivalent K' := by
  choose g hg using fun u => (h ▸ mem_range_self u : K.toFun u ∈ range K'.toFun)
  choose g' hg' using fun u => (h.symm ▸ mem_range_self u : K'.toFun u ∈ range K.toFun)
  let Φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M :=
    { toFun := g
      invFun := g'
      left_inv := fun u => K.injective (by rw [hg', hg])
      right_inv := fun u => K'.injective (by rw [hg, hg'])
      contMDiff_toFun := Manifold.contMDiff_of_comp_eq_of_injective_mfderiv K'.contMDiff
        K'.injective K'.mfderiv_injective K.contMDiff hg
      contMDiff_invFun := Manifold.contMDiff_of_comp_eq_of_injective_mfderiv K.contMDiff
        K.injective K.mfderiv_injective K'.contMDiff hg' }
  have hh : IsOrientationPreserving (Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞) :=
    fun x => by
      rw [Diffeomorph.coe_refl, fderiv_id]
      simp [ContinuousLinearMap.det]
  have hp := Manifold.Orientation.preserves_comap K'.orientation Φ
    (Φ.contMDiff.of_le (by simp)) fun x => (Φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  rcases Manifold.Orientation.eq_or_eq_neg K.orientation _ with ho | ho
  · exact Or.inl ⟨Diffeomorph.refl _ _ _, Φ, hh, ho ▸ hp, funext fun u => (hg u).symm⟩
  · refine Or.inr ⟨Diffeomorph.refl _ _ _, Φ, hh, ?_, funext fun u => (hg u).symm⟩
    rw [show K.reverse.orientation = -K.orientation from rfl, ho]
    rwa [Manifold.Orientation.neg_neg]

end SurfaceKnot
