/-
The interior of a surface with boundary as a surface over the plane.
-/
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.Skein.ChebyshevFrobenius.InteriorGenerators

/-!
# The interior of a surface, over the plane

The interior of a surface charted over the closed half-plane has no boundary, so it is a surface
charted over the plane.

## Main results

* `MixedLemmas.Skein.exists_planarInterior`: the interior as a surface over the plane.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace MixedLemmas.Skein

universe u

/-- **The interior of a surface with boundary, as a surface over the plane.**  The map `j` is
defined on the interior, is smooth in both directions and reaches every point of the new surface;
each orientation of the surface gives one of its interior. -/
theorem exists_planarInterior {F : Type u} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (hF : ((𝓡∂ 2).interior F).Nonempty) :
    ∃ (G : Type u) (_ : TopologicalSpace G) (_ : T2Space G)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G) (_ : IsManifold (𝓡 2) ∞ G)
      (j : OpenPartialHomeomorph F G), j.source = (𝓡∂ 2).interior F ∧ j.target = univ ∧
      ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ j j.source ∧ ContMDiff (𝓡 2) (𝓡∂ 2) ∞ j.symm ∧
      ∀ o : Manifold.Orientation (𝓡∂ 2) F, ∃ o' : Manifold.Orientation (𝓡 2) G,
        o'.Preserves o j.symm := by
  set U : TopologicalSpace.Opens F := Skein.interiorSubset (𝓡∂ 2) F
  have : BoundarylessManifold (𝓡∂ 2) U := Skein.boundarylessManifold_interiorSubset
  have hU : Nonempty U := hF.to_subtype
  let Ψ := Manifold.OverVectorSpace.diffeomorph (𝓡∂ 2) U ∞
  set j : OpenPartialHomeomorph F (Manifold.OverVectorSpace (𝓡∂ 2) U) :=
    (U.openPartialHomeomorphSubtypeCoe hU).symm.trans Ψ.toHomeomorph.toOpenPartialHomeomorph
  have hsymm : ⇑j.symm = fun y => ((Ψ.symm y : U) : F) := rfl
  have hsrc : j.source = (U : Set F) := by
    simp [j]
  have hj : (fun x : U => j x) = Ψ := funext fun x => congrArg Ψ
    ((U.openPartialHomeomorphSubtypeCoe hU).left_inv (mem_univ x))
  refine ⟨Manifold.OverVectorSpace (𝓡∂ 2) U, inferInstance, inferInstance, inferInstance,
    inferInstance, j, hsrc, by simp [j], ?_, ?_, fun o => ?_⟩
  · intro x hx
    rw [hsrc] at hx
    refine ((contMDiffAt_subtype_iff (U := U) (x := ⟨x, hx⟩)).1 ?_).contMDiffWithinAt
    rw [hj]
    exact Ψ.contMDiff _
  · rw [hsymm]
    exact contMDiff_subtype_val.comp Ψ.symm.contMDiff
  · refine ⟨Manifold.OverVectorSpace.orientation (o.restrictOpens U), ?_⟩
    have h1 := Manifold.Orientation.Preserves.diffeomorph_symm (f := Ψ)
      (Manifold.OverVectorSpace.preserves_equiv (o.restrictOpens U))
    exact fun y => Manifold.Orientation.PreservesAt.comp (g := (Subtype.val : U → F))
      (f := Ψ.symm) (o.restrictOpens_preserves U _) (h1 y)
      ((contMDiff_subtype_val (I := 𝓡∂ 2) (U := U) (n := 1)).mdifferentiable one_ne_zero _)
      (Ψ.symm.mdifferentiable (by simp) _)

end MixedLemmas.Skein
