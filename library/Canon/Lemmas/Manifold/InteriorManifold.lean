/-
The interior of a manifold with boundary as a manifold without boundary.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.OverVectorSpace

/-!
# The interior of a manifold, charted over the model vector space

The interior of a manifold with boundary or corners is an open submanifold without boundary, so it
can be charted over the vector space of the model.

## Main results

* `Manifold.exists_interiorManifold`
-/

open Set Topology
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)

/-- The interior of a manifold is the image of a manifold charted over the vector space of the
model, under a map that is a local diffeomorphism and an open embedding. -/
theorem exists_interiorManifold.{u} (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [IsManifold I ∞ M] :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : ChartedSpace E X)
      (_ : IsManifold 𝓘(ℝ, E) ∞ X) (ι : X → M),
      IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ ι ∧ IsOpenEmbedding ι ∧ range ι = I.interior M := by
  let U : TopologicalSpace.Opens M := ⟨I.interior M, I.isOpen_interior (n := ∞) (by simp)⟩
  have : BoundarylessManifold I U := ⟨fun x => I.isInteriorPoint_iff_isInteriorPoint_val.2 x.2⟩
  let e := OverVectorSpace.diffeomorph I U ∞
  refine ⟨OverVectorSpace I U, inferInstance, inferInstance, inferInstance, inferInstance,
    fun x => (e.symm x).1, fun x => ?_,
    U.2.isOpenEmbedding_subtypeVal.comp e.symm.toHomeomorph.isOpenEmbedding, ?_⟩
  · exact (e.symm.isLocalDiffeomorph x).comp (K := I) (P := M)
      (isLocalDiffeomorph_subtype_val U (e.symm x))
  · exact (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe

end Manifold
