/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.PuncturedTorus

/-!
# The torus with one boundary circle and the once-punctured torus

The hole of a torus with one hole is a puncture for some authors and a boundary circle for others.
The interior of the torus with one boundary circle is the once-punctured torus.

## Main result

* `Surface.IsOfType.exists_diffeomorph_puncturedTorus`: the interior of an oriented torus with one
  boundary circle is diffeomorphic to `Surface.puncturedTorus`, by a diffeomorphism which preserves
  the orientations.
-/

open scoped Manifold ContDiff
open TopologicalSpace

namespace Surface

/-- **The interior of a torus with one hole is the once-punctured torus.**  Let `S` be an oriented
smooth surface with boundary of genus one with one boundary circle, and let the once-punctured torus
have any orientation.  Then the interior of `S` is diffeomorphic to the once-punctured torus by a
diffeomorphism which preserves the orientations. -/
theorem IsOfType.exists_diffeomorph_puncturedTorus {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (hS : IsOfType S 1 1 0) {U : Opens S}
    (hU : (U : Set S) = (𝓡∂ 2).interior S)
    (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus) :
    ∃ Φ : U ≃ₘ^∞⟮𝓡∂ 2, (𝓡 1).prod (𝓡 1)⟯ puncturedTorus, (o.restrictOpens U).Preserves o' Φ := by
  refine exists_diffeomorph_of_isOfType_punctured (g := 1) (p := 1) _ _
    ((hS.interior (𝓡∂ 2) finrank_euclideanSpace_fin).of_homeomorph (Homeomorph.setCongr hU.symm))
    ⟨Fin.elim0, {torusHomeomorphStandard 1}, fun j => j.elim0, fun i => i.elim0,
      fun j => j.elim0, Finset.card_singleton _,
      ⟨Homeomorph.subtype torusHomeomorphStandard fun x => ?_⟩⟩
  simp only [Set.iUnion_of_empty, Set.empty_union, Finset.coe_singleton, Set.mem_compl_iff,
    Set.mem_singleton_iff, EmbeddingLike.apply_eq_iff_eq]
  rfl

end Surface
