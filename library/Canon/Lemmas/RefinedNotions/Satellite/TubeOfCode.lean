/-
Every oriented link diagram is a diagram of the mirror image of a framed link in space.
-/
import Canon.Diagram.Linking
import Canon.Diagram.NumberedDiagram
import Canon.Knot.SphereMirror
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Presentation
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror

/-!
# Framed links of diagrams

Every oriented code of a link diagram, with its components numbered in any way, is a diagram of the
mirror image of a link in space with a tube in which the linking number of each component with its
parallel is minus the writhe of the component.

## Main results

* `RefinedNotions.exists_tube_of_code`: the framed link.
-/

open Diagram
open scoped Manifold

namespace RefinedNotions

variable {n : ℕ}

/-- **Framed links of diagrams.** Every oriented code with numbered components is a diagram of the
mirror image of a link in space with a tube, its components being numbered as in the link, in which
the writhe of each component is minus the linking number of the component with its parallel. -/
theorem exists_tube_of_code (P : PD) (o : P.Orientation) (e : P.Component ≃ Fin n) :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (Θ : Knot.Tube K),
      P.IsNumberedDiagramOfSphere o K.toSphere.sphereMirror e ∧
        ∀ i, P.linking o (e.symm i) (e.symm i) = -(Θ.corePair i).linkingNumber 0 1 := by
  obtain ⟨k, L, D, ⟨comp, par, hm⟩, hD⟩ := P.exists_isDiagramOf o
  obtain ⟨e', he'⟩ := hm.exists_componentEquiv
  obtain rfl : k = n := by simpa using Fintype.card_congr (e'.symm.trans e)
  let σ : Equiv.Perm (Fin k) := e.symm.trans e'
  obtain ⟨Θ, hΘ⟩ := Knot.Tube.exists_linkingNumber_corePair_eq (L.reindex σ).mirror
    fun i => -P.linking o (e.symm i) (e.symm i)
  refine ⟨(L.reindex σ).mirror, Θ, ?_, fun i => by rw [hΘ, neg_neg]⟩
  rw [LinkPoly.MortonCromwell.toSphere_mirror,
    LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq]
  refine ⟨L.reindex σ, D.reindex σ, _, par, .refl _, hD.reindex σ, hm.reindex σ, fun d => ?_⟩
  exact congrArg e ((e'.symm_apply_apply _).symm.trans (congrArg e'.symm (he' d)))

end RefinedNotions
