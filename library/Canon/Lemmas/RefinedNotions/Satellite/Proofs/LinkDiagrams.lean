/-
Every framed link in space has a diagram of framed strands.
-/
import Canon.Lemmas.Diagram.MarkingLinking
import Canon.Lemmas.RefinedNotions.Satellite.FramedLinks
import Canon.Lemmas.RefinedNotions.Satellite.NumberedTangles
import Canon.Lemmas.RefinedNotions.Satellite.Proofs.NumberedDiagrams

/-!
# The diagrams of framed links in space

## Main results

* `RefinedNotions.exists_drawsMirror`: **every framed link has a diagram**.
-/

open FoamCat Diagram
open scoped Manifold

namespace RefinedNotions

/-- **Every framed link in space has a diagram** of framed strands, which draws its mirror image. -/
theorem exists_drawsMirror {r : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r}
    (Θ : Knot.Tube K) : ∃ T : FramedTangle r [] [], DrawsMirror T Θ := by
  obtain ⟨P, o, e, ⟨L, D, comp, par, hL, hD, hm, he⟩, hΘ⟩ := exists_numberedDiagram_of_tube Θ
  obtain ⟨T, o', comp', par', e', hm', he', hN, hT⟩ := exists_numberedTangle ⟨comp, par, hm⟩
  refine ⟨T, drawsMirror_of_isNumberedDiagramOfSphere rfl hN hT
    ⟨L, D, comp', par', hL, hD, hm', he'⟩ fun i => ?_⟩
  rw [← hΘ, hm.linking_symm_self e he]
  exact hm'.linking_symm_self e' he' i

end RefinedNotions
