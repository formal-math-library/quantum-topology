/-
The writhe of the blackboard diagrams of a framed link.
-/
import Canon.Lemmas.Braid.FramedMarkov
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.DrawnWrithe
import Canon.Models.FurtherTheory.FoamHomology.FramedGrading
import Canon.Models.FurtherTheory.FoamHomology.FramedLinks

/-!
# The writhe of a framed link

All drawings of one framed link of `ℝ³` with its blackboard framing have the same writhe.

## Main result

* `FurtherTheory.FoamHomology.writhe_eq_of_isBlackboardDiagram`: the writhe depends on the framed
  link alone.
-/

open FoamCat Knot
open scoped Manifold

namespace FurtherTheory.FoamHomology

variable {n : ℕ}

/-- A diagram of a link is one of the link with other numbers, of the same writhe. -/
private theorem exists_renumbered {m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {D : Diagram.PlaneDiagram m} (hD : D.IsProjectionOf L)
    {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (e : Fin n ≃ Fin m)
    (h : ∀ i, L'.toFun i = L (e i)) :
    ∃ D' : Diagram.PlaneDiagram n, D'.IsProjectionOf L' ∧ D'.writhe = D.writhe := by
  obtain rfl : n = m := by simpa using Fintype.card_congr e
  obtain rfl : L' = L.reindex e := Link.ext fun i t => congrFun (h i) t
  exact ⟨D.reindex e, hD.reindex e, D.writhe_reindex e⟩

/-- **The writhe of a framed link.**  All blackboard diagrams of one framed link have the same
writhe. -/
theorem writhe_eq_of_isBlackboardDiagram {K : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    {X Y : DrawnLink} (hX : IsBlackboardDiagram K X) (hY : IsBlackboardDiagram K Y) :
    writhe X.diagram = writhe Y.diagram := by
  obtain ⟨K₁, e₁, h₁, hb₁, hl₁⟩ := hX
  obtain ⟨K₂, e₂, h₂, hb₂, hl₂⟩ := hY
  obtain ⟨P, hP⟩ := X.draws.2.1
  obtain ⟨Q, hQ⟩ := Y.draws.2.1
  obtain ⟨P', hP', hPw⟩ := exists_renumbered hP (L' := K₁.toLink) e₁ hl₁
  obtain ⟨Q', hQ', hQw⟩ := exists_renumbered hQ (L' := K₂.toLink) e₂ hl₂
  have h := hP'.writhe_eq_of_isBlackboard hb₁ hQ' hb₂ (h₁.symm.trans h₂)
  rw [hPw, hQw, FurtherProofs.LasagnaAlgebra.writhe_eq_sum_crossingSign X.draws hP,
    FurtherProofs.LasagnaAlgebra.writhe_eq_sum_crossingSign Y.draws hQ] at h
  exact h

end FurtherTheory.FoamHomology
