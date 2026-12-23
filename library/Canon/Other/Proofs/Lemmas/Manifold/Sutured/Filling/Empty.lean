import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Handles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.TautImage

/-!
# Fillings without handles

A filling of a piece without filled sutures is the moved piece, so it is taut when the piece is.

## Main results

* `Canon.Sutured.claim_of_filled_eq_empty`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A filling without handles has the moved side. -/
theorem IsFilling.side_eq_of_filled_eq_empty (hQ : IsFilling ι γ P Q) (h : P.filled = ∅) :
    Q.side = ι '' P.side := by
  obtain ⟨e, K, -, -, -, hcover⟩ := hQ.exists_charts
  refine Subset.antisymm (fun y hy => ?_) hQ.subset
  by_contra hyP
  obtain ⟨x, hx, -⟩ := hcover y ⟨hy, hyP⟩
  simp [h] at hx

/-- A piece without filled sutures is its own filling. -/
theorem claim_of_filled_eq_empty (hP : P.IsTaut) (h : P.filled = ∅) : Claim γ P := by
  intro ι Q hQ _
  obtain ⟨U, hU, hPU, hιe, hιs, hιd⟩ := hQ.exists_nhds
  obtain ⟨e, η, c, fp, fm, k, -, -, -, -, hedge, -⟩ := hQ.exists_handles
  refine hP.image hU hPU hιe hιs hιd (hQ.side_eq_of_filled_eq_empty h) fun x hx => ?_
  exact hQ.sign x hx (hedge x hx fun z hz => by simp [h] at hz).1

end Canon.Sutured

end
