/-
Pointed functors on the completed framed tangles.
-/
import Canon.HigherCat.DwyerKan.Proofs.CompletionExtension
import Canon.HigherFusion.Condensation.Proofs.Completion
import Canon.Lemmas.FurtherNotions.FreeTangles.CellUlift
import Canon.Lemmas.FurtherNotions.FreeTangles.PointedSquares
import Canon.Tangle.Higher.Evaluation
import Canon.TangleGeneral.Continuous.Proofs.Comparison
import Canon.TangleGeneral.Free.Proofs.Segal.SegalSpace

/-!
# Pointed functors on the completed framed tangles

The pointed `(∞, k+n)`-category of framed tangles is a completion of the `(k+n)`-uple simplicial
space `HigherTangle.Tang 0 k n`, pointed by the empty tangles.  Completions exist, and the pointed
functors on them with complete values are those on the uncompleted tangles.

## Main results

* `HigherTangle.exists_completion`: the framed tangles have a completion.
* `HigherTangle.isWeakEquivalence_evOrigin_completion_iff`: evaluation at the origin is a weak
  equivalence for the completed tangles exactly if it is one for the uncompleted ones.
-/

open CategoryTheory Simplicial Opposite HigherCat FurtherNotions.FreeTangles TangleGeneral

noncomputable section

namespace HigherTangle

/-- **The completed framed tangles exist**: the framed tangles are weakly equivalent at every level
to a `(k+n)`-fold Segal space, and this has a completion. -/
theorem exists_completion (k n : ℕ) : ∃ (P T : NUpleSimplicialSpace.{0} (k + n))
    (j : Tang 0 k n ⟶ P) (i : P ⟶ T), (∀ K, IsWeakEquivalence (j.app K)) ∧ IsCompletion i := by
  obtain ⟨T, i, hi, -⟩ := HigherFusion.Condensation.exists_isCompletion_of_kan
    (Segal.isNFoldSegal_diagram k n) (Segal.kanComplex_diagram _)
  exact ⟨_, T, Continuous.tangToDiagram k n, i, Continuous.isWeakEquivalence_tangToDiagram, hi⟩

variable {k n : ℕ} {T : NUpleSimplicialSpace.{0} (k + n)}

/-- The image of the framed point under a map `c` restricts on the boundary of the `k`-cell to the
images of empty tangles. -/
theorem cellBoundary_point_comp (c : Tang 0 k n ⟶ T) :
    representableBoundaryι (cellIndex (k + n) k) ≫
        representable.desc ((c.app _).app _ (Tang.point 0 k n)) =
      (representableBoundaryι (cellIndex (k + n) k) ≫
        representable.desc (Tang.pointIntervals k n)) ≫ Tang.empty 0 k n ≫ c := by
  rw [← desc_comp, ← Category.assoc, Tang.cellBoundary_point, Category.assoc]

/-- **The tangle hypothesis for the completed tangles.**  Let `i` be a completion of the framed
tangles, up to a weak equivalence `j` at every level, pointed by the image of the empty tangles.
For a complete `(k+n)`-fold Segal space `C` with an object `x`, evaluation at the image of the
framed point `{0} ⊂ ℝ^k`, from the pointed functors on the completed tangles to the
`k`-endomorphisms of `x`, is a weak equivalence if and only if `evOrigin k n C x` is one. -/
theorem isWeakEquivalence_evOrigin_completion_iff {P : NUpleSimplicialSpace.{0} (k + n)}
    {j : Tang 0 k n ⟶ P} {i : P ⟶ T} (hj : ∀ K, IsWeakEquivalence (j.app K)) (hi : IsCompletion i)
    {C : NUpleSimplicialSpace.{0} (k + n)} (hC : IsCompleteNFoldSegal C) (x : C.Obj) :
    IsWeakEquivalence (pointedMapSpace.map _ _ (cellBoundary_point_comp (j ≫ i)) C x) ↔
      IsWeakEquivalence (evOrigin k n C x) := by
  refine isWeakEquivalence_map_comp_iff _ (fun _ => hC.2.1 _) ?_ rfl (desc_comp _ _) _ x
  rw [coherentNat.precomp_comp]
  exact (hi.2.2.isWeakEquivalence_precomp hi.1 hi.2.1.1 hC).comp
    (Bridge.isWeakEquivalence_precomp hj fun _ => hC.2.1 _)

end HigherTangle
