import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.TwoDTwoSquare
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeLeaves
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeSums

/-!
# The leaves with the graphs `2D2`

The tests that a closed state has the two graphs of the `2D2` pair as its graphs, in either order,
and the uniqueness of the lattice with such a truncation.

## Main definitions

* `FarTopology.Subfactor.twoDTwoLeaf`, `FarTopology.Subfactor.twoDTwoDualLeaf`: the tests.

## Main results

* `FarTopology.Subfactor.isomorphic_of_twoDTwoLeaf`
  and the same for the dual leaf.
-/

noncomputable section

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration

/-- The test for the larger graph as principal graph and the smaller as dual graph. -/
def twoDTwoLeaf : List LevelUnits → Bool :=
  leafFits twoDTwoGraded.sideShape finSumFinEquiv finSumFinEquiv

/-- The test for the same pair exchanged. -/
def twoDTwoDualLeaf : List LevelUnits → Bool :=
  leafFits twoDTwoDualGraded.sideShape finSumFinEquiv finSumFinEquiv

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
  {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
  {ll : ℕ → List L'.PrincipalVertex} {ll' : ℕ → List L'.dual.PrincipalVertex}
  {s s' : List LevelUnits}

/-- The weights of the square of `2D2` are eigenvectors for `√(3 + √5)`. -/
theorem twoDTwoGraded_sum_weight :
    (∀ a, ∑ b, (if twoDTwoGraded.topShape.adj a b then twoDTwoGraded.topShape.weight b else 0) =
        q4442Modulus * twoDTwoGraded.topShape.weight a) ∧
      ∀ c, ∑ b, (if twoDTwoGraded.bottomShape.adj c b then twoDTwoGraded.bottomShape.weight b
          else 0) = q4442Modulus * twoDTwoGraded.bottomShape.weight c := by
  obtain ⟨-, hi2, hP, hd2, -⟩ := twoDTwo_relations
  refine ⟨GradedSquare.sum_weight_topShape _ (fun x => ?_) (fun y => ?_),
    GradedSquare.sum_weight_bottomShape _ (fun u => ?_) (fun z => ?_)⟩
  · fin_cases x <;> simp [twoDTwoTop, Fin.sum_univ_four] <;> grind
  · fin_cases y <;> simp [twoDTwoTop, Fin.sum_univ_six] <;> grind
  · fin_cases u <;> simp [twoDTwoBottom, Fin.sum_univ_four] <;> grind
  · fin_cases z <;> simp [twoDTwoBottom, Fin.sum_univ_four] <;> grind

/-- Lattices with leaves of the shape `2D2` are isomorphic. -/
theorem isomorphic_of_twoDTwoLeaf (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : twoDTwoLeaf s = true)
    (hs' : twoDTwoLeaf s' = true) : L.Isomorphic L' := by
  obtain ⟨hd, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp) (by simp)
    twoDTwoGraded_sum_weight.1 twoDTwoGraded_sum_weight.2 h hs
  obtain ⟨hd', f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp) (by simp)
    twoDTwoGraded_sum_weight.1 twoDTwoGraded_sum_weight.2 h' hs'
  exact twoDTwoGraded_isomorphic (hd.trans hd'.symm) hm hm'

/-- Lattices with leaves of the exchanged shape are isomorphic. -/
theorem isomorphic_of_twoDTwoDualLeaf (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : twoDTwoDualLeaf s = true)
    (hs' : twoDTwoDualLeaf s' = true) : L.Isomorphic L' := by
  obtain ⟨hd, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp) (by simp)
    twoDTwoGraded_sum_weight.2 twoDTwoGraded_sum_weight.1 h hs
  obtain ⟨hd', f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp) (by simp)
    twoDTwoGraded_sum_weight.2 twoDTwoGraded_sum_weight.1 h' hs'
  exact twoDTwoDualGraded_isomorphic (hd.trans hd'.symm) hm hm'

end FarTopology.Subfactor

end
