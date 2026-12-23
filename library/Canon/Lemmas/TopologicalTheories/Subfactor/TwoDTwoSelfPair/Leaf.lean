import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwoSelfPair.Levels
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeLeaves
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeSums

/-!
# The leaf with the smaller graph of `2D2` as both graphs

The test that a closed state has the smaller graph of the `2D2` pair as both of its graphs, with
duality fixing every vertex, and that no standard λ-lattice has such a truncation.

## Main definitions

* `FarTopology.Subfactor.twoDTwoSelfLeaf`: the test.

## Main results

* `FarTopology.Subfactor.false_of_twoDTwoSelfLeaf`: no lattice passes it.
-/

noncomputable section

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration

/-- The test for the smaller graph as both graphs. -/
def twoDTwoSelfLeaf : List LevelUnits → Bool :=
  leafFits twoDTwoSelfGraded.sideShape finSumFinEquiv finSumFinEquiv

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}

/-- The weights of the square are eigenvectors for `√(3 + √5)`. -/
theorem twoDTwoSelfGraded_sum_weight :
    (∀ a, ∑ b, (if twoDTwoSelfGraded.topShape.adj a b then twoDTwoSelfGraded.topShape.weight b
          else 0) =
        q4442Modulus * twoDTwoSelfGraded.topShape.weight a) ∧
      ∀ c, ∑ b, (if twoDTwoSelfGraded.bottomShape.adj c b then
          twoDTwoSelfGraded.bottomShape.weight b else 0) =
        q4442Modulus * twoDTwoSelfGraded.bottomShape.weight c := by
  obtain ⟨-, hi2, hP, hd2, -⟩ := twoDTwo_relations
  refine ⟨GradedSquare.sum_weight_topShape _ (fun x => ?_) (fun y => ?_),
    GradedSquare.sum_weight_bottomShape _ (fun u => ?_) (fun z => ?_)⟩
  all_goals first
    | (fin_cases x <;> simp [twoDTwoBottom, Fin.sum_univ_four] <;> grind)
    | (fin_cases y <;> simp [twoDTwoBottom, Fin.sum_univ_four] <;> grind)
    | (fin_cases u <;> simp [twoDTwoBottom, Fin.sum_univ_four] <;> grind)
    | (fin_cases z <;> simp [twoDTwoBottom, Fin.sum_univ_four] <;> grind)

/-- **No standard lattice has a leaf of this shape.** -/
theorem false_of_twoDTwoSelfLeaf (hst : L.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s) (hs : twoDTwoSelfLeaf s = true) :
    False := by
  obtain ⟨-, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp) (by simp)
    twoDTwoSelfGraded_sum_weight.1 twoDTwoSelfGraded_sum_weight.2 h hs
  exact not_isShapeMatching_twoDTwoSelf hst hm

end FarTopology.Subfactor

end
