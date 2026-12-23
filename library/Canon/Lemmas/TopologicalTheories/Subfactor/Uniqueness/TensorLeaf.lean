import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.TensorSquare
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeLeaves
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeSums

/-!
# The leaf with the graphs of the tensor product of `A₃` and `A₄`

The test that a closed state has the graph of the tensor product as both of its graphs, with all
vertices fixed by duality, and the uniqueness of the standard lattice with such a truncation. The
pair is its own exchange, so the test serves the tensor product in either order of the factors.

## Main definitions

* `FarTopology.Subfactor.tensorLeaf`: the test.

## Main results

* `FarTopology.Subfactor.isomorphic_of_tensorLeaf`.
-/

noncomputable section

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration

/-- The test for the graphs of the tensor product. -/
def tensorLeaf : List LevelUnits → Bool :=
  leafFits tensorGraded.sideShape finSumFinEquiv finSumFinEquiv

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
  {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
  {ll : ℕ → List L'.PrincipalVertex} {ll' : ℕ → List L'.dual.PrincipalVertex}
  {s s' : List LevelUnits}

/-- The weights of the square are eigenvectors for `√(3 + √5)`. -/
theorem tensorGraded_sum_weight :
    (∀ a, ∑ b, (if tensorGraded.topShape.adj a b then tensorGraded.topShape.weight b else 0) =
        q4442Modulus * tensorGraded.topShape.weight a) ∧
      ∀ c, ∑ b, (if tensorGraded.bottomShape.adj c b then tensorGraded.bottomShape.weight b
          else 0) = q4442Modulus * tensorGraded.bottomShape.weight c := by
  obtain ⟨-, hi2, hP, hd2, -⟩ := twoDTwo_relations
  refine ⟨GradedSquare.sum_weight_topShape _ (fun x => ?_) (fun y => ?_),
    GradedSquare.sum_weight_bottomShape _ (fun u => ?_) (fun z => ?_)⟩
  · fin_cases x <;> simp [tensorTop, Fin.sum_univ_two] <;> grind
  · fin_cases y <;> simp [tensorTop, Fin.sum_univ_four] <;> grind
  · fin_cases u <;> simp [tensorTop, Fin.sum_univ_two] <;> grind
  · fin_cases z <;> simp [tensorTop, Fin.sum_univ_four] <;> grind

/-- Lattices with leaves of this shape are isomorphic. -/
theorem isomorphic_of_tensorLeaf (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : tensorLeaf s = true)
    (hs' : tensorLeaf s' = true) : L.Isomorphic L' := by
  obtain ⟨hd, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp) (by simp)
    tensorGraded_sum_weight.1 tensorGraded_sum_weight.2 h hs
  obtain ⟨hd', f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp) (by simp)
    tensorGraded_sum_weight.1 tensorGraded_sum_weight.2 h' hs'
  exact tensorGraded_isomorphic hst hst' hd hd' hm hm'

end FarTopology.Subfactor

end
