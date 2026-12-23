import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.ThreeSpoke
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeLeaves
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeSums

/-!
# The leaf with the graphs `3333` and all duals fixed

The test that a closed state has two spokes `3333` with every vertex self-dual as its graphs, and
the uniqueness of the standard lattice with such a truncation.

## Main definitions

* `FarTopology.Subfactor.q3333Leaf`: the test.

## Main results

* `FarTopology.Subfactor.isomorphic_of_q3333Leaf`.
-/

noncomputable section

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration

/-- The test for the graphs `3333` with all duals fixed. -/
def q3333Leaf : List LevelUnits → Bool :=
  leafFits q3333Graded.sideShape finSumFinEquiv finSumFinEquiv

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
  {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
  {ll : ℕ → List L'.PrincipalVertex} {ll' : ℕ → List L'.dual.PrincipalVertex}
  {s s' : List LevelUnits}

/-- The weights of the square of `3333` are eigenvectors for `√(3 + √5)`. -/
theorem q3333Graded_sum_weight :
    (∀ a, ∑ b, (if q3333Graded.topShape.adj a b then q3333Graded.topShape.weight b else 0) =
        q4442Modulus * q3333Graded.topShape.weight a) ∧
      ∀ c, ∑ b, (if q3333Graded.bottomShape.adj c b then q3333Graded.bottomShape.weight b
          else 0) = q4442Modulus * q3333Graded.bottomShape.weight c := by
  obtain ⟨-, -, -, hd2, hdg, -⟩ := q4442_relations
  have hg : q4442Arm = q4442Modulus * (q4442Side - 1) := rfl
  refine ⟨GradedSquare.sum_weight_topShape _ (fun x => ?_) (fun y => ?_),
    GradedSquare.sum_weight_bottomShape _ (fun u => ?_) (fun z => ?_)⟩
  · fin_cases x <;> simp [q3333Adj, Fin.sum_univ_five] <;> grind
  · fin_cases y <;> simp [q3333Adj, Fin.sum_univ_eight] <;> grind
  · fin_cases u <;> simp [q3333Adj, Fin.sum_univ_five] <;> grind
  · fin_cases z <;> simp [q3333Adj, Fin.sum_univ_eight] <;> grind

/-- Lattices with leaves of the shape `3333` are isomorphic. -/
theorem isomorphic_of_q3333Leaf (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : q3333Leaf s = true)
    (hs' : q3333Leaf s' = true) : L.Isomorphic L' := by
  obtain ⟨hd, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp) (by simp)
    q3333Graded_sum_weight.1 q3333Graded_sum_weight.2 h hs
  obtain ⟨hd', f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp) (by simp)
    q3333Graded_sum_weight.1 q3333Graded_sum_weight.2 h' hs'
  exact q3333Graded_isomorphic (hd.trans hd'.symm) hst hst' hm hm'

end FarTopology.Subfactor

end
